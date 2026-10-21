/*
 * SSH transport + public-key user authentication.
 * Specification-aligned abstraction of RFC 4253 and RFC 4252.
 *
 * Phase 1: RFC 4253-style DH transport establishment with server host-key
 * authentication and exchange hash H.  The first H becomes session_id.
 * Phase 2: RFC 4252-style public-key user authentication runs only over the
 * established transport.  The client signature binds the session identifier
 * and the abstracted USERAUTH_REQUEST fields.
 *
 * Messages after NEWKEYS are treated as integrity/confidentiality protected:
 * the bounded Dolev-Yao attacker may suppress or replay observed protected
 * records but cannot synthesize a new valid protected record without the
 * established transport key.
 */

mtype = {
    KEXDH_INIT, KEXDH_REPLY, C_NEWKEYS, S_NEWKEYS,
    SERVICE_REQUEST, SERVICE_ACCEPT,
    USERAUTH_REQUEST, USERAUTH_SUCCESS
};

#define C 1
#define S 2
#define I 9
#define E_C 10
#define E_I 30
#define F_S 20
#define F_I 40
#define USER 3
#define SERVICE 4
#define CLIENT_PUB 9

chan net     = [14] of { byte, byte, mtype, byte, byte };
chan deliver = [14] of { byte, byte, mtype, byte, byte };

byte e_client=E_C, e_server=0, f_server=F_S, f_client=0;
byte key_server=0, key_client=0;
byte h_server=0, h_client=0;
byte session_id_server=0, session_id_client=0;

bool trusted_hostkey=true;
bool server_verified=false;
bool client_verified=false;
bool client_transport_established=false;
bool server_transport_established=false;
bool service_accepted=false;
bool server_user_accept=false;
bool client_user_accept=false;
bool seen_userauth_success=false;
bool userauth_bound_to_session=false;
bool attacker_knows_client_key=false;
bool attacker_knows_server_key=false;

#define KDF(e,f)       (((e) + 2*(f) + 1) % 251)
#define EXHASH(e,f,k)  (((e) + 3*(f) + 5*(k) + 17) % 251)
#define HOSTSIG(h)     (((h) + 73) % 251)
#define USERSIG(sid)   (((sid) + 7*USER + 11*SERVICE + 13*CLIENT_PUB) % 251)

proctype Attacker() {
    byte s,d,v1,v2; mtype t;
    byte rf=0, rhsig=0; bool have_reply=false, replay_reply=false;
    byte rua=0; bool have_userauth=false, replay_userauth=false;
    bool have_service_req=false, replay_service_req=false;
    bool have_service_accept=false, replay_service_accept=false;
    bool have_userauth_success=false, replay_userauth_success=false;
    bool sub_e=false, sub_f=false;

    do
    :: net?s,d,t,v1,v2 ->
        if
        /* Pre-NEWKEYS public transport messages: attacker may modify public DH. */
        :: t==KEXDH_INIT ->
            if :: deliver!s,d,t,v1,v2
               :: !sub_e -> sub_e=true; deliver!s,d,t,E_I,0
               :: skip fi

        :: t==KEXDH_REPLY ->
            have_reply=true; rf=v1; rhsig=v2;
            if :: deliver!s,d,t,v1,v2
               :: !sub_f -> sub_f=true; deliver!s,d,t,F_I,v2
               :: skip fi

        :: t==C_NEWKEYS || t==S_NEWKEYS ->
            if :: deliver!s,d,t,v1,v2 :: skip fi

        /* Protected SSH user-authentication records: forward/drop/replay only. */
        :: t==SERVICE_REQUEST ->
            have_service_req=true;
            if :: deliver!s,d,t,v1,v2 :: skip fi

        :: t==SERVICE_ACCEPT ->
            have_service_accept=true;
            if :: deliver!s,d,t,v1,v2 :: skip fi

        :: t==USERAUTH_REQUEST ->
            have_userauth=true; rua=v1;
            if :: deliver!s,d,t,v1,v2 :: skip fi

        :: t==USERAUTH_SUCCESS ->
            have_userauth_success=true;
            if :: deliver!s,d,t,v1,v2 :: skip fi
        fi

    :: have_reply && !replay_reply ->
        replay_reply=true; deliver!S,C,KEXDH_REPLY,rf,rhsig
    :: have_service_req && !replay_service_req ->
        replay_service_req=true; deliver!C,S,SERVICE_REQUEST,0,0
    :: have_service_accept && !replay_service_accept ->
        replay_service_accept=true; deliver!S,C,SERVICE_ACCEPT,0,0
    :: have_userauth && !replay_userauth ->
        replay_userauth=true; deliver!C,S,USERAUTH_REQUEST,rua,0
    :: have_userauth_success && !replay_userauth_success ->
        replay_userauth_success=true; deliver!S,C,USERAUTH_SUCCESS,0,0
    od
}

proctype Server() {
    byte s,d,v1,v2; mtype t;
    byte sig;

    do
    :: deliver?s,d,t,v1,v2 ->
        if
        :: d==S && t==KEXDH_INIT ->
            e_server=v1;
            key_server=KDF(e_server,f_server);
            if :: e_server==E_I -> attacker_knows_server_key=true :: else -> skip fi;
            h_server=EXHASH(e_server,f_server,key_server);
            session_id_server=h_server;
            sig=HOSTSIG(h_server);
            net!S,C,KEXDH_REPLY,f_server,sig;
            break
        :: else -> skip
        fi
    od;

    do
    :: deliver?s,d,t,v1,v2 ->
        if
        :: d==S && t==C_NEWKEYS ->
            server_transport_established=true;
            net!S,C,S_NEWKEYS,0,0;
            break
        :: else -> skip
        fi
    od;

    /* RFC 4252 userauth begins over the established transport. */
    do
    :: deliver?s,d,t,v1,v2 ->
        if
        :: d==S && t==SERVICE_REQUEST && server_transport_established ->
            net!S,C,SERVICE_ACCEPT,0,0;
            break
        :: else -> skip
        fi
    od;

    do
    :: deliver?s,d,t,v1,v2 ->
        if
        :: d==S && t==USERAUTH_REQUEST && server_transport_established ->
            if
            :: v1==USERSIG(session_id_server) ->
                client_verified=true;
                userauth_bound_to_session=true;
                server_user_accept=true;
                net!S,C,USERAUTH_SUCCESS,0,0
            :: else ->
                client_verified=false;
                server_user_accept=false
            fi;
            break
        :: else -> skip
        fi
    od
}

proctype Client() {
    byte s,d,v1,v2; mtype t;
    byte sig;

    net!C,S,KEXDH_INIT,e_client,0;

    do
    :: deliver?s,d,t,v1,v2 ->
        if
        :: d==C && t==KEXDH_REPLY ->
            f_client=v1; sig=v2;
            key_client=KDF(e_client,f_client);
            if :: f_client==F_I -> attacker_knows_client_key=true :: else -> skip fi;
            h_client=EXHASH(e_client,f_client,key_client);
            session_id_client=h_client;
            if
            :: trusted_hostkey && sig==HOSTSIG(h_client) ->
                server_verified=true;
                net!C,S,C_NEWKEYS,0,0
            :: else -> server_verified=false
            fi;
            break
        :: else -> skip
        fi
    od;

    if
    :: server_verified ->
        do
        :: deliver?s,d,t,v1,v2 ->
            if
            :: d==C && t==S_NEWKEYS ->
                client_transport_established=true;
                net!C,S,SERVICE_REQUEST,0,0;
                break
            :: else -> skip
            fi
        od
    :: else -> skip
    fi;

    if
    :: client_transport_established ->
        do
        :: deliver?s,d,t,v1,v2 ->
            if
            :: d==C && t==SERVICE_ACCEPT ->
                service_accepted=true;
                net!C,S,USERAUTH_REQUEST,USERSIG(session_id_client),0;
                break
            :: else -> skip
            fi
        od
    :: else -> skip
    fi;

    if
    :: service_accepted ->
        do
        :: deliver?s,d,t,v1,v2 ->
            if
            :: d==C && t==USERAUTH_SUCCESS ->
                seen_userauth_success=true;
                client_user_accept=(server_verified && client_transport_established);
                break
            :: else -> skip
            fi
        od
    :: else -> skip
    fi
}

init {
    atomic {
        run Attacker();
        run Server();
        run Client();
    }
}

ltl server_auth {
    [] (client_user_accept -> server_verified)
}
ltl client_auth {
    [] (server_user_accept -> client_verified)
}
ltl key_agreement {
    [] ((client_transport_established && server_transport_established) ->
        (key_client == key_server))
}
ltl key_secrecy {
    [] ((client_transport_established && server_transport_established) ->
        (!attacker_knows_client_key && !attacker_knows_server_key))
}
ltl userauth_after_transport {
    [] (server_user_accept -> server_transport_established)
}
ltl userauth_session_binding {
    [] (server_user_accept -> userauth_bound_to_session)
}
ltl client_accept_after_success {
    [] (client_user_accept -> seen_userauth_success)
}
ltl no_success_run {
    [] !(client_user_accept && server_user_accept && key_client==key_server)
}
