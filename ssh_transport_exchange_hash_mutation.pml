/*
 * SSH transport controlled exchange-hash mutation (negative control).
 *
 * This file is intentionally NOT RFC 4253 compliant.  It changes only the
 * exchange-hash abstraction so that f and K are omitted.  The purpose is to
 * test the security significance of RFC 4253 transcript binding, not to claim
 * that SSH itself has this defect.
 *
 * Preserved dependencies:
 *  - client DH value e and server DH value f,
 *  - shared secret K,
 *  - exchange hash H binds e, f, K and the trusted server host key context,
 *  - the server signs H,
 *  - the client verifies the trusted host key and signature before NEWKEYS,
 *  - both parties take the new keys into use only after the key exchange.
 *
 * This finite Promela model is an abstraction, not a byte-level SSH model.
 */

mtype = { KEXDH_INIT, KEXDH_REPLY, C_NEWKEYS, S_NEWKEYS };

#define C 1
#define S 2
#define I 9
#define E_C 10
#define E_I 30
#define F_S 20
#define F_I 40

chan net     = [10] of { byte, byte, mtype, byte, byte };
chan deliver = [10] of { byte, byte, mtype, byte, byte };

byte e_client = E_C;
byte e_server = 0;
byte f_server = F_S;
byte f_client = 0;
byte key_server = 0;
byte key_client = 0;
byte exchange_hash_server = 0;
byte exchange_hash_client = 0;

bool trusted_hostkey = true;
bool server_verified = false;
bool client_transport_established = false;
bool server_transport_established = false;
bool seen_kexreply = false;
bool seen_server_newkeys = false;
bool attacker_knows_client_key = false;
bool attacker_knows_server_key = false;

#define KDF(e,f)       (((e) + 2*(f) + 1) % 251)
/* CONTROLLED MUTATION: RFC 4253 binds e, f and K.  This negative
 * control deliberately binds only e. */
#define EXHASH(e,f,k)  (((e) + 17) % 251)
#define HOSTSIG(h)     (((h) + 73) % 251)

proctype Attacker() {
    byte s,d,v1,v2; mtype t;
    byte rf=0, rsig=0; bool have_reply=false, replay_reply=false;
    bool replay_cnew=false, replay_snew=false;
    bool have_cnew=false, have_snew=false;
    bool sub_e=false, sub_f=false, inject_e=false;

    do
    :: net?s,d,t,v1,v2 ->
        if
        :: t==KEXDH_INIT ->
            if
            :: deliver!s,d,t,v1,v2
            :: !sub_e -> sub_e=true; deliver!s,d,t,E_I,0
            :: skip
            fi

        :: t==KEXDH_REPLY ->
            have_reply=true; rf=v1; rsig=v2;
            if
            :: deliver!s,d,t,v1,v2
            :: !sub_f -> sub_f=true; deliver!s,d,t,F_I,v2
            :: skip
            fi

        :: t==C_NEWKEYS ->
            have_cnew=true;
            if :: deliver!s,d,t,v1,v2 :: skip fi

        :: t==S_NEWKEYS ->
            have_snew=true;
            if :: deliver!s,d,t,v1,v2 :: skip fi
        fi

    :: have_reply && !replay_reply ->
        replay_reply=true; deliver!S,C,KEXDH_REPLY,rf,rsig

    :: have_cnew && !replay_cnew ->
        replay_cnew=true; deliver!C,S,C_NEWKEYS,0,0

    :: have_snew && !replay_snew ->
        replay_snew=true; deliver!S,C,S_NEWKEYS,0,0

    :: !inject_e ->
        inject_e=true; deliver!I,S,KEXDH_INIT,E_I,0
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
            exchange_hash_server=EXHASH(e_server,f_server,key_server);
            sig=HOSTSIG(exchange_hash_server);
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
            f_client=v1;
            sig=v2;
            seen_kexreply=true;
            key_client=KDF(e_client,f_client);
            if :: f_client==F_I -> attacker_knows_client_key=true :: else -> skip fi;
            exchange_hash_client=EXHASH(e_client,f_client,key_client);

            if
            :: trusted_hostkey && sig==HOSTSIG(exchange_hash_client) ->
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
                seen_server_newkeys=true;
                client_transport_established=true;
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
    [] (client_transport_established -> server_verified)
}
ltl key_agreement {
    [] ((client_transport_established && server_transport_established) ->
        (key_client == key_server))
}
ltl key_secrecy {
    [] ((client_transport_established && server_transport_established) ->
        (!attacker_knows_client_key && !attacker_knows_server_key))
}
ltl transcript_binding {
    [] (client_transport_established ->
        (e_client == e_server && f_client == f_server &&
         exchange_hash_client == exchange_hash_server))
}
ltl no_early_accept {
    [] (client_transport_established -> (seen_kexreply && seen_server_newkeys))
}
ltl no_success_run {
    [] !(client_transport_established && server_transport_established &&
         key_client==key_server)
}
