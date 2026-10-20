/*
 * EAP-TLS 1.3 controlled acceptance-gate mutation.
 *
 * NEGATIVE CONTROL: this file is intentionally NOT specification-aligned.
 * It differs from the specification-aligned model only in the peer's final
 * acceptance guard: a bare EAP-Success is accepted after server TLS
 * authentication even if the protected EAP-TLS success indication was not
 * received/validated.  This mutation tests the security significance of the
 * RFC 9190 protected-success state-machine dependency.
 *
 * Scope preserved in this finite model:
 *  - a mutually authenticated TLS 1.3-style handshake,
 *  - transcript-bound server/client authentication and Finished checks,
 *  - protected EAP-TLS success indication,
 *  - final EAP-Success only after the server has authenticated the peer,
 *  - acceptance by the peer only after TLS server verification and the
 *    protected success indication have both succeeded.
 *
 * This is an abstraction, not a byte-level implementation of either RFC.
 * The attacker is a bounded Dolev-Yao-style network adversary: it controls
 * delivery, can drop/replay/redirect public messages and substitute public
 * DH contributions, but cannot forge transcript-bound authentication or
 * Finished terms without the required long-term/handshake secret.
 */

mtype = {
    EAP_ID_REQ, EAP_ID_RES,
    TLS_CLIENT_HELLO, TLS_SERVER_AUTH, TLS_CLIENT_AUTH,
    PROTECTED_SUCCESS, EAP_TLS_ACK, EAP_SUCCESS, EAP_FAILURE
};

#define S 1
#define P 2
#define I 9

#define E_P 10       /* peer's honest public DH contribution */
#define E_I 30       /* attacker's public DH contribution */
#define F_S 20       /* server's honest public DH contribution */
#define F_I 40       /* attacker's public DH contribution */

chan net     = [12] of { byte, byte, mtype, byte, byte, byte };
chan deliver = [12] of { byte, byte, mtype, byte, byte, byte };

byte e_server = 0;
byte e_peer   = E_P;
byte f_server = F_S;
byte f_peer   = 0;
byte key_server = 0;
byte key_peer   = 0;

bool server_verified = false;
bool client_verified = false;
bool server_tls_complete = false;
bool protected_success_seen = false;
bool protected_success_valid = false;
bool eap_success_sent = false;
bool peer_accept = false;

bool attacker_knows_peer_key = false;
bool attacker_knows_server_key = false;

/* Collision-free for the finite values used in this model.  The attacker
 * never invokes these constructors directly; it can only replay terms it
 * has observed. */
#define KEY(e,f)        ((1 + (e) + 2*(f)))
#define SAUTH(e,f)      ((50 + (e) + (f)))
#define SFIN(e,f,k)     ((80 + (e) + (f) + (k)))
#define CAUTH(e,f)      ((20 + (e) + 2*(f)))
#define CFIN(e,f,k)     ((30 + (e) + (f) + (k)))
#define PSUCCESS(e,f,k) ((10 + (e) + (f) + (k)))

proctype Attacker() {
    byte s,d,v1,v2,v3; mtype t;

    byte rs1=0, rs2=0, rs3=0;
    bool have_server_auth=false, replay_server_auth=false;
    byte rc1=0, rc2=0, rc3=0;
    bool have_client_auth=false, replay_client_auth=false;
    byte rp1=0;
    bool have_ps=false, replay_ps=false;
    bool inject_eap_success=false;
    bool inject_ack=false;
    bool substitute_e=false;
    bool substitute_f=false;

    do
    :: net?s,d,t,v1,v2,v3 ->
        if
        :: t==EAP_ID_REQ || t==EAP_ID_RES ->
            if :: deliver!s,d,t,v1,v2,v3 :: skip fi

        :: t==TLS_CLIENT_HELLO ->
            if
            :: deliver!s,d,t,v1,v2,v3
            :: !substitute_e -> substitute_e=true; deliver!s,d,t,E_I,0,0
            :: skip
            fi

        :: t==TLS_SERVER_AUTH ->
            have_server_auth=true; rs1=v1; rs2=v2; rs3=v3;
            if
            :: deliver!s,d,t,v1,v2,v3
            :: !substitute_f -> substitute_f=true; deliver!s,d,t,F_I,v2,v3
            :: skip
            fi

        :: t==TLS_CLIENT_AUTH ->
            have_client_auth=true; rc1=v1; rc2=v2; rc3=v3;
            if :: deliver!s,d,t,v1,v2,v3 :: skip fi

        :: t==PROTECTED_SUCCESS ->
            have_ps=true; rp1=v1;
            if :: deliver!s,d,t,v1,v2,v3 :: skip fi

        :: t==EAP_TLS_ACK || t==EAP_SUCCESS || t==EAP_FAILURE ->
            if :: deliver!s,d,t,v1,v2,v3 :: skip fi
        fi

    /* Replay only terms that were actually observed. */
    :: have_server_auth && !replay_server_auth ->
        replay_server_auth=true;
        deliver!S,P,TLS_SERVER_AUTH,rs1,rs2,rs3

    :: have_client_auth && !replay_client_auth ->
        replay_client_auth=true;
        deliver!P,S,TLS_CLIENT_AUTH,rc1,rc2,rc3

    :: have_ps && !replay_ps ->
        replay_ps=true;
        deliver!S,P,PROTECTED_SUCCESS,rp1,0,0

    /* EAP Success and the empty EAP-TLS acknowledgement are not modeled as
     * cryptographic constructors, so the active network attacker may spoof
     * them.  Security therefore depends on the TLS/EAP state-machine gates. */
    :: !inject_eap_success ->
        inject_eap_success=true;
        deliver!S,P,EAP_SUCCESS,0,0,0

    :: !inject_ack ->
        inject_ack=true;
        deliver!P,S,EAP_TLS_ACK,0,0,0
    od
}

proctype Server() {
    byte s,d,v1,v2,v3; mtype t;
    byte sigS,finS;

    net!S,P,EAP_ID_REQ,0,0,0;
    do
    :: deliver?s,d,t,v1,v2,v3 ->
        if :: d==S && t==EAP_ID_RES -> break :: else -> skip fi
    od;

    do
    :: deliver?s,d,t,v1,v2,v3 ->
        if
        :: d==S && t==TLS_CLIENT_HELLO ->
            e_server=v1;
            key_server=KEY(e_server,f_server);
            if :: e_server==E_I -> attacker_knows_server_key=true :: else -> skip fi;
            sigS=SAUTH(e_server,f_server);
            finS=SFIN(e_server,f_server,key_server);
            net!S,P,TLS_SERVER_AUTH,f_server,sigS,finS;
            break
        :: else -> skip
        fi
    od;

    do
    :: deliver?s,d,t,v1,v2,v3 ->
        if
        :: d==S && t==TLS_CLIENT_AUTH ->
            if
            :: v1==CAUTH(e_server,f_server) &&
               v2==CFIN(e_server,f_server,key_server) ->
                client_verified=true;
                server_tls_complete=true;
                net!S,P,PROTECTED_SUCCESS,PSUCCESS(e_server,f_server,key_server),0,0
            :: else ->
                client_verified=false;
                net!S,P,EAP_FAILURE,0,0,0
            fi;
            break
        :: else -> skip
        fi
    od;

    /* RFC 9190 sequencing abstraction: EAP-Success is only sent after the
     * TLS client authentication/Finished checks have succeeded and after a
     * response to the protected success indication has been received. */
    if
    :: client_verified ->
        do
        :: deliver?s,d,t,v1,v2,v3 ->
            if
            :: d==S && t==EAP_TLS_ACK ->
                eap_success_sent=true;
                net!S,P,EAP_SUCCESS,0,0,0;
                break
            :: else -> skip
            fi
        od
    :: else -> skip
    fi
}

proctype Peer() {
    byte s,d,v1,v2,v3; mtype t;

    do
    :: deliver?s,d,t,v1,v2,v3 ->
        if :: d==P && t==EAP_ID_REQ -> net!P,S,EAP_ID_RES,0,0,0; break :: else -> skip fi
    od;

    net!P,S,TLS_CLIENT_HELLO,e_peer,0,0;

    do
    :: deliver?s,d,t,v1,v2,v3 ->
        if
        :: d==P && t==TLS_SERVER_AUTH ->
            f_peer=v1;
            key_peer=KEY(e_peer,f_peer);
            if :: f_peer==F_I -> attacker_knows_peer_key=true :: else -> skip fi;

            if
            :: v2==SAUTH(e_peer,f_peer) &&
               v3==SFIN(e_peer,f_peer,key_peer) -> server_verified=true
            :: else -> server_verified=false
            fi;

            if
            :: server_verified ->
                net!P,S,TLS_CLIENT_AUTH,
                    CAUTH(e_peer,f_peer),
                    CFIN(e_peer,f_peer,key_peer),0
            :: else -> skip
            fi;
            break
        :: d==P && t==EAP_SUCCESS ->
            /* An injected bare EAP-Success before TLS authentication is not
             * sufficient for acceptance in the specification-aligned model. */
            peer_accept=false
        :: else -> skip
        fi
    od;

    if
    :: server_verified ->
        do
        :: deliver?s,d,t,v1,v2,v3 ->
            if
            :: d==P && t==PROTECTED_SUCCESS ->
                protected_success_seen=true;
                if
                :: v1==PSUCCESS(e_peer,f_peer,key_peer) ->
                    protected_success_valid=true;
                    net!P,S,EAP_TLS_ACK,0,0,0
                :: else -> protected_success_valid=false
                fi

            :: d==P && t==EAP_SUCCESS ->
                /* CONTROLLED MUTATION: protected_success_valid is deliberately
                 * omitted from the acceptance guard. */
                peer_accept=server_verified;
                break

            :: d==P && t==EAP_FAILURE ->
                peer_accept=false;
                break

            :: else -> skip
            fi
        od
    :: else -> peer_accept=false
    fi
}

init {
    atomic {
        run Attacker();
        run Server();
        run Peer();
    }
}

/* Security properties for the specification-aligned abstraction. */
ltl server_auth {
    [] (peer_accept -> server_verified)
}
ltl client_auth {
    [] (peer_accept -> client_verified)
}
ltl key_agreement {
    [] ((peer_accept && server_tls_complete) -> (key_peer == key_server))
}
ltl key_secrecy {
    [] (peer_accept -> !attacker_knows_peer_key)
}
ltl protected_success_binding {
    [] (peer_accept -> protected_success_valid)
}
ltl success_ordering {
    [] (eap_success_sent -> (client_verified && server_tls_complete))
}

/* A counterexample to this property is used only as a witness that legitimate
 * successful completion is reachable. */
ltl no_success_run {
    [] !peer_accept
}
