/*
 * TLS 1.3 full handshake with certificate-based client authentication.
 * Specification-aligned finite abstraction of RFC 8446.
 *
 * Preserved security dependencies:
 *  - ClientHello and ServerHello carry ephemeral (EC)DHE key shares.
 *  - the two key shares determine the handshake secret used to protect
 *    the remainder of the handshake;
 *  - server CertificateVerify authenticates the server-side handshake
 *    transcript, including both key shares;
 *  - server Finished confirms the server handshake transcript/key;
 *  - CertificateRequest precedes certificate-based client authentication;
 *  - client CertificateVerify authenticates the client-side transcript;
 *  - client Finished confirms the completed client authentication flight;
 *  - acceptance occurs only after the corresponding CertificateVerify and
 *    Finished checks succeed.
 *
 * Certificates and trust-anchor validation are abstracted as already valid.
 * Cryptographic terms are ideal symbolic objects.  The model is finite and
 * does not represent byte-level TLS or the complete HKDF schedule.
 */

mtype = { CH, SH, EE, CREQ, SCERT, SCV, SFIN, CCERT, CCV, CFIN };

#define C 1
#define S 2
#define I 9

#define E_C 10
#define E_I 30
#define F_S 20
#define F_I 40

#define CERT_S 61
#define CERT_C 62
#define SIG_S 71
#define SIG_C 72
#define FIN_S 81
#define FIN_C 82

chan net     = [20] of { byte, byte, mtype, byte, byte, byte, byte };
chan deliver = [20] of { byte, byte, mtype, byte, byte, byte, byte };

/* endpoint views of the key-exchange transcript */
byte e_client = E_C;
byte e_server = 0;
byte f_server = F_S;
byte f_client = 0;

byte key_client = 0;
byte key_server = 0;

/* transcript carried by the authentic signatures */
byte server_sig_e = 0;
byte server_sig_f = 0;
byte client_sig_e = 0;
byte client_sig_f = 0;

/* key/transcript used to create Finished */
byte sfin_e = 0;
byte sfin_f = 0;
byte sfin_key = 0;
byte cfin_e = 0;
byte cfin_f = 0;
byte cfin_key = 0;

bool server_cert_seen = false;
bool client_cert_seen = false;
bool cert_request_seen = false;
bool server_verified = false;
bool client_verified = false;
bool server_finished_ok = false;
bool client_finished_ok = false;
bool client_accept = false;
bool server_accept = false;
bool client_finished_sent = false;

bool attacker_knows_client_key = false;
bool attacker_knows_server_key = false;
bool attack_sub_e = false;
bool attack_sub_f = false;
bool replay_attempted = false;
bool scv_rewrapped = false;
bool ccv_rewrapped = false;

#define KDF(e,f) (((2*(e)) + 3*(f) + 7) % 251)

/*
 * The attacker has complete network control for the represented term algebra.
 * Public key shares may be replaced by the intruder's own shares.  Certificates
 * and signed terms may be replayed, but the intruder cannot construct SIG_S or
 * SIG_C on a new transcript because the long-term private keys are uncompromised.
 * If an intruder share is accepted by an endpoint, the intruder can derive the
 * corresponding endpoint-side DH secret and can therefore re-protect or forge
 * Finished terms under that endpoint-side handshake key.
 */
proctype Attacker() {
    byte s,d,v1,v2,v3,v4; mtype t;
    byte rs=0,rd=0,rv1=0,rv2=0,rv3=0,rv4=0; mtype rt;
    bool have=false, replayed=false;
    bool sub_e=false, sub_f=false;
    bool forged_sfin=false, forged_cfin=false;

    do
    :: net?s,d,t,v1,v2,v3,v4 ->
        if
        :: t==CH ->
            if
            :: deliver!s,d,t,v1,v2,v3,v4
            :: !sub_e -> sub_e=true; attack_sub_e=true; deliver!s,d,t,E_I,0,0,0
            :: skip
            fi

        :: t==SH ->
            if
            :: deliver!s,d,t,v1,v2,v3,v4
            :: !sub_f -> sub_f=true; attack_sub_f=true; deliver!s,d,t,F_I,0,0,0
            :: skip
            fi

        :: t==SCV ->
            if
            :: deliver!s,d,t,v1,v2,v3,v4
            :: attacker_knows_server_key && attacker_knows_client_key ->
                scv_rewrapped=true; deliver!s,d,t,v1,v2,v3,key_client
            :: skip
            :: !have -> have=true; rs=s; rd=d; rt=t; rv1=v1; rv2=v2; rv3=v3; rv4=v4
            fi

        :: t==CCV ->
            if
            :: deliver!s,d,t,v1,v2,v3,v4
            :: attacker_knows_server_key && attacker_knows_client_key ->
                ccv_rewrapped=true; deliver!s,d,t,v1,v2,v3,key_server
            :: skip
            :: !have -> have=true; rs=s; rd=d; rt=t; rv1=v1; rv2=v2; rv3=v3; rv4=v4
            fi

        :: else ->
            if
            :: deliver!s,d,t,v1,v2,v3,v4
            :: skip
            :: !have ->
                have=true; rs=s; rd=d; rt=t;
                rv1=v1; rv2=v2; rv3=v3; rv4=v4
            fi
        fi

    :: have && !replayed ->
        replayed=true; replay_attempted=true;
        deliver!rs,rd,rt,rv1,rv2,rv3,rv4

    /* If the intruder knows the client-side handshake key, it may forge a
       Finished term for the client's local transcript. */
    :: attacker_knows_client_key && !forged_sfin ->
        forged_sfin=true;
        deliver!I,C,SFIN,e_client,f_client,key_client,FIN_S

    /* Likewise for a server-side Finished.  This does not forge a
       CertificateVerify signature. */
    :: attacker_knows_server_key && !forged_cfin ->
        forged_cfin=true;
        deliver!I,S,CFIN,e_server,f_server,key_server,FIN_C
    od
}

proctype Server() {
    byte s,d,v1,v2,v3,v4; mtype t;

    /* ClientHello */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if
        :: d==S && t==CH ->
            e_server=v1;
            key_server=KDF(e_server,f_server);
            if :: e_server==E_I -> attacker_knows_server_key=true :: else -> skip fi;
            break
        :: else -> skip
        fi
    od;

    net!S,C,SH,f_server,0,0,0;
    net!S,C,EE,0,0,0,0;
    net!S,C,CREQ,1,0,0,0;
    net!S,C,SCERT,CERT_S,0,0,0;

    /* CertificateVerify signs the server's transcript view. */
    server_sig_e=e_server; server_sig_f=f_server;
    net!S,C,SCV,server_sig_e,server_sig_f,SIG_S,key_server;

    /* Finished authenticates the transcript with the server handshake key. */
    sfin_e=e_server; sfin_f=f_server; sfin_key=key_server;
    net!S,C,SFIN,sfin_e,sfin_f,sfin_key,FIN_S;

    /* Client certificate */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if
        :: d==S && t==CCERT && v1==CERT_C ->
            client_cert_seen=true;
            break
        :: else -> skip
        fi
    od;

    /* Client CertificateVerify */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if
        :: d==S && t==CCV ->
            if
            :: client_cert_seen && v3==SIG_C && v4==key_server &&
               v1==client_sig_e && v2==client_sig_f &&
               v1==e_server && v2==f_server ->
                client_verified=true
            :: else -> client_verified=false
            fi;
            break
        :: else -> skip
        fi
    od;

    /* Client Finished */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if
        :: d==S && t==CFIN ->
            cfin_e=v1; cfin_f=v2; cfin_key=v3;
            if
            :: v4==FIN_C && v1==e_server && v2==f_server &&
               v3==key_server -> client_finished_ok=true
            :: else -> client_finished_ok=false
            fi;
            if
            :: client_verified && client_finished_ok -> server_accept=true
            :: else -> server_accept=false
            fi;
            break
        :: else -> skip
        fi
    od
}

proctype Client() {
    byte s,d,v1,v2,v3,v4; mtype t;

    net!C,S,CH,e_client,0,0,0;

    /* ServerHello and local handshake key */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if
        :: d==C && t==SH ->
            f_client=v1;
            key_client=KDF(e_client,f_client);
            if :: f_client==F_I -> attacker_knows_client_key=true :: else -> skip fi;
            break
        :: else -> skip
        fi
    od;

    /* EncryptedExtensions */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if :: d==C && t==EE -> break :: else -> skip fi
    od;

    /* CertificateRequest */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if :: d==C && t==CREQ && v1==1 -> cert_request_seen=true; break :: else -> skip fi
    od;

    /* Server certificate */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if
        :: d==C && t==SCERT && v1==CERT_S -> server_cert_seen=true; break
        :: else -> skip
        fi
    od;

    /* Server CertificateVerify */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if
        :: d==C && t==SCV ->
            if
            :: server_cert_seen && v3==SIG_S && v4==key_client &&
               v1==server_sig_e && v2==server_sig_f &&
               v1==e_client && v2==f_client ->
                server_verified=true
            :: else -> server_verified=false
            fi;
            break
        :: else -> skip
        fi
    od;

    /* Server Finished */
    do
    :: deliver?s,d,t,v1,v2,v3,v4 ->
        if
        :: d==C && t==SFIN ->
            if
            :: v4==FIN_S && v1==e_client && v2==f_client &&
               v3==key_client -> server_finished_ok=true
            :: else -> server_finished_ok=false
            fi;
            break
        :: else -> skip
        fi
    od;

    if
    :: server_verified && server_finished_ok && cert_request_seen ->
        net!C,S,CCERT,CERT_C,0,0,0;
        client_sig_e=e_client; client_sig_f=f_client;
        net!C,S,CCV,client_sig_e,client_sig_f,SIG_C,key_client;
        cfin_e=e_client; cfin_f=f_client; cfin_key=key_client;
        net!C,S,CFIN,cfin_e,cfin_f,cfin_key,FIN_C;
        client_finished_sent=true;
        client_accept=true
    :: else -> client_accept=false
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
    [] (client_accept -> (server_verified && server_finished_ok))
}
ltl client_auth {
    [] (server_accept -> (client_verified && client_finished_ok))
}
ltl key_agreement {
    [] ((client_accept && server_accept) -> (key_client == key_server))
}
ltl key_secrecy {
    [] ((client_accept || server_accept) ->
        (!attacker_knows_client_key && !attacker_knows_server_key))
}
ltl transcript_binding {
    [] ((client_accept -> (server_sig_e==e_client && server_sig_f==f_client)) &&
        (server_accept -> (client_sig_e==e_server && client_sig_f==f_server)))
}
ltl client_auth_requested {
    [] (server_accept -> (cert_request_seen && client_cert_seen))
}
ltl acceptance_ordering {
    [] ((client_accept -> (server_verified && server_finished_ok && client_finished_sent)) &&
        (server_accept -> (client_verified && client_finished_ok)))
}

/* Reachability checks used to show that active substitutions and replay are represented. */
ltl no_dh_substitution_attempt {
    [] !(attack_sub_e || attack_sub_f)
}
ltl no_replay_attempt {
    [] !replay_attempted
}

/* A counterexample to this negated reachability property is a witness. */
ltl no_success_run {
    [] !(client_accept && server_accept && server_verified && client_verified &&
         server_finished_ok && client_finished_ok && (key_client==key_server))
}
