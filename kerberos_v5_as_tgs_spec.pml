/* Kerberos V5 AS/TGS abstraction aligned with RFC 4120.
 * Scope: AS exchange obtaining a TGT, followed by a TGS exchange obtaining
 * a service ticket.  Cryptography is symbolic: ciphertext/ticket tokens are
 * opaque to the network attacker unless the corresponding key is known.
 *
 * AS:  C -> AS  : AS_REQ(C,TGS,nonce)
 *      AS -> C  : AS_REP( {Kc,tgs,nonce}_Kc , TGT_C )
 * TGS: C -> TGS : TGS_REQ(TGT_C, Auth_C, Service)
 *      TGS -> C : TGS_REP( {Kc,s,...}_Kc,tgs , Ticket_C,S )
 *
 * The authenticator is fresh and single-use in this finite model.  The
 * attacker is preloaded with one stale old ticket/authenticator pair so SPIN
 * also explores an explicit replay/freshness attack attempt.
 */

mtype = { AS_REQ, AS_REP, TGS_REQ, TGS_REP };

#define C        1
#define ASRV     2
#define TGSRV    3
#define X        9
#define SERVICE  8

/* symbolic plaintext/key identifiers */
#define NONCE1       11
#define K_C_TGS      21
#define K_C_SVC      22
#define AUTH_TIME    31

/* opaque symbolic ciphertext/ticket terms */
#define AS_ENCPART_GOOD   41   /* {K_C_TGS, NONCE1, ...}_Kc */
#define TGT_GOOD          42   /* {C,K_C_TGS,...}_Ktgs */
#define AUTH_GOOD         43   /* {C,AUTH_TIME,...}_K_C_TGS */
#define TGS_ENCPART_GOOD  44   /* {K_C_SVC, ...}_K_C_TGS */
#define ST_GOOD           45   /* {C,K_C_SVC,...}_Kservice */

/* previously observed but stale encrypted material */
#define TGT_OLD           51
#define AUTH_OLD_STALE    52

#define BADTERM           99

chan wire  = [10] of { byte, byte, mtype, byte, byte, byte };
chan toC   = [8]  of { byte, mtype, byte, byte, byte };
chan toAS  = [8]  of { byte, mtype, byte, byte, byte };
chan toTGS = [8]  of { byte, mtype, byte, byte, byte };

/* protocol state */
bool got_tgt = false;
bool got_service_ticket = false;
bool tgs_verified = false;
bool freshness_ok = false;
bool replay_ok = false;
bool auth_used = false;
byte tgs_issue_count = 0;

/* Dolev-Yao knowledge of secret keys/derived session keys.  Long-term honest
 * keys are initially uncompromised.  The attacker can derive session keys
 * only if it learns a protecting key. */
bool iknows_Kc = false;
bool iknows_Ktgs = false;
bool iknows_Kservice = false;
bool iknows_K_C_TGS = false;
bool iknows_K_C_SVC = false;

/* observable encrypted terms that can be stored/replayed */
bool knows_tgt_good = false;
bool knows_auth_good = false;
bool knows_tgsrep_good = false;

/* explicit attack-attempt evidence */
bool replay_attempted = false;
bool replay_rejected = false;
bool stale_attempted = false;
bool stale_rejected = false;

inline route(s,d,t,a,b,c) {
    if
    :: d==C     -> toC!s,t,a,b,c
    :: d==ASRV  -> toAS!s,t,a,b,c
    :: d==TGSRV -> toTGS!s,t,a,b,c
    fi
}

proctype Attacker() {
    byte s,d,a,b,c; mtype t;
    byte rs,rd,ra,rb,rc; mtype rt;
    bool stored = false;

    do
    :: wire?s,d,t,a,b,c ->
        /* symbolic knowledge closure for terms visible under known keys */
        if
        :: t==AS_REP ->
            knows_tgt_good = (b==TGT_GOOD) || knows_tgt_good;
            if
            :: a==AS_ENCPART_GOOD && iknows_Kc -> iknows_K_C_TGS = true
            :: b==TGT_GOOD && iknows_Ktgs -> iknows_K_C_TGS = true
            :: else -> skip
            fi
        :: t==TGS_REQ ->
            if
            :: a==TGT_GOOD -> knows_tgt_good = true
            :: else -> skip
            fi;
            if
            :: b==AUTH_GOOD -> knows_auth_good = true
            :: else -> skip
            fi
        :: t==TGS_REP ->
            knows_tgsrep_good = true;
            if
            :: a==TGS_ENCPART_GOOD && iknows_K_C_TGS -> iknows_K_C_SVC = true
            :: b==ST_GOOD && iknows_Kservice -> iknows_K_C_SVC = true
            :: else -> skip
            fi
        :: else -> skip
        fi;

        if
        :: route(s,d,t,a,b,c)                     /* forward unchanged */
        :: skip                                   /* suppress */
        :: stored=true; rs=s;rd=d;rt=t;ra=a;rb=b;rc=c /* store */
        :: stored -> route(rs,rd,rt,ra,rb,rc)     /* replay stored */

        /* construct only from terms available to the attacker */
        :: knows_tgt_good && knows_auth_good ->
             route(X,TGSRV,TGS_REQ,TGT_GOOD,AUTH_GOOD,SERVICE)

        /* stale ciphertexts from an earlier execution are known as opaque
         * terms and may always be replayed. */
        :: stale_attempted=true;
           route(X,TGSRV,TGS_REQ,TGT_OLD,AUTH_OLD_STALE,SERVICE)

        /* malformed public request / garbage injection */
        :: route(X,ASRV,AS_REQ,BADTERM,SERVICE,0)
        :: route(X,TGSRV,TGS_REQ,BADTERM,BADTERM,SERVICE)
        fi
    od
}

proctype AuthenticationServer() {
    byte s,a,b,c; mtype t;

    do
    :: toAS?s,t,a,b,c ->
        if
        :: t==AS_REQ && a==NONCE1 && b==SERVICE ->
            /* AS enc-part is encrypted in the client's long-term key; the
             * TGT is encrypted in the TGS long-term key. */
            wire!ASRV,C,AS_REP,AS_ENCPART_GOOD,TGT_GOOD,NONCE1;
            break
        :: else -> skip
        fi
    od
}

proctype TicketGrantingServer() {
    byte s,a,b,c; mtype t;

    do
    :: toTGS?s,t,a,b,c ->
        if
        /* current valid TGT + fresh authenticator */
        :: t==TGS_REQ && a==TGT_GOOD && b==AUTH_GOOD && c==SERVICE && !auth_used ->
            auth_used = true;
            tgs_verified = true;
            freshness_ok = true;
            replay_ok = true;
            tgs_issue_count++;
            wire!TGSRV,C,TGS_REP,TGS_ENCPART_GOOD,ST_GOOD,SERVICE

        /* replay of the same valid authenticator is rejected */
        :: t==TGS_REQ && a==TGT_GOOD && b==AUTH_GOOD && c==SERVICE && auth_used ->
            replay_attempted = true;
            replay_rejected = true

        /* old ticket/authenticator material fails freshness validation */
        :: t==TGS_REQ && a==TGT_OLD && b==AUTH_OLD_STALE && c==SERVICE ->
            stale_attempted = true;
            stale_rejected = true

        :: else -> skip
        fi
    od
}

proctype Client() {
    byte s,a,b,c; mtype t;

    wire!C,ASRV,AS_REQ,NONCE1,SERVICE,0;

    do
    :: toC?s,t,a,b,c ->
        if
        :: t==AS_REP && a==AS_ENCPART_GOOD && b==TGT_GOOD && c==NONCE1 ->
            got_tgt = true;
            /* decryption of AS_ENCPART_GOOD under Kc yields K_C_TGS */
            wire!C,TGSRV,TGS_REQ,TGT_GOOD,AUTH_GOOD,SERVICE;
            break
        :: else -> skip
        fi
    od;

    do
    :: toC?s,t,a,b,c ->
        if
        :: t==TGS_REP && a==TGS_ENCPART_GOOD && b==ST_GOOD && c==SERVICE && tgs_verified ->
            got_service_ticket = true;
            break
        :: else -> skip
        fi
    od
}

init {
    atomic {
        run Attacker();
        run AuthenticationServer();
        run TicketGrantingServer();
        run Client();
    }
}

/* Security properties */
ltl tgt_key_secrecy     { [] ( got_tgt -> !iknows_K_C_TGS ) }
ltl tgs_auth            { [] ( got_service_ticket -> tgs_verified ) }
ltl service_key_secrecy { [] ( got_service_ticket -> !iknows_K_C_SVC ) }
ltl freshness           { [] ( got_service_ticket -> freshness_ok ) }
ltl replay_resistance   { [] ( tgs_issue_count <= 1 ) }

/* Witness properties: counterexamples demonstrate reachability. */
ltl no_success_run      { [] (!got_service_ticket) }
ltl no_replay_attempt   { [] (!replay_attempted) }
ltl no_stale_attempt    { [] (!stale_attempted) }
