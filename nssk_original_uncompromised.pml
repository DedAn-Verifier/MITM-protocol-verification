#define COMPROMISED_OLD 0
/* Needham-Schroeder symmetric-key protocol (1978), symbolic abstraction.
 *
 * 1. A -> S : A,B,Na
 * 2. S -> A : {Na,B,Kab,{Kab,A}_Kbs}_Kas
 * 3. A -> B : {Kab,A}_Kbs
 * 4. B -> A : {Nb}_Kab
 * 5. A -> B : {f(Nb)}_Kab
 *
 * COMPROMISED_OLD determines only initial attacker knowledge; the protocol
 * itself is identical in both generated models.  When enabled, I initially
 * knows a previously compromised old session key and its recorded ticket,
 * reproducing the Denning-Sacco replay scenario against the original protocol.
 */

mtype = { REQ, REP, TICKET, CHALL, RESP };
#define A 1
#define B 2
#define S 3
#define I 9

#define K_NONE   0
#define KAS      10
#define KBS      11
#define KAB_NEW  20
#define KAB_OLD  21
#define NA       30
#define NB       40
#define FNB      39
#define TICKET_NEW 50
#define TICKET_OLD 51

/* src,dst,type,protection-key,p1,p2,p3,p4 */
chan wire = [12] of { byte,byte,mtype,byte,byte,byte,byte,byte };
chan toA  = [8] of { byte,mtype,byte,byte,byte,byte,byte };
chan toB  = [8] of { byte,mtype,byte,byte,byte,byte,byte };
chan toS  = [8] of { byte,mtype,byte,byte,byte,byte,byte };

bool A_running=false;
bool B_running=false;
bool A_accept=false;
bool B_accept=false;
byte A_key=0;
byte B_key=0;
bool B_used_old_ticket=false;

/* attacker knowledge */
bool iknows_KAS=false;
bool iknows_KBS=false;
bool iknows_KAB_NEW=false;
bool iknows_KAB_OLD=false;
bool iknows_NB=false;
bool knows_ticket_new=false;
bool knows_ticket_old=false;

inline route(s,d,t,k,p1,p2,p3,p4) {
    if
    :: d==A -> toA!s,t,k,p1,p2,p3,p4
    :: d==B -> toB!s,t,k,p1,p2,p3,p4
    :: d==S -> toS!s,t,k,p1,p2,p3,p4
    fi
}

proctype Intruder() {
    byte s,d,k,p1,p2,p3,p4; mtype t;
    byte rs,rd,rk,r1,r2,r3,r4; mtype rt;
    bool stored=false;

    /* Initial knowledge for the known old-key compromise scenario. */
    if
    :: COMPROMISED_OLD -> iknows_KAB_OLD=true; knows_ticket_old=true
    :: else -> skip
    fi;

    do
    :: wire?s,d,t,k,p1,p2,p3,p4 ->
        /* Knowledge closure based on known decryption keys. */
        if
        :: t==REP && k==KAS && iknows_KAS ->
            if :: p3==KAB_NEW -> iknows_KAB_NEW=true :: else -> skip fi;
            if :: p4==TICKET_NEW -> knows_ticket_new=true :: else -> skip fi
        :: t==TICKET && k==KBS ->
            /* ciphertext token itself is observable/replayable */
            if :: p1==TICKET_NEW -> knows_ticket_new=true
               :: p1==TICKET_OLD -> knows_ticket_old=true
               :: else -> skip
            fi;
            if
            :: iknows_KBS && p1==TICKET_NEW -> iknows_KAB_NEW=true
            :: iknows_KBS && p1==TICKET_OLD -> iknows_KAB_OLD=true
            :: else -> skip
            fi
        :: t==CHALL && k==KAB_NEW && iknows_KAB_NEW -> if :: p1==NB -> iknows_NB=true :: else -> skip fi
        :: t==CHALL && k==KAB_OLD && iknows_KAB_OLD -> if :: p1==NB -> iknows_NB=true :: else -> skip fi
        :: else -> skip
        fi;

        if
        :: route(s,d,t,k,p1,p2,p3,p4)                    /* forward */
        :: skip                                           /* suppress */
        :: stored=true;rs=s;rd=d;rt=t;rk=k;r1=p1;r2=p2;r3=p3;r4=p4
        :: stored -> route(rs,rd,rt,rk,r1,r2,r3,r4)      /* replay */

        /* Construct/replay an old ticket only if it is in intruder knowledge. */
        :: knows_ticket_old -> route(I,B,TICKET,KBS,TICKET_OLD,0,0,0)

        /* With the compromised old session key, decrypt B's challenge and
         * construct the correct response under that same old key. */
        :: iknows_KAB_OLD && iknows_NB -> route(I,B,RESP,KAB_OLD,FNB,0,0,0)
        fi
    od
}

proctype Server() {
    byte s,k,p1,p2,p3,p4; mtype t;
    do
    :: toS?s,t,k,p1,p2,p3,p4 ->
        if
        :: t==REQ && k==K_NONE && p1==A && p2==B && p3==NA ->
            /* Outer REP is protected with Kas; ticket remains opaque to A. */
            wire!S,A,REP,KAS,NA,B,KAB_NEW,TICKET_NEW;
            break
        :: else -> skip
        fi
    od
}

proctype Initiator() {
    byte s,k,p1,p2,p3,p4; mtype t;
    A_running=true;
    wire!A,S,REQ,K_NONE,A,B,NA,0;

    do
    :: toA?s,t,k,p1,p2,p3,p4 ->
        if
        :: t==REP && k==KAS && p1==NA && p2==B && p3==KAB_NEW && p4==TICKET_NEW ->
            A_key=KAB_NEW;
            wire!A,B,TICKET,KBS,TICKET_NEW,0,0,0;
            break
        :: else -> skip
        fi
    od;

    do
    :: toA?s,t,k,p1,p2,p3,p4 ->
        if
        /* A can decrypt/respond only if the challenge uses its current Kab. */
        :: t==CHALL && k==A_key && p1==NB ->
            wire!A,B,RESP,A_key,FNB,0,0,0;
            A_accept=true;
            break
        :: else -> skip
        fi
    od
}

proctype Responder() {
    byte s,k,p1,p2,p3,p4; mtype t;
    do
    :: toB?s,t,k,p1,p2,p3,p4 ->
        if
        :: t==TICKET && k==KBS && p1==TICKET_NEW ->
            B_running=true; B_key=KAB_NEW; B_used_old_ticket=false;
            wire!B,A,CHALL,B_key,NB,0,0,0;
            break
        :: t==TICKET && k==KBS && p1==TICKET_OLD ->
            B_running=true; B_key=KAB_OLD; B_used_old_ticket=true;
            wire!B,A,CHALL,B_key,NB,0,0,0;
            break
        :: else -> skip
        fi
    od;

    do
    :: toB?s,t,k,p1,p2,p3,p4 ->
        if
        :: t==RESP && k==B_key && p1==FNB -> B_accept=true; break
        :: else -> skip
        fi
    od
}

init { atomic { run Intruder(); run Server(); run Initiator(); run Responder(); } }

/* Authentication/agreement properties. */
ltl auth_B_of_A { [] ( B_accept -> (A_running && A_key==B_key) ) }
ltl auth_A_of_B { [] ( A_accept -> (B_running && A_key==B_key) ) }

/* Current newly issued session key remains secret. */
ltl current_key_secrecy { [] ( A_key==KAB_NEW -> !iknows_KAB_NEW ) }

/* Any key actually accepted by B should not already be known to I. */
ltl accepted_key_secrecy {
    [] ( B_accept -> !((B_key==KAB_OLD && iknows_KAB_OLD) ||
                        (B_key==KAB_NEW && iknows_KAB_NEW)) )
}

/* Replay/freshness requirement for the accepted session. */
ltl replay_resistance { [] ( B_accept -> !B_used_old_ticket ) }

ltl no_honest_success { [] (!(A_accept && B_accept && A_key==KAB_NEW && B_key==KAB_NEW)) }
ltl no_old_key_attack { [] (!(B_accept && B_used_old_ticket && iknows_KAB_OLD)) }
