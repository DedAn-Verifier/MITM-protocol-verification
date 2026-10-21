/* Needham-Schroeder public-key protocol: original 1978 form.
 * Symbolic public-key encryption with a bounded Dolev-Yao intruder I.
 *
 * 1. A -> B : {Na,A}_Kb
 * 2. B -> A : {Na,Nb}_Ka
 * 3. A -> B : {Nb}_Kb
 *
 * A may legitimately start a run with I.  Because message 2 does not contain
 * the responder identity, the classic Lowe relay is reachable without any
 * deliberate weakening of the protocol.
 */

mtype = { M1, M2, M3 };
#define A 1
#define B 2
#define I 9
#define NA 11
#define NB 22

/* wire fields: src,dst,type,enc_to,p1,p2,p3 */
chan wire = [10] of { byte,byte,mtype,byte,byte,byte,byte };
chan toA  = [8]  of { byte,mtype,byte,byte,byte,byte };
chan toB  = [8]  of { byte,mtype,byte,byte,byte,byte };

bool A_running=false;
bool B_running=false;
bool A_accept=false;
bool B_accept=false;
byte A_peer=0;
byte B_peer=0;

/* intruder knowledge derived only by Dolev-Yao rules */
bool iknows_Na=false;
bool iknows_Nb=false;

inline route(s,d,t,k,p1,p2,p3) {
    if
    :: d==A -> toA!s,t,k,p1,p2,p3
    :: d==B -> toB!s,t,k,p1,p2,p3
    fi
}

proctype Intruder() {
    byte s,d,k,p1,p2,p3; mtype t;
    byte rs,rd,rk,r1,r2,r3; mtype rt;
    bool stored=false;

    do
    :: wire?s,d,t,k,p1,p2,p3 ->
        /* Decrypt only ciphertext addressed to I (I owns private key Ki). */
        if
        :: k==I && t==M1 ->
            if :: p1==NA -> iknows_Na=true :: else -> skip fi
        :: k==I && t==M3 ->
            if :: p1==NB -> iknows_Nb=true :: else -> skip fi
        :: else -> skip
        fi;

        if
        :: route(s,d,t,k,p1,p2,p3)                    /* forward unchanged */
        :: skip                                        /* suppress */
        :: stored=true;rs=s;rd=d;rt=t;rk=k;r1=p1;r2=p2;r3=p3
        :: stored -> route(rs,rd,rt,rk,r1,r2,r3)      /* replay opaque ciphertext */

        /* Dolev-Yao construction after decrypting A's M1 addressed to I. */
        :: iknows_Na -> route(I,B,M1,B,NA,A,0)

        /* M2 is encrypted for A. I cannot decrypt it, but can relay the
         * original ciphertext unchanged to A. */
        :: t==M2 && k==A -> route(I,A,M2,A,p1,p2,p3)

        /* After A encrypts Nb to I, I learns Nb and can encrypt it for B. */
        :: iknows_Nb -> route(I,B,M3,B,NB,0,0)
        fi
    od
}

proctype Initiator() {
    byte s,k,p1,p2,p3; mtype t;
    A_running=true;

    /* Both choices are legitimate protocol uses: A may choose B or I. */
    if
    :: A_peer=B
    :: A_peer=I
    fi;

    wire!A,A_peer,M1,A_peer,NA,A,0;

    do
    :: toA?s,t,k,p1,p2,p3 ->
        if
        /* Original M2 authenticates Na but carries no responder identity. */
        :: t==M2 && k==A && p1==NA ->
            A_accept=true;
            wire!A,A_peer,M3,A_peer,p2,0,0;
            break
        :: else -> skip
        fi
    od
}

proctype Responder() {
    byte s,k,p1,p2,p3; mtype t;

    do
    :: toB?s,t,k,p1,p2,p3 ->
        if
        :: t==M1 && k==B && p1==NA && p2==A ->
            B_running=true;
            B_peer=A;
            wire!B,A,M2,A,NA,NB,0;
            break
        :: else -> skip
        fi
    od;

    do
    :: toB?s,t,k,p1,p2,p3 ->
        if
        :: t==M3 && k==B && p1==NB ->
            B_accept=true;
            break
        :: else -> skip
        fi
    od
}

init {
    atomic {
        run Intruder();
        run Initiator();
        run Responder();
    }
}

/* Authentication/agreement: if B accepts A, A must have completed a run
 * intended for B.  This is violated by Lowe's attack. */
ltl auth_B_of_A { [] ( B_accept -> (A_accept && A_peer==B) ) }

/* If A completes a run intended for honest B, B must be participating. */
ltl auth_A_of_B { [] ( (A_accept && A_peer==B) -> B_running ) }

/* Na is only required to remain secret from I when A intended an honest peer. */
ltl honest_Na_secrecy { [] ( (A_peer==B) -> !iknows_Na ) }

/* If B accepts believing it authenticated A, B's nonce should not be known
 * to I.  Lowe's trace violates this as I learns Nb from A's M3 to I. */
ltl responder_Nb_secrecy { [] ( B_accept -> !iknows_Nb ) }

/* Witnesses: counterexamples prove reachability. */
ltl no_honest_success { [] (!(A_accept && B_accept && A_peer==B)) }
ltl no_lowe_attack { [] (!(B_accept && A_peer==I && iknows_Nb)) }
