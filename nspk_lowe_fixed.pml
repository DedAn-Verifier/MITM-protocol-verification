/* Lowe-corrected Needham-Schroeder public-key protocol.
 * Correction: responder identity B is included in message 2.
 *
 * 1. A -> B : {Na,A}_Kb
 * 2. B -> A : {Na,Nb,B}_Ka
 * 3. A -> B : {Nb}_Kb
 */

mtype = { M1, M2, M3 };
#define A 1
#define B 2
#define I 9
#define NA 11
#define NB 22

chan wire = [10] of { byte,byte,mtype,byte,byte,byte,byte };
chan toA  = [8]  of { byte,mtype,byte,byte,byte,byte };
chan toB  = [8]  of { byte,mtype,byte,byte,byte,byte };

bool A_running=false;
bool B_running=false;
bool A_accept=false;
bool B_accept=false;
byte A_peer=0;
byte B_peer=0;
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
        if
        :: k==I && t==M1 -> if :: p1==NA -> iknows_Na=true :: else -> skip fi
        :: k==I && t==M3 -> if :: p1==NB -> iknows_Nb=true :: else -> skip fi
        :: else -> skip
        fi;

        if
        :: route(s,d,t,k,p1,p2,p3)
        :: skip
        :: stored=true;rs=s;rd=d;rt=t;rk=k;r1=p1;r2=p2;r3=p3
        :: stored -> route(rs,rd,rt,rk,r1,r2,r3)
        :: iknows_Na -> route(I,B,M1,B,NA,A,0)
        :: t==M2 && k==A -> route(I,A,M2,A,p1,p2,p3)
        :: iknows_Nb -> route(I,B,M3,B,NB,0,0)
        fi
    od
}

proctype Initiator() {
    byte s,k,p1,p2,p3; mtype t;
    A_running=true;
    if :: A_peer=B :: A_peer=I fi;
    wire!A,A_peer,M1,A_peer,NA,A,0;

    do
    :: toA?s,t,k,p1,p2,p3 ->
        if
        /* Lowe correction: authenticated responder identity must match the
         * peer A intended to contact. */
        :: t==M2 && k==A && p1==NA && p3==A_peer ->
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
            B_running=true; B_peer=A;
            wire!B,A,M2,A,NA,NB,B;
            break
        :: else -> skip
        fi
    od;

    do
    :: toB?s,t,k,p1,p2,p3 ->
        if
        :: t==M3 && k==B && p1==NB -> B_accept=true; break
        :: else -> skip
        fi
    od
}

init { atomic { run Intruder(); run Initiator(); run Responder(); } }

ltl auth_B_of_A { [] ( B_accept -> (A_accept && A_peer==B) ) }
ltl auth_A_of_B { [] ( (A_accept && A_peer==B) -> B_running ) }
ltl honest_Na_secrecy { [] ( (A_peer==B) -> !iknows_Na ) }
ltl responder_Nb_secrecy { [] ( B_accept -> !iknows_Nb ) }
ltl no_honest_success { [] (!(A_accept && B_accept && A_peer==B)) }
