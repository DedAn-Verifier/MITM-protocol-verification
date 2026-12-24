/*
 * STS controlled mutation based on the weakening discussed by
 * Diffie, van Oorschot and Wiener: authentication is uncoupled from
 * the Diffie-Hellman key exchange.
 *
 * The message skeleton and encryption-under-K key confirmation are retained,
 * but the signatures authenticate fixed identity/challenge context instead of
 * the DH exponentials.  Therefore an intruder who substitutes its own DH
 * contributions can establish two endpoint-side keys, decrypt and re-encrypt
 * the valid authentication tokens, and make A and B authenticate each other
 * while neither shares the accepted key with the other.
 *
 * This is deliberately a mutation, not the STS protocol itself.
 */

mtype = { M1, M2, M3 };

#define I 9
#define GX_A 10
#define GX_I 30
#define GY_B 20
#define GY_I 40
#define AUTH_B 71
#define AUTH_A 72

chan initiator_to_attacker	= [16] of { mtype, byte, byte, byte };
chan responder_to_attacker	= [16] of { mtype, byte, byte, byte };

chan attacker_to_initiator = [16] of { mtype, byte, byte, byte };
chan attacker_to_responder = [16] of { mtype, byte, byte, byte };

byte gx_a=GX_A;
byte gx_b=0;
byte gy_b=GY_B;
byte gy_a=0;
byte key_a=0;
byte key_b=0;

bool A_verified=false;
bool B_verified=false;
bool A_accept=false;
bool B_accept=false;
bool A_key_confirmed=false;
bool B_key_confirmed=false;
bool attacker_knows_key_a=false;
bool attacker_knows_key_b=false;
bool mitm_rewrapped_b=false;
bool mitm_rewrapped_a=false;

#define KDF(gx,gy) (((2*(gx)) + 3*(gy) + 11) % 251)

proctype Attacker() {
    byte v1,v2,v3; mtype t;

    do
    :: len(initiator_to_attacker) > 0 -> /* initiator send: M1, M3 */
		initiator_to_attacker ? t,v1,v2,v3 ->
        if
        :: t==M1 ->
            /* Substitute I's g^i toward B. */
            attacker_to_responder ! t,GX_I,0,0
        :: t==M3 ->
            /* Rewrap A's valid independent authentication token from key_a
               to key_b. */
            if
            :: attacker_knows_key_a && attacker_knows_key_b ->
                mitm_rewrapped_a=true;
                attacker_to_responder ! M3,AUTH_A,key_b,0
            :: else ->
				attacker_to_responder ! t,v1,v2,v3
            fi
        fi
	:: len(responder_to_attacker) > 0 -> /* responder send: M2 */
		responder_to_attacker ? t,v1,v2,v3 ->
        if
        :: t==M2 ->
            /* B sends gy, AUTH_B encrypted under key_b.
               The intruder knows key_b because B used GX_I.  It also knows
               the client-side key obtained when it substitutes GY_I for A.
               Re-encrypt the same valid signature token under key_a. */
            if
            :: attacker_knows_key_b ->
                attacker_knows_key_a=true;
                mitm_rewrapped_b=true;
                attacker_to_initiator ! M2,GY_I,AUTH_B,KDF(GX_A,GY_I)
            :: else ->
				attacker_to_initiator ! t,v1,v2,v3
            fi
        fi	
    od
}

proctype Responder() {
    byte v1,v2,v3; mtype t;

    do
    :: attacker_to_responder ? t,v1,v2,v3 ->
        if
        :: t==M1 ->
            gx_b=v1;
            key_b=KDF(gx_b,gy_b);
            if :: gx_b==GX_I -> attacker_knows_key_b=true :: else -> skip fi;
            break
        :: else -> skip
        fi
    od;

    /* Signature AUTH_B is independent of gx,gy; only its encryption uses key_b. */
    responder_to_attacker ! M2,gy_b,AUTH_B,key_b;

    do
    :: attacker_to_responder ? t,v1,v2,v3 ->
        if
        :: t==M3 ->
            if
            :: v1==AUTH_A && v2==key_b ->
                B_verified=true;
                B_key_confirmed=true;
                B_accept=true
            :: else ->
                B_verified=false;
                B_key_confirmed=false;
                B_accept=false
            fi;
            break
        :: else -> skip
        fi
    od
}

proctype Initiator() {
    byte v1,v2,v3; mtype t;

    initiator_to_attacker ! M1,gx_a,0,0;

    do
    :: attacker_to_initiator ? t,v1,v2,v3 ->
        if
        :: t==M2 ->
            gy_a=v1;
            key_a=KDF(gx_a,gy_a);
            if :: gy_a==GY_I -> attacker_knows_key_a=true :: else -> skip fi;

            if
            :: v2==AUTH_B && v3==key_a ->
                A_verified=true;
                A_key_confirmed=true;
                A_accept=true;
                initiator_to_attacker ! M3,AUTH_A,key_a,0
            :: else ->
                A_verified=false;
                A_key_confirmed=false;
                A_accept=false
            fi;
            break
        :: else -> skip
        fi
    od
}

init {
    atomic {
        run Attacker();
        run Responder();
        run Initiator();
    }
}

ltl initiator_auth {
    [] (A_accept -> A_verified)
}
ltl responder_auth {
    [] (B_accept -> B_verified)
}
ltl key_agreement {
    [] ((A_accept && B_accept) -> (key_a==key_b))
}
ltl key_secrecy {
    [] ((A_accept || B_accept) -> (!attacker_knows_key_a && !attacker_knows_key_b))
}
ltl authentication_key_binding {
    [] ((A_accept && B_accept) ->
        (key_a==key_b && !mitm_rewrapped_a && !mitm_rewrapped_b))
}
ltl key_confirmation {
    [] ((A_accept -> A_key_confirmed) && (B_accept -> B_key_confirmed))
}
ltl no_mitm_success {
    [] !(A_accept && B_accept && A_verified && B_verified && key_a!=key_b &&
         attacker_knows_key_a && attacker_knows_key_b)
}
