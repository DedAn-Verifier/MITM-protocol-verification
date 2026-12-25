/*
 * Basic Station-to-Station (STS) protocol.
 * Specification-aligned finite abstraction of Diffie, van Oorschot and Wiener.
 *
 * Basic flow:
 *   A -> B : g^x
 *   B -> A : g^y, E_K( Sig_B(g^y,g^x) )
 *   A -> B :       E_K( Sig_A(g^x,g^y) )
 *
 * Authentic long-term signature public keys are assumed to be pre-established,
 * matching the basic STS presentation. The encrypted signatures provide key
 * confirmation and the signatures bind both ephemeral DH contributions to the run.
 */

mtype = { M1, M2, M3 };

#define I 9
#define GX_A 10
#define GX_I 30
#define GY_B 20
#define GY_I 40
#define SIG_B 71
#define SIG_A 72

chan initiator_to_attacker = [12] of { mtype, byte, byte, byte, byte, byte };
chan responder_to_attacker = [12] of { mtype, byte, byte, byte, byte, byte };
chan attacker_to_initiator = [12] of { mtype, byte, byte, byte, byte, byte };
chan attacker_to_responder = [12] of { mtype, byte, byte, byte, byte, byte };

byte gx_a=GX_A;
byte gx_b=0;
byte gy_b=GY_B;
byte gy_a=0;
byte key_a=0;
byte key_b=0;

/* exact signed transcript of each honest proof */
byte b_sig_first=0;   /* B signs (gy,gx) */
byte b_sig_second=0;
byte a_sig_first=0;   /* A signs (gx,gy) */
byte a_sig_second=0;

bool A_verified=false;
bool B_verified=false;
bool A_accept=false;
bool B_accept=false;
bool A_key_confirmed=false;
bool B_key_confirmed=false;
bool attacker_knows_key_a=false;
bool attacker_knows_key_b=false;
bool attack_sub_gx=false;
bool attack_sub_gy=false;
bool replay_attempted=false;
bool proof_rewrapped_b=false;
bool proof_rewrapped_a=false;

#define KDF(gx,gy) (((2*(gx)) + 3*(gy) + 11) % 251)

proctype Attacker() {
    byte v1,v2,v3,v4,v5; mtype t;
    byte rv1=0,rv2=0,rv3=0,rv4=0,rv5=0; mtype rt;
    bool have=false,replayed=false;
    bool sub_gx=false,sub_gy=false;
	bool send_by_initiator=false;

    do
	:: len(initiator_to_attacker) > 0 -> /* initiator send: M1, M3 */
		initiator_to_attacker ? t,v1,v2,v3,v4,v5;
        if
        :: t==M1 ->	/* v1-gx_b */
            if
            :: attacker_to_responder ! t,v1,v2,v3,v4,v5
            :: !sub_gx ->
                sub_gx=true; attack_sub_gx=true;
                attacker_to_responder ! t,GX_I,0,0,0,0
            :: skip
            fi
        :: t==M3 ->	/* v1:gx_a,v2:gy_a,v3:SIG_A,v4:key_a */
            if
            :: attacker_to_responder ! t,v1,v2,v3,v4,v5
            :: attacker_knows_key_a && attacker_knows_key_b ->
                proof_rewrapped_a=true;
                attacker_to_responder ! t,v1,v2,v3,key_b,v5
            :: skip
            :: !have ->
                have=true; send_by_initiator=true; rt=t; rv1=v1; rv2=v2; rv3=v3; rv4=v4; rv5=v5
            fi
        fi

	:: len(responder_to_attacker) > 0 -> /* responder send: M2 */
		responder_to_attacker ? t,v1,v2,v3,v4,v5;
        if
        :: t==M2 ->	/* v1:gy_b,v2:gy_b,v3:gx_b,v4:SIG_B,v5:key_b */
            if
            :: attacker_to_initiator ! t,v1,v2,v3,v4,v5
            :: !sub_gy ->
                sub_gy=true; attack_sub_gy=true;
                attacker_to_initiator ! t,GY_I,v2,v3,v4,v5
            /* If I knows both endpoint-side keys, it may decrypt and re-encrypt
               the same signed object under the other key.  The signed gx,gy
               values and signer token remain unchanged. */
            :: attacker_knows_key_a && attacker_knows_key_b ->
                proof_rewrapped_b=true;
                attacker_to_initiator ! t,v1,v2,v3,v4,key_a
            :: skip
            :: !have ->
                have=true; send_by_initiator=false; rt=t; rv1=v1; rv2=v2; rv3=v3; rv4=v4; rv5=v5
            fi
        fi

    :: have && !replayed ->
        replayed=true; replay_attempted=true;
		if
		::send_by_initiator
			attacker_to_responder ! rt,rv1,rv2,rv3,rv4,rv5
		else
			attacker_to_initiator ! rt,rv1,rv2,rv3,rv4,rv5
		fi
    od
}

proctype Responder() {
    byte v1,v2,v3,v4,v5; mtype t;

    do
    :: attacker_to_responder ? t,v1,v2,v3,v4,v5 ->
        if
        :: t==M1 ->	/* v1-gx_b */
            gx_b=v1;
            key_b=KDF(gx_b,gy_b);
            if :: gx_b==GX_I -> attacker_knows_key_b=true :: else -> skip fi;
            break
        :: else -> skip
        fi
    od;

    /* B's encrypted signature: E_K(Sig_B(gy,gx)).
       Payload = gy, signed_gy, signed_gx, signer, encryption-key label. */
    b_sig_first=gy_b; b_sig_second=gx_b;
    responder_to_attacker ! M2,gy_b,b_sig_first,b_sig_second,SIG_B,key_b;

    do
    :: attacker_to_responder ? t,v1,v2,v3,v4,v5 ->
        if
        :: t==M3 ->	/* v1:gx_a,v2:gy_a,v3:SIG_A,v4:key_a */
            if
            :: v3==SIG_A && v4==key_b &&
               v1==a_sig_first && v2==a_sig_second &&
               v1==gx_b && v2==gy_b ->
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
    byte v1,v2,v3,v4,v5; mtype t;

    initiator_to_attacker ! M1,gx_a,0,0,0,0;

    do
    :: attacker_to_initiator ? t,v1,v2,v3,v4,v5 ->
        if
        :: t==M2 ->	/* v1:gy_b,v2:gy_b,v3:gx_b,v4:SIG_B,v5:key_b */
            gy_a=v1;
            key_a=KDF(gx_a,gy_a);
            if :: gy_a==GY_I -> attacker_knows_key_a=true :: else -> skip fi;

            /* Decrypt with local K and verify B's authentic signed object. */
            if
            :: v4==SIG_B && v5==key_a &&
               v2==b_sig_first && v3==b_sig_second &&
               v2==gy_a && v3==gx_a ->
                A_verified=true;
                A_key_confirmed=true
            :: else ->
                A_verified=false;
                A_key_confirmed=false
            fi;

            if
            :: A_verified && A_key_confirmed ->
                a_sig_first=gx_a; a_sig_second=gy_a;
                initiator_to_attacker ! M3,a_sig_first,a_sig_second,SIG_A,key_a,0;
                A_accept=true
            :: else -> A_accept=false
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

ltl initiator_auth { [] (A_accept -> A_verified) }
ltl responder_auth { [] (B_accept -> B_verified) }
ltl key_agreement {
    [] ((A_accept && B_accept) -> (key_a==key_b))
}
ltl key_secrecy {
    [] ((A_accept || B_accept) -> (!attacker_knows_key_a && !attacker_knows_key_b))
}
ltl transcript_binding {
    [] ((A_accept -> (b_sig_first==gy_a && b_sig_second==gx_a)) &&
        (B_accept -> (a_sig_first==gx_b && a_sig_second==gy_b)))
}
ltl key_confirmation {
    [] ((A_accept -> A_key_confirmed) && (B_accept -> B_key_confirmed))
}
ltl no_dh_substitution_attempt { [] !(attack_sub_gx || attack_sub_gy) }
ltl no_replay_attempt { [] !replay_attempted }
ltl no_success_run {
    [] !(A_accept && B_accept && A_verified && B_verified &&
         A_key_confirmed && B_key_confirmed && key_a==key_b)
}
