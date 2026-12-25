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

byte key_a_i = 0;
byte key_b_i = 0;

/* exact signed transcript of each honest proof */
byte b_sig_first=0;   /* B signs (gy,gx) */
byte b_sig_second=0;
byte a_sig_first=0;   /* A signs (gx,gy) */
byte a_sig_second=0;

bool A_accept=false;
bool B_accept=false;
bool attack_sub_gx=false;
bool attack_sub_gy=false;

#define KDF(gx,gy) (((2*(gx)) + 3*(gy) + 11) % 251)

proctype Attacker() {
    byte v1,v2,v3,v4,v5; mtype t;
    bool sub_gx=false,sub_gy=false;
	bool send_by_initiator=false;
	byte gx_received = 0, gy_received = 0;
	
    do
	:: len(initiator_to_attacker) > 0 -> /* initiator send: M1, M3 */
		initiator_to_attacker ? t,v1,v2,v3,v4,v5;
        if
        :: t==M1 ->	/* v1-gx_b */
			gx_received = v1;
			if
			:: /* Forward M1 unchanged */
				attacker_to_responder ! t,v1,0,0,0,0
			:: /* Substitute gx */
				sub_gx=true; attack_sub_gx=true;
				attacker_to_responder ! t,GX_I,0,0,0,0
			fi
        :: t==M3 ->	/* v1:gx_a,v2:gy_a,v3:SIG_A,v4:key_a */
			attacker_to_responder ! t,v1,v2,v3,KDF((sub_gx -> GX_I: gx_received),gy_received),v5
        fi

	:: len(responder_to_attacker) > 0 -> /* responder send: M2 */
		responder_to_attacker ? t,v1,v2,v3,v4,v5;
        if
        :: t==M2 ->	/* v1:gy_b,v2:gy_b,v3:gx_b,v4:SIG_B,v5:key_b */
			gy_received = v1;
			if
			::sub_gx
				key_b_i = KDF( GX_I, gy_received);
			:: skip
			fi
			if
			:: /* Forward M2 unchanged */
				attacker_to_initiator ! t,v1,v2,v3,v4,KDF(gx_received,gy_received)
			:: /* Substitute gy */
                sub_gy=true; attack_sub_gy=true;
				key_a_i = KDF( gx_received, GY_I);
				attacker_to_initiator ! t,GY_I,v2,v3,v4,KDF(gx_received,GY_I)
			fi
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
            break
        :: else ->
			skip
        fi
    od;
    b_sig_first=gy_b; b_sig_second=gx_b;
    responder_to_attacker ! M2,gy_b,gy_b,gx_b,SIG_B,key_b;

    do
    :: attacker_to_responder ? t,v1,v2,v3,v4,v5 ->
        if
        :: t==M3 ->	/* v1:gx_a,v2:gy_a,v3:SIG_A,v4:key_a */
            if
            :: v3==SIG_A && v4==key_b && v1==gx_b && v2==gy_b ->
				B_accept=true
            :: else ->
                B_accept=false
            fi;
            break
        :: else ->
			skip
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

            if
            :: v4==SIG_B && v5==key_a &&
               v2==gy_a && v3==gx_a ->
				a_sig_first=gx_a; a_sig_second=gy_a;
                initiator_to_attacker ! M3,gx_a,gy_a,SIG_A,key_a,0;
                A_accept=true
            :: else ->
				A_accept=false
            fi;
            break
        :: else ->
			skip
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

ltl no_auth_possible { [] (!(A_accept && B_accept)) }
ltl key_agreement { [] ((A_accept && B_accept) -> (key_a==key_b)) }
ltl key_secrecy { [] ((A_accept -> key_a!=key_a_i) && (B_accept -> key_b!=key_b_i)) }
ltl transcript_binding {
    [] ((A_accept -> (b_sig_first==gy_a && b_sig_second==gx_a)) &&
        (B_accept -> (a_sig_first==gx_b && a_sig_second==gy_b)))
}
ltl no_dh_substitution_attempt { [] !(attack_sub_gx || attack_sub_gy) }
ltl no_both_dh_substitution { [] !(attack_sub_gx && attack_sub_gy) }