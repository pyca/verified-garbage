// The functions of `src/ec_brainpoolp512r1.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp512r1_public_key:
	std %r14, 0(%r5)
	std %r31, 8(%r5)
	mflr %r0
	std %r0, 16(%r5)
	or %r14, %r3, %r3
	or %r3, %r5, %r5
	li %r9, 56
	ldbrx %r8, %r4, %r9
	std %r8, 2048(%r3)
	li %r9, 48
	ldbrx %r8, %r4, %r9
	std %r8, 2056(%r3)
	li %r9, 40
	ldbrx %r8, %r4, %r9
	std %r8, 2064(%r3)
	li %r9, 32
	ldbrx %r8, %r4, %r9
	std %r8, 2072(%r3)
	li %r9, 24
	ldbrx %r8, %r4, %r9
	std %r8, 2080(%r3)
	li %r9, 16
	ldbrx %r8, %r4, %r9
	std %r8, 2088(%r3)
	li %r9, 8
	ldbrx %r8, %r4, %r9
	std %r8, 2096(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	std %r8, 2104(%r3)
	li %r9, 56
	ldbrx %r8, %r4, %r9
	std %r8, 2112(%r3)
	li %r9, 48
	ldbrx %r8, %r4, %r9
	std %r8, 2120(%r3)
	li %r9, 40
	ldbrx %r8, %r4, %r9
	std %r8, 2128(%r3)
	li %r9, 32
	ldbrx %r8, %r4, %r9
	std %r8, 2136(%r3)
	li %r9, 24
	ldbrx %r8, %r4, %r9
	std %r8, 2144(%r3)
	li %r9, 16
	ldbrx %r8, %r4, %r9
	std %r8, 2152(%r3)
	li %r9, 8
	ldbrx %r8, %r4, %r9
	std %r8, 2160(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	std %r8, 2168(%r3)
	li %r9, 56
	ldbrx %r8, %r4, %r9
	std %r8, 2176(%r3)
	li %r9, 48
	ldbrx %r8, %r4, %r9
	std %r8, 2184(%r3)
	li %r9, 40
	ldbrx %r8, %r4, %r9
	std %r8, 2192(%r3)
	li %r9, 32
	ldbrx %r8, %r4, %r9
	std %r8, 2200(%r3)
	li %r9, 24
	ldbrx %r8, %r4, %r9
	std %r8, 2208(%r3)
	li %r9, 16
	ldbrx %r8, %r4, %r9
	std %r8, 2216(%r3)
	li %r9, 8
	ldbrx %r8, %r4, %r9
	std %r8, 2224(%r3)
	li %r9, 0
	ldbrx %r8, %r4, %r9
	std %r8, 2232(%r3)
	mflr %r11
	bcl 20, 31, 2f
2:
	mflr %r4
	addis %r4, %r4, ({VG_BRAINPOOLP512R1_FRAME_CONSTS}
	addi %r4, %r4, ({VG_BRAINPOOLP512R1_FRAME_CONSTS}
	mtlr %r11
	li %r31, 17
	addi %r9, %r3, 0
20:
	addi %r31, %r31, -1
	ld %r11, 0(%r4)
	std %r11, 64(%r9)
	ld %r11, 8(%r4)
	std %r11, 72(%r9)
	ld %r11, 16(%r4)
	std %r11, 80(%r9)
	ld %r11, 24(%r4)
	std %r11, 88(%r9)
	ld %r11, 32(%r4)
	std %r11, 96(%r9)
	ld %r11, 40(%r4)
	std %r11, 104(%r9)
	ld %r11, 48(%r4)
	std %r11, 112(%r9)
	ld %r11, 56(%r4)
	std %r11, 120(%r9)
	addi %r4, %r4, 64
	addi %r9, %r9, 64
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	li %r4, 0
	addi %r4, %r4, -1
	std %r4, 2880(%r3)
	li %r31, 64
21:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 2048(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4096(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4097(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4098(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4099(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4100(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4101(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4102(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4103(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	li %r31, 64
22:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 832(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 4608(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 4609(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 4610(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 4611(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 4612(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 4613(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 4614(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 4615(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	li %r31, 64
23:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 896(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 5120(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 5121(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 5122(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 5123(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 5124(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 5125(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 5126(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 5127(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 23b
	lis %r11, -20053
	ori %r11, %r11, 32715
	stw %r11, 1152(%r3)
	lis %r11, 9532
	ori %r11, %r11, 13502
	stw %r11, 1156(%r3)
	lis %r11, 31697
	ori %r11, %r11, 4753
	stw %r11, 1160(%r3)
	lis %r11, 28967
	ori %r11, %r11, 5695
	stw %r11, 1164(%r3)
	lis %r11, 16425
	ori %r11, %r11, 63452
	stw %r11, 1168(%r3)
	lis %r11, 24380
	ori %r11, %r11, 53107
	stw %r11, 1172(%r3)
	lis %r11, 22955
	ori %r11, %r11, 27891
	stw %r11, 1176(%r3)
	lis %r11, -10912
	ori %r11, %r11, 53727
	stw %r11, 1180(%r3)
	lis %r11, -14362
	ori %r11, %r11, 31687
	stw %r11, 1184(%r3)
	lis %r11, -27442
	ori %r11, %r11, 12698
	stw %r11, 1188(%r3)
	lis %r11, 9755
	ori %r11, %r11, 5880
	stw %r11, 1192(%r3)
	lis %r11, 6759
	ori %r11, %r11, 47398
	stw %r11, 1196(%r3)
	lis %r11, -6629
	ori %r11, %r11, 508
	stw %r11, 1200(%r3)
	lis %r11, 24597
	ori %r11, %r11, 36008
	stw %r11, 1204(%r3)
	lis %r11, -28149
	ori %r11, %r11, 7610
	stw %r11, 1208(%r3)
	lis %r11, -21871
	ori %r11, %r11, 12579
	stw %r11, 1212(%r3)
	lis %r11, 0
	ori %r11, %r11, 31
	stw %r11, 1216(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1220(%r3)
	ld %r11, 2048(%r3)
	ld %r12, 1152(%r3)
	addc %r11, %r11, %r12
	std %r11, 1920(%r3)
	ld %r11, 2056(%r3)
	ld %r12, 1160(%r3)
	adde %r11, %r11, %r12
	std %r11, 1928(%r3)
	ld %r11, 2064(%r3)
	ld %r12, 1168(%r3)
	adde %r11, %r11, %r12
	std %r11, 1936(%r3)
	ld %r11, 2072(%r3)
	ld %r12, 1176(%r3)
	adde %r11, %r11, %r12
	std %r11, 1944(%r3)
	ld %r11, 2080(%r3)
	ld %r12, 1184(%r3)
	adde %r11, %r11, %r12
	std %r11, 1952(%r3)
	ld %r11, 2088(%r3)
	ld %r12, 1192(%r3)
	adde %r11, %r11, %r12
	std %r11, 1960(%r3)
	ld %r11, 2096(%r3)
	ld %r12, 1200(%r3)
	adde %r11, %r11, %r12
	std %r11, 1968(%r3)
	ld %r11, 2104(%r3)
	ld %r12, 1208(%r3)
	adde %r11, %r11, %r12
	std %r11, 1976(%r3)
	ld %r11, 1216(%r3)
	addze %r11, %r11
	std %r11, 1984(%r3)
	li %r31, 72
24:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1920(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 6144(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 6145(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 6146(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 6147(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 6148(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 6149(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 6150(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 6151(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 24b
	bl {vg_brainpoolp512r1_mul_g}
	bl {vg_brainpoolp512r1_inv_mod_p}
	li %r4, 2240
	li %r5, 960
	li %r6, 1920
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2304
	li %r5, 2240
	li %r6, 320
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2496
	li %r5, 1024
	li %r6, 1920
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r4, 2816
	li %r5, 2496
	li %r6, 320
	bl {vg_brainpoolp512r1_mul_mod_p}
	li %r0, 0
	ori %r0, %r0, 65535
	oris %r0, %r0, 65535
	li %r6, 1
	lwz %r7, 2112(%r3)
	lwz %r8, 128(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2116(%r3)
	lwz %r8, 132(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2120(%r3)
	lwz %r8, 136(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2124(%r3)
	lwz %r8, 140(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2128(%r3)
	lwz %r8, 144(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2132(%r3)
	lwz %r8, 148(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2136(%r3)
	lwz %r8, 152(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2140(%r3)
	lwz %r8, 156(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2144(%r3)
	lwz %r8, 160(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2148(%r3)
	lwz %r8, 164(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2152(%r3)
	lwz %r8, 168(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2156(%r3)
	lwz %r8, 172(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2160(%r3)
	lwz %r8, 176(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2164(%r3)
	lwz %r8, 180(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2168(%r3)
	lwz %r8, 184(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	lwz %r7, 2172(%r3)
	lwz %r8, 188(%r3)
	add %r7, %r7, %r0
	subf %r7, %r8, %r7
	add %r7, %r7, %r6
	rldicl %r6, %r7, 32, 32
	addi %r5, %r6, -1
	or %r9, %r5, %r5
	ld %r5, 2112(%r3)
	ld %r4, 2120(%r3)
	or %r5, %r5, %r4
	ld %r4, 2128(%r3)
	or %r5, %r5, %r4
	ld %r4, 2136(%r3)
	or %r5, %r5, %r4
	ld %r4, 2144(%r3)
	or %r5, %r5, %r4
	ld %r4, 2152(%r3)
	or %r5, %r5, %r4
	ld %r4, 2160(%r3)
	or %r5, %r5, %r4
	ld %r4, 2168(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	and %r5, %r5, %r9
	ld %r4, 2880(%r3)
	and %r4, %r4, %r5
	std %r4, 2880(%r3)
	ld %r5, 1088(%r3)
	ld %r4, 1096(%r3)
	or %r5, %r5, %r4
	ld %r4, 1104(%r3)
	or %r5, %r5, %r4
	ld %r4, 1112(%r3)
	or %r5, %r5, %r4
	ld %r4, 1120(%r3)
	or %r5, %r5, %r4
	ld %r4, 1128(%r3)
	or %r5, %r5, %r4
	ld %r4, 1136(%r3)
	or %r5, %r5, %r4
	ld %r4, 1144(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	ld %r4, 2880(%r3)
	and %r4, %r4, %r5
	std %r4, 2880(%r3)
	ld %r10, 2880(%r3)
	li %r4, 4
	and %r4, %r4, %r10
	stb %r4, 0(%r14)
	ld %r4, 2304(%r3)
	and %r4, %r4, %r10
	li %r6, 57
	stdbrx %r4, %r14, %r6
	ld %r4, 2312(%r3)
	and %r4, %r4, %r10
	li %r6, 49
	stdbrx %r4, %r14, %r6
	ld %r4, 2320(%r3)
	and %r4, %r4, %r10
	li %r6, 41
	stdbrx %r4, %r14, %r6
	ld %r4, 2328(%r3)
	and %r4, %r4, %r10
	li %r6, 33
	stdbrx %r4, %r14, %r6
	ld %r4, 2336(%r3)
	and %r4, %r4, %r10
	li %r6, 25
	stdbrx %r4, %r14, %r6
	ld %r4, 2344(%r3)
	and %r4, %r4, %r10
	li %r6, 17
	stdbrx %r4, %r14, %r6
	ld %r4, 2352(%r3)
	and %r4, %r4, %r10
	li %r6, 9
	stdbrx %r4, %r14, %r6
	ld %r4, 2360(%r3)
	and %r4, %r4, %r10
	li %r6, 1
	stdbrx %r4, %r14, %r6
	ld %r4, 2816(%r3)
	and %r4, %r4, %r10
	li %r6, 121
	stdbrx %r4, %r14, %r6
	ld %r4, 2824(%r3)
	and %r4, %r4, %r10
	li %r6, 113
	stdbrx %r4, %r14, %r6
	ld %r4, 2832(%r3)
	and %r4, %r4, %r10
	li %r6, 105
	stdbrx %r4, %r14, %r6
	ld %r4, 2840(%r3)
	and %r4, %r4, %r10
	li %r6, 97
	stdbrx %r4, %r14, %r6
	ld %r4, 2848(%r3)
	and %r4, %r4, %r10
	li %r6, 89
	stdbrx %r4, %r14, %r6
	ld %r4, 2856(%r3)
	and %r4, %r4, %r10
	li %r6, 81
	stdbrx %r4, %r14, %r6
	ld %r4, 2864(%r3)
	and %r4, %r4, %r10
	li %r6, 73
	stdbrx %r4, %r14, %r6
	ld %r4, 2872(%r3)
	and %r4, %r4, %r10
	li %r6, 65
	stdbrx %r4, %r14, %r6
	li %r4, 1
	and %r4, %r10, %r4
	ld %r0, 16(%r3)
	mtlr %r0
	ld %r14, 0(%r3)
	ld %r31, 8(%r3)
	or %r3, %r4, %r4
	li %r0, 0
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	blr
