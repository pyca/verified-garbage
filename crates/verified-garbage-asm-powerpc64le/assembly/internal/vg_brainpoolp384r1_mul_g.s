// The functions of `src/internal/vg_brainpoolp384r1_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
	std %r30, 4112(%r3)
	li %r11, 0
	std %r11, 928(%r3)
	addi %r4, %r3, 1504
	addi %r7, %r3, 112
	ld %r11, 880(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 160(%r3)
	ld %r11, 888(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 168(%r3)
	ld %r11, 896(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 176(%r3)
	ld %r11, 904(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 184(%r3)
	ld %r11, 912(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 192(%r3)
	ld %r11, 920(%r3)
	ld %r12, 40(%r7)
	subfe %r11, %r12, %r11
	std %r11, 200(%r3)
	ld %r11, 928(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 880(%r3)
	ld %r12, 160(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 888(%r3)
	ld %r12, 168(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 896(%r3)
	ld %r12, 176(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 904(%r3)
	ld %r12, 184(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 912(%r3)
	ld %r12, 192(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	ld %r11, 920(%r3)
	ld %r12, 200(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 40(%r4)
	lis %r11, -29827
	ori %r11, %r11, 52557
	stw %r11, 880(%r3)
	lis %r11, -7621
	ori %r11, %r11, 59134
	stw %r11, 884(%r3)
	lis %r11, 19008
	ori %r11, %r11, 7799
	stw %r11, 888(%r3)
	lis %r11, 6242
	ori %r11, %r11, 42152
	stw %r11, 892(%r3)
	lis %r11, -22019
	ori %r11, %r11, 60716
	stw %r11, 896(%r3)
	lis %r11, 28788
	ori %r11, %r11, 51401
	stw %r11, 900(%r3)
	lis %r11, 2389
	ori %r11, %r11, 54438
	stw %r11, 904(%r3)
	lis %r11, 30056
	ori %r11, %r11, 18299
	stw %r11, 908(%r3)
	lis %r11, -10356
	ori %r11, %r11, 57104
	stw %r11, 912(%r3)
	lis %r11, -1967
	ori %r11, %r11, 18496
	stw %r11, 916(%r3)
	lis %r11, -20893
	ori %r11, %r11, 51563
	stw %r11, 920(%r3)
	lis %r11, 14755
	ori %r11, %r11, 28862
	stw %r11, 924(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 928(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 932(%r3)
	ld %r11, 1504(%r3)
	ld %r12, 880(%r3)
	addc %r11, %r11, %r12
	std %r11, 1456(%r3)
	ld %r11, 1512(%r3)
	ld %r12, 888(%r3)
	adde %r11, %r11, %r12
	std %r11, 1464(%r3)
	ld %r11, 1520(%r3)
	ld %r12, 896(%r3)
	adde %r11, %r11, %r12
	std %r11, 1472(%r3)
	ld %r11, 1528(%r3)
	ld %r12, 904(%r3)
	adde %r11, %r11, %r12
	std %r11, 1480(%r3)
	ld %r11, 1536(%r3)
	ld %r12, 912(%r3)
	adde %r11, %r11, %r12
	std %r11, 1488(%r3)
	ld %r11, 1544(%r3)
	ld %r12, 920(%r3)
	adde %r11, %r11, %r12
	std %r11, 1496(%r3)
	ld %r11, 928(%r3)
	addze %r11, %r11
	std %r11, 1504(%r3)
	li %r31, 56
20:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1456(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 880(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 881(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 882(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 883(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 884(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 885(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 886(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 887(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 448(%r3)
	std %r4, 3120(%r3)
	ld %r4, 456(%r3)
	std %r4, 3128(%r3)
	ld %r4, 464(%r3)
	std %r4, 3136(%r3)
	ld %r4, 472(%r3)
	std %r4, 3144(%r3)
	ld %r4, 480(%r3)
	std %r4, 3152(%r3)
	ld %r4, 488(%r3)
	std %r4, 3160(%r3)
	ld %r4, 496(%r3)
	std %r4, 3168(%r3)
	ld %r4, 504(%r3)
	std %r4, 3176(%r3)
	ld %r4, 512(%r3)
	std %r4, 3184(%r3)
	ld %r4, 520(%r3)
	std %r4, 3192(%r3)
	ld %r4, 528(%r3)
	std %r4, 3200(%r3)
	ld %r4, 536(%r3)
	std %r4, 3208(%r3)
	ld %r4, 304(%r3)
	std %r4, 3216(%r3)
	ld %r4, 312(%r3)
	std %r4, 3224(%r3)
	ld %r4, 320(%r3)
	std %r4, 3232(%r3)
	ld %r4, 328(%r3)
	std %r4, 3240(%r3)
	ld %r4, 336(%r3)
	std %r4, 3248(%r3)
	ld %r4, 344(%r3)
	std %r4, 3256(%r3)
	ld %r4, 352(%r3)
	std %r4, 3264(%r3)
	ld %r4, 360(%r3)
	std %r4, 3272(%r3)
	ld %r4, 368(%r3)
	std %r4, 3280(%r3)
	ld %r4, 376(%r3)
	std %r4, 3288(%r3)
	ld %r4, 384(%r3)
	std %r4, 3296(%r3)
	ld %r4, 392(%r3)
	std %r4, 3304(%r3)
	ld %r4, 400(%r3)
	std %r4, 3312(%r3)
	ld %r4, 408(%r3)
	std %r4, 3320(%r3)
	ld %r4, 416(%r3)
	std %r4, 3328(%r3)
	ld %r4, 424(%r3)
	std %r4, 3336(%r3)
	ld %r4, 432(%r3)
	std %r4, 3344(%r3)
	ld %r4, 440(%r3)
	std %r4, 3352(%r3)
	li %r30, 4
21:
	addi %r6, %r30, -4
	cmpldi %cr0, %r6, 0
	beq %cr0, 22f
	bl {vg_brainpoolp384r1_point_zdbla}
22:
	li %r31, 0
	li %r12, 15
	li %r4, 24
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 1255(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1251(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1247(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1243(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1239(%r4)
	add %r9, %r9, %r5
	lbz %r10, 1259(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP384R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP384R1_HCOMB}
	li %r4, 3072
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	li %r7, 1
23:
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	mtvsrd 51, %r10
	vspltw %v19, %v19, 0
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v0, %v0, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v1, %v1, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v2, %v2, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v3, %v3, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v4, %v4, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v5, %v5, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 23b
	li %r4, 3120
	stxvd2x 32, %r3, %r4
	li %r4, 3136
	stxvd2x 33, %r3, %r4
	li %r4, 3152
	stxvd2x 34, %r3, %r4
	li %r4, 3168
	stxvd2x 35, %r3, %r4
	li %r4, 3184
	stxvd2x 36, %r3, %r4
	li %r4, 3200
	stxvd2x 37, %r3, %r4
	lis %r11, -12552
	ori %r11, %r11, 5037
	stw %r11, 3216(%r3)
	lis %r11, 30904
	ori %r11, %r11, 65516
	stw %r11, 3220(%r3)
	lis %r11, 28642
	ori %r11, %r11, 58766
	stw %r11, 3224(%r3)
	lis %r11, 21292
	ori %r11, %r11, 22742
	stw %r11, 3228(%r3)
	lis %r11, -32696
	ori %r11, %r11, 61148
	stw %r11, 3232(%r3)
	lis %r11, -4786
	ori %r11, %r11, 9702
	stw %r11, 3236(%r3)
	lis %r11, 4779
	ori %r11, %r11, 43339
	stw %r11, 3240(%r3)
	lis %r11, -5424
	ori %r11, %r11, 36598
	stw %r11, 3244(%r3)
	lis %r11, -20711
	ori %r11, %r11, 48672
	stw %r11, 3248(%r3)
	lis %r11, -3934
	ori %r11, %r11, 36993
	stw %r11, 3252(%r3)
	lis %r11, 23751
	ori %r11, %r11, 37591
	stw %r11, 3256(%r3)
	lis %r11, 29510
	ori %r11, %r11, 57725
	stw %r11, 3260(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 3168(%r3)
	ld %r5, 3216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3168(%r3)
	ld %r4, 3176(%r3)
	ld %r5, 3224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3176(%r3)
	ld %r4, 3184(%r3)
	ld %r5, 3232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3184(%r3)
	ld %r4, 3192(%r3)
	ld %r5, 3240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3192(%r3)
	ld %r4, 3200(%r3)
	ld %r5, 3248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3200(%r3)
	ld %r4, 3208(%r3)
	ld %r5, 3256(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3208(%r3)
	ld %r4, 3216(%r3)
	ld %r5, 208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3216(%r3)
	ld %r4, 3224(%r3)
	ld %r5, 216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3224(%r3)
	ld %r4, 3232(%r3)
	ld %r5, 224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3232(%r3)
	ld %r4, 3240(%r3)
	ld %r5, 232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3240(%r3)
	ld %r4, 3248(%r3)
	ld %r5, 240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3248(%r3)
	ld %r4, 3256(%r3)
	ld %r5, 248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3256(%r3)
	li %r4, 1456
	li %r5, 208
	li %r6, 3168
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 24
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	lbz %r4, 1259(%r4)
	addi %r10, %r4, -1
	ld %r4, 3168(%r3)
	ld %r5, 1456(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3168(%r3)
	ld %r4, 3176(%r3)
	ld %r5, 1464(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3176(%r3)
	ld %r4, 3184(%r3)
	ld %r5, 1472(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3184(%r3)
	ld %r4, 3192(%r3)
	ld %r5, 1480(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3192(%r3)
	ld %r4, 3200(%r3)
	ld %r5, 1488(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3200(%r3)
	ld %r4, 3208(%r3)
	ld %r5, 1496(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3208(%r3)
	addi %r6, %r30, -4
	cmpldi %cr0, %r6, 0
	beq %cr0, 24f
	bl {vg_brainpoolp384r1_point_zmadd}
	b 25f
24:
	ld %r4, 3120(%r3)
	std %r4, 2976(%r3)
	ld %r4, 3128(%r3)
	std %r4, 2984(%r3)
	ld %r4, 3136(%r3)
	std %r4, 2992(%r3)
	ld %r4, 3144(%r3)
	std %r4, 3000(%r3)
	ld %r4, 3152(%r3)
	std %r4, 3008(%r3)
	ld %r4, 3160(%r3)
	std %r4, 3016(%r3)
	ld %r4, 3168(%r3)
	std %r4, 3024(%r3)
	ld %r4, 3176(%r3)
	std %r4, 3032(%r3)
	ld %r4, 3184(%r3)
	std %r4, 3040(%r3)
	ld %r4, 3192(%r3)
	std %r4, 3048(%r3)
	ld %r4, 3200(%r3)
	std %r4, 3056(%r3)
	ld %r4, 3208(%r3)
	std %r4, 3064(%r3)
	ld %r4, 3216(%r3)
	std %r4, 3072(%r3)
	ld %r4, 3224(%r3)
	std %r4, 3080(%r3)
	ld %r4, 3232(%r3)
	std %r4, 3088(%r3)
	ld %r4, 3240(%r3)
	std %r4, 3096(%r3)
	ld %r4, 3248(%r3)
	std %r4, 3104(%r3)
	ld %r4, 3256(%r3)
	std %r4, 3112(%r3)
	ld %r4, 3216(%r3)
	std %r4, 2928(%r3)
	ld %r4, 3224(%r3)
	std %r4, 2936(%r3)
	ld %r4, 3232(%r3)
	std %r4, 2944(%r3)
	ld %r4, 3240(%r3)
	std %r4, 2952(%r3)
	ld %r4, 3248(%r3)
	std %r4, 2960(%r3)
	ld %r4, 3256(%r3)
	std %r4, 2968(%r3)
25:
	li %r31, 15
26:
	addi %r31, %r31, -1
	li %r4, 24
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 895(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 891(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 887(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 883(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 879(%r4)
	add %r9, %r9, %r5
	lbz %r10, 899(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP384R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP384R1_HCOMB}
	li %r4, 3072
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	li %r7, 1
27:
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	mtvsrd 51, %r10
	vspltw %v19, %v19, 0
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v0, %v0, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v1, %v1, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v2, %v2, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v3, %v3, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v4, %v4, %v18, %v19
	lxvd2x 50, %r8, %r5
	addi %r8, %r8, 16
	vsel %v5, %v5, %v18, %v19
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 27b
	li %r4, 3120
	stxvd2x 32, %r3, %r4
	li %r4, 3136
	stxvd2x 33, %r3, %r4
	li %r4, 3152
	stxvd2x 34, %r3, %r4
	li %r4, 3168
	stxvd2x 35, %r3, %r4
	li %r4, 3184
	stxvd2x 36, %r3, %r4
	li %r4, 3200
	stxvd2x 37, %r3, %r4
	lis %r11, -12552
	ori %r11, %r11, 5037
	stw %r11, 3216(%r3)
	lis %r11, 30904
	ori %r11, %r11, 65516
	stw %r11, 3220(%r3)
	lis %r11, 28642
	ori %r11, %r11, 58766
	stw %r11, 3224(%r3)
	lis %r11, 21292
	ori %r11, %r11, 22742
	stw %r11, 3228(%r3)
	lis %r11, -32696
	ori %r11, %r11, 61148
	stw %r11, 3232(%r3)
	lis %r11, -4786
	ori %r11, %r11, 9702
	stw %r11, 3236(%r3)
	lis %r11, 4779
	ori %r11, %r11, 43339
	stw %r11, 3240(%r3)
	lis %r11, -5424
	ori %r11, %r11, 36598
	stw %r11, 3244(%r3)
	lis %r11, -20711
	ori %r11, %r11, 48672
	stw %r11, 3248(%r3)
	lis %r11, -3934
	ori %r11, %r11, 36993
	stw %r11, 3252(%r3)
	lis %r11, 23751
	ori %r11, %r11, 37591
	stw %r11, 3256(%r3)
	lis %r11, 29510
	ori %r11, %r11, 57725
	stw %r11, 3260(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 3168(%r3)
	ld %r5, 3216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3168(%r3)
	ld %r4, 3176(%r3)
	ld %r5, 3224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3176(%r3)
	ld %r4, 3184(%r3)
	ld %r5, 3232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3184(%r3)
	ld %r4, 3192(%r3)
	ld %r5, 3240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3192(%r3)
	ld %r4, 3200(%r3)
	ld %r5, 3248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3200(%r3)
	ld %r4, 3208(%r3)
	ld %r5, 3256(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3208(%r3)
	ld %r4, 3216(%r3)
	ld %r5, 208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3216(%r3)
	ld %r4, 3224(%r3)
	ld %r5, 216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3224(%r3)
	ld %r4, 3232(%r3)
	ld %r5, 224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3232(%r3)
	ld %r4, 3240(%r3)
	ld %r5, 232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3240(%r3)
	ld %r4, 3248(%r3)
	ld %r5, 240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3248(%r3)
	ld %r4, 3256(%r3)
	ld %r5, 248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3256(%r3)
	li %r4, 1456
	li %r5, 208
	li %r6, 3168
	bl {vg_brainpoolp384r1_sub_mod_p}
	li %r4, 24
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	lbz %r4, 899(%r4)
	addi %r10, %r4, -1
	ld %r4, 3168(%r3)
	ld %r5, 1456(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3168(%r3)
	ld %r4, 3176(%r3)
	ld %r5, 1464(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3176(%r3)
	ld %r4, 3184(%r3)
	ld %r5, 1472(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3184(%r3)
	ld %r4, 3192(%r3)
	ld %r5, 1480(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3192(%r3)
	ld %r4, 3200(%r3)
	ld %r5, 1488(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3200(%r3)
	ld %r4, 3208(%r3)
	ld %r5, 1496(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3208(%r3)
	bl {vg_brainpoolp384r1_point_zmadd}
	cmpldi %cr0, %r31, 0
	bne %cr0, 26b
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
	bl {vg_brainpoolp384r1_point_ztoh}
	ld %r4, 2976(%r3)
	std %r4, 736(%r3)
	ld %r4, 2984(%r3)
	std %r4, 744(%r3)
	ld %r4, 2992(%r3)
	std %r4, 752(%r3)
	ld %r4, 3000(%r3)
	std %r4, 760(%r3)
	ld %r4, 3008(%r3)
	std %r4, 768(%r3)
	ld %r4, 3016(%r3)
	std %r4, 776(%r3)
	ld %r4, 3024(%r3)
	std %r4, 784(%r3)
	ld %r4, 3032(%r3)
	std %r4, 792(%r3)
	ld %r4, 3040(%r3)
	std %r4, 800(%r3)
	ld %r4, 3048(%r3)
	std %r4, 808(%r3)
	ld %r4, 3056(%r3)
	std %r4, 816(%r3)
	ld %r4, 3064(%r3)
	std %r4, 824(%r3)
	ld %r4, 3072(%r3)
	std %r4, 832(%r3)
	ld %r4, 3080(%r3)
	std %r4, 840(%r3)
	ld %r4, 3088(%r3)
	std %r4, 848(%r3)
	ld %r4, 3096(%r3)
	std %r4, 856(%r3)
	ld %r4, 3104(%r3)
	std %r4, 864(%r3)
	ld %r4, 3112(%r3)
	std %r4, 872(%r3)
	ld %r4, 832(%r3)
	ld %r5, 840(%r3)
	or %r4, %r4, %r5
	ld %r5, 848(%r3)
	or %r4, %r4, %r5
	ld %r5, 856(%r3)
	or %r4, %r4, %r5
	ld %r5, 864(%r3)
	or %r4, %r4, %r5
	ld %r5, 872(%r3)
	or %r4, %r4, %r5
	li %r5, 0
	subfc %r5, %r4, %r5
	subfe %r10, %r10, %r10
	ld %r4, 208(%r3)
	ld %r5, 736(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 736(%r3)
	ld %r4, 216(%r3)
	ld %r5, 744(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 744(%r3)
	ld %r4, 224(%r3)
	ld %r5, 752(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 752(%r3)
	ld %r4, 232(%r3)
	ld %r5, 760(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 760(%r3)
	ld %r4, 240(%r3)
	ld %r5, 768(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 768(%r3)
	ld %r4, 248(%r3)
	ld %r5, 776(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 776(%r3)
	ld %r4, 3216(%r3)
	ld %r5, 784(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 784(%r3)
	ld %r4, 3224(%r3)
	ld %r5, 792(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 792(%r3)
	ld %r4, 3232(%r3)
	ld %r5, 800(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 800(%r3)
	ld %r4, 3240(%r3)
	ld %r5, 808(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 808(%r3)
	ld %r4, 3248(%r3)
	ld %r5, 816(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 816(%r3)
	ld %r4, 3256(%r3)
	ld %r5, 824(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 824(%r3)
	ld %r4, 208(%r3)
	ld %r5, 832(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 832(%r3)
	ld %r4, 216(%r3)
	ld %r5, 840(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 840(%r3)
	ld %r4, 224(%r3)
	ld %r5, 848(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 848(%r3)
	ld %r4, 232(%r3)
	ld %r5, 856(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 856(%r3)
	ld %r4, 240(%r3)
	ld %r5, 864(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 864(%r3)
	ld %r4, 248(%r3)
	ld %r5, 872(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 872(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	ld %r30, 4112(%r3)
	blr
