// The functions of `src/internal/vg_p384_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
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
	lis %r11, -25279
	ori %r11, %r11, 11724
	stw %r11, 3312(%r3)
	lis %r11, 2065
	ori %r11, %r11, 34929
	stw %r11, 3316(%r3)
	lis %r11, 31308
	ori %r11, %r11, 13036
	stw %r11, 3320(%r3)
	lis %r11, -2263
	ori %r11, %r11, 44504
	stw %r11, 3324(%r3)
	lis %r11, 6432
	ori %r11, %r11, 558
	stw %r11, 3328(%r3)
	lis %r11, 30706
	ori %r11, %r11, 8347
	stw %r11, 3332(%r3)
	lis %r11, -27501
	ori %r11, %r11, 35554
	stw %r11, 3336(%r3)
	lis %r11, -7369
	ori %r11, %r11, 19438
	stw %r11, 3340(%r3)
	lis %r11, 7938
	ori %r11, %r11, 8340
	stw %r11, 3344(%r3)
	lis %r11, -18901
	ori %r11, %r11, 8692
	stw %r11, 3348(%r3)
	lis %r11, 24655
	ori %r11, %r11, 49145
	stw %r11, 3352(%r3)
	lis %r11, -13048
	ori %r11, %r11, 4427
	stw %r11, 3356(%r3)
	li %r31, 0
20:
	addi %r6, %r31, -13
	cmpldi %cr0, %r6, 0
	beq %cr0, 21f
	addi %r12, %r31, 0
	b 22f
21:
	li %r12, 16
22:
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 903(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 899(%r4)
	add %r9, %r9, %r5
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
	lbz %r10, 907(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P384_HCOMB}
	addi %r8, %r8, ({VG_P384_HCOMB}
	li %r4, 6144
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
	addi %r6, %r7, -65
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
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3216(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3220(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3224(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3228(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3232(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3236(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3240(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3244(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3248(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3252(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3256(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	bl {vg_p384_sub_mod_p}
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 907(%r4)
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
	addi %r6, %r31, -13
	cmpldi %cr0, %r6, 0
	beq %cr0, 24f
	cmpldi %cr0, %r31, 0
	beq %cr0, 26f
	bl {vg_p384_point_jmadd}
	b 27f
26:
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
27:
	b 25f
24:
	ld %r4, 3120(%r3)
	std %r4, 2832(%r3)
	ld %r4, 3128(%r3)
	std %r4, 2840(%r3)
	ld %r4, 3136(%r3)
	std %r4, 2848(%r3)
	ld %r4, 3144(%r3)
	std %r4, 2856(%r3)
	ld %r4, 3152(%r3)
	std %r4, 2864(%r3)
	ld %r4, 3160(%r3)
	std %r4, 2872(%r3)
	ld %r4, 3168(%r3)
	std %r4, 2880(%r3)
	ld %r4, 3176(%r3)
	std %r4, 2888(%r3)
	ld %r4, 3184(%r3)
	std %r4, 2896(%r3)
	ld %r4, 3192(%r3)
	std %r4, 2904(%r3)
	ld %r4, 3200(%r3)
	std %r4, 2912(%r3)
	ld %r4, 3208(%r3)
	std %r4, 2920(%r3)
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
	addi %r31, %r31, 1
	addi %r6, %r31, -14
	cmpldi %cr0, %r6, 0
	bne %cr0, 20b
	bl {vg_p384_point_jdbl}
	li %r31, 0
28:
	addi %r6, %r31, -13
	cmpldi %cr0, %r6, 0
	beq %cr0, 29f
	addi %r12, %r31, 0
	b 210f
29:
	li %r12, 15
210:
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 902(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 898(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 894(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 890(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 886(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 882(%r4)
	add %r9, %r9, %r5
	lbz %r10, 906(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P384_HCOMB}
	addi %r8, %r8, ({VG_P384_HCOMB}
	li %r4, 6144
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	li %r7, 1
211:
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
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 211b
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
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3216(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3220(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3224(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3228(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3232(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3236(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3240(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3244(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3248(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3252(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3256(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	bl {vg_p384_sub_mod_p}
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 906(%r4)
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
	addi %r6, %r31, -13
	cmpldi %cr0, %r6, 0
	beq %cr0, 212f
	bl {vg_p384_point_jmadd}
	b 213f
212:
	bl {vg_p384_point_jmadd_o}
213:
	addi %r31, %r31, 1
	addi %r6, %r31, -14
	cmpldi %cr0, %r6, 0
	bne %cr0, 28b
	bl {vg_p384_point_jdbl}
	li %r31, 0
214:
	addi %r6, %r31, -13
	cmpldi %cr0, %r6, 0
	beq %cr0, 215f
	addi %r12, %r31, 0
	b 216f
215:
	li %r12, 14
216:
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 901(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 897(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 893(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 889(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 885(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 881(%r4)
	add %r9, %r9, %r5
	lbz %r10, 905(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P384_HCOMB}
	addi %r8, %r8, ({VG_P384_HCOMB}
	li %r4, 6144
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	li %r7, 1
217:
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
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 217b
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
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3216(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3220(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3224(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3228(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3232(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3236(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3240(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3244(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3248(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3252(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3256(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	bl {vg_p384_sub_mod_p}
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 905(%r4)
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
	addi %r6, %r31, -13
	cmpldi %cr0, %r6, 0
	beq %cr0, 218f
	bl {vg_p384_point_jmadd}
	b 219f
218:
	bl {vg_p384_point_jmadd_o}
219:
	addi %r31, %r31, 1
	addi %r6, %r31, -14
	cmpldi %cr0, %r6, 0
	bne %cr0, 214b
	bl {vg_p384_point_jdbl}
	li %r31, 0
220:
	addi %r6, %r31, -13
	cmpldi %cr0, %r6, 0
	beq %cr0, 221f
	addi %r12, %r31, 0
	b 222f
221:
	li %r12, 13
222:
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 900(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 896(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 892(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 888(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 884(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 880(%r4)
	add %r9, %r9, %r5
	lbz %r10, 904(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P384_HCOMB}
	addi %r8, %r8, ({VG_P384_HCOMB}
	li %r4, 6144
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	li %r7, 1
223:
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
	addi %r6, %r7, -65
	cmpldi %cr0, %r6, 0
	bne %cr0, 223b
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
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3216(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3220(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3224(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3228(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3232(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3236(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3240(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3244(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3248(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3252(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3256(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	bl {vg_p384_sub_mod_p}
	li %r4, 28
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 904(%r4)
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
	addi %r6, %r31, -13
	cmpldi %cr0, %r6, 0
	beq %cr0, 224f
	bl {vg_p384_point_jmadd}
	b 225f
224:
	bl {vg_p384_point_jmadd_o}
225:
	addi %r31, %r31, 1
	addi %r6, %r31, -14
	cmpldi %cr0, %r6, 0
	bne %cr0, 220b
	bl {vg_p384_point_jtoh}
	bl {vg_p384_point_jtoh_o}
	ld %r4, 2832(%r3)
	std %r4, 3120(%r3)
	ld %r4, 2840(%r3)
	std %r4, 3128(%r3)
	ld %r4, 2848(%r3)
	std %r4, 3136(%r3)
	ld %r4, 2856(%r3)
	std %r4, 3144(%r3)
	ld %r4, 2864(%r3)
	std %r4, 3152(%r3)
	ld %r4, 2872(%r3)
	std %r4, 3160(%r3)
	ld %r4, 2880(%r3)
	std %r4, 3168(%r3)
	ld %r4, 2888(%r3)
	std %r4, 3176(%r3)
	ld %r4, 2896(%r3)
	std %r4, 3184(%r3)
	ld %r4, 2904(%r3)
	std %r4, 3192(%r3)
	ld %r4, 2912(%r3)
	std %r4, 3200(%r3)
	ld %r4, 2920(%r3)
	std %r4, 3208(%r3)
	ld %r4, 2928(%r3)
	std %r4, 3216(%r3)
	ld %r4, 2936(%r3)
	std %r4, 3224(%r3)
	ld %r4, 2944(%r3)
	std %r4, 3232(%r3)
	ld %r4, 2952(%r3)
	std %r4, 3240(%r3)
	ld %r4, 2960(%r3)
	std %r4, 3248(%r3)
	ld %r4, 2968(%r3)
	std %r4, 3256(%r3)
	bl {vg_p384_point_a3_add}
	ld %r4, 2832(%r3)
	std %r4, 736(%r3)
	ld %r4, 2840(%r3)
	std %r4, 744(%r3)
	ld %r4, 2848(%r3)
	std %r4, 752(%r3)
	ld %r4, 2856(%r3)
	std %r4, 760(%r3)
	ld %r4, 2864(%r3)
	std %r4, 768(%r3)
	ld %r4, 2872(%r3)
	std %r4, 776(%r3)
	ld %r4, 2880(%r3)
	std %r4, 784(%r3)
	ld %r4, 2888(%r3)
	std %r4, 792(%r3)
	ld %r4, 2896(%r3)
	std %r4, 800(%r3)
	ld %r4, 2904(%r3)
	std %r4, 808(%r3)
	ld %r4, 2912(%r3)
	std %r4, 816(%r3)
	ld %r4, 2920(%r3)
	std %r4, 824(%r3)
	ld %r4, 2928(%r3)
	std %r4, 832(%r3)
	ld %r4, 2936(%r3)
	std %r4, 840(%r3)
	ld %r4, 2944(%r3)
	std %r4, 848(%r3)
	ld %r4, 2952(%r3)
	std %r4, 856(%r3)
	ld %r4, 2960(%r3)
	std %r4, 864(%r3)
	ld %r4, 2968(%r3)
	std %r4, 872(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	blr
