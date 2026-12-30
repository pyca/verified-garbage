// The functions of `src/internal/vg_brainpoolp320r1_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
	std %r30, 4112(%r3)
	li %r11, 0
	std %r11, 784(%r3)
	addi %r4, %r3, 1264
	addi %r7, %r3, 104
	ld %r11, 744(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 144(%r3)
	ld %r11, 752(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 152(%r3)
	ld %r11, 760(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 160(%r3)
	ld %r11, 768(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 168(%r3)
	ld %r11, 776(%r3)
	ld %r12, 32(%r7)
	subfe %r11, %r12, %r11
	std %r11, 176(%r3)
	ld %r11, 784(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 744(%r3)
	ld %r12, 144(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 752(%r3)
	ld %r12, 152(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 760(%r3)
	ld %r12, 160(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 768(%r3)
	ld %r12, 168(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	ld %r11, 776(%r3)
	ld %r12, 176(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 32(%r4)
	lis %r11, 23965
	ori %r11, %r11, 13943
	stw %r11, 744(%r3)
	lis %r11, 15543
	ori %r11, %r11, 21842
	stw %r11, 748(%r3)
	lis %r11, 2236
	ori %r11, %r11, 54155
	stw %r11, 752(%r3)
	lis %r11, 26971
	ori %r11, %r11, 59548
	stw %r11, 756(%r3)
	lis %r11, 9400
	ori %r11, %r11, 30382
	stw %r11, 760(%r3)
	lis %r11, 824
	ori %r11, %r11, 6189
	stw %r11, 764(%r3)
	lis %r11, -26881
	ori %r11, %r11, 4045
	stw %r11, 768(%r3)
	lis %r11, 3937
	ori %r11, %r11, 50128
	stw %r11, 772(%r3)
	lis %r11, -7007
	ori %r11, %r11, 55332
	stw %r11, 776(%r3)
	lis %r11, 5712
	ori %r11, %r11, 56431
	stw %r11, 780(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 784(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 788(%r3)
	ld %r11, 1264(%r3)
	ld %r12, 744(%r3)
	addc %r11, %r11, %r12
	std %r11, 1224(%r3)
	ld %r11, 1272(%r3)
	ld %r12, 752(%r3)
	adde %r11, %r11, %r12
	std %r11, 1232(%r3)
	ld %r11, 1280(%r3)
	ld %r12, 760(%r3)
	adde %r11, %r11, %r12
	std %r11, 1240(%r3)
	ld %r11, 1288(%r3)
	ld %r12, 768(%r3)
	adde %r11, %r11, %r12
	std %r11, 1248(%r3)
	ld %r11, 1296(%r3)
	ld %r12, 776(%r3)
	adde %r11, %r11, %r12
	std %r11, 1256(%r3)
	ld %r11, 784(%r3)
	addze %r11, %r11
	std %r11, 1264(%r3)
	li %r31, 48
20:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 1224(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 744(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 745(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 746(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 747(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 748(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 749(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 750(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 751(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 384(%r3)
	std %r4, 3272(%r3)
	ld %r4, 392(%r3)
	std %r4, 3280(%r3)
	ld %r4, 400(%r3)
	std %r4, 3288(%r3)
	ld %r4, 408(%r3)
	std %r4, 3296(%r3)
	ld %r4, 416(%r3)
	std %r4, 3304(%r3)
	ld %r4, 424(%r3)
	std %r4, 3312(%r3)
	ld %r4, 432(%r3)
	std %r4, 3320(%r3)
	ld %r4, 440(%r3)
	std %r4, 3328(%r3)
	ld %r4, 448(%r3)
	std %r4, 3336(%r3)
	ld %r4, 456(%r3)
	std %r4, 3344(%r3)
	ld %r4, 264(%r3)
	std %r4, 3352(%r3)
	ld %r4, 272(%r3)
	std %r4, 3360(%r3)
	ld %r4, 280(%r3)
	std %r4, 3368(%r3)
	ld %r4, 288(%r3)
	std %r4, 3376(%r3)
	ld %r4, 296(%r3)
	std %r4, 3384(%r3)
	ld %r4, 304(%r3)
	std %r4, 3392(%r3)
	ld %r4, 312(%r3)
	std %r4, 3400(%r3)
	ld %r4, 320(%r3)
	std %r4, 3408(%r3)
	ld %r4, 328(%r3)
	std %r4, 3416(%r3)
	ld %r4, 336(%r3)
	std %r4, 3424(%r3)
	ld %r4, 344(%r3)
	std %r4, 3432(%r3)
	ld %r4, 352(%r3)
	std %r4, 3440(%r3)
	ld %r4, 360(%r3)
	std %r4, 3448(%r3)
	ld %r4, 368(%r3)
	std %r4, 3456(%r3)
	ld %r4, 376(%r3)
	std %r4, 3464(%r3)
	li %r30, 4
21:
	addi %r6, %r30, -4
	cmpldi %cr0, %r6, 0
	beq %cr0, 22f
	bl {vg_brainpoolp320r1_point_zdbla}
22:
	li %r31, 0
	li %r12, 3
	li %r4, 32
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 1055(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1051(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1047(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1043(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1039(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1035(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 1031(%r4)
	add %r9, %r9, %r5
	lbz %r10, 1059(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 7, 57
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP320R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP320R1_HCOMB}
	li %r4, 10240
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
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
	addi %r7, %r7, 1
	addi %r6, %r7, -129
	cmpldi %cr0, %r6, 0
	bne %cr0, 23b
	li %r4, 3272
	stxvd2x 32, %r3, %r4
	li %r4, 3288
	stxvd2x 33, %r3, %r4
	li %r4, 3304
	stxvd2x 34, %r3, %r4
	li %r4, 3320
	stxvd2x 35, %r3, %r4
	li %r4, 3336
	stxvd2x 36, %r3, %r4
	lis %r11, 3660
	ori %r11, %r11, 53721
	stw %r11, 3352(%r3)
	lis %r11, 811
	ori %r11, %r11, 60750
	stw %r11, 3356(%r3)
	lis %r11, -30868
	ori %r11, %r11, 5079
	stw %r11, 3360(%r3)
	lis %r11, -20371
	ori %r11, %r11, 17939
	stw %r11, 3364(%r3)
	lis %r11, 2315
	ori %r11, %r11, 61968
	stw %r11, 3368(%r3)
	lis %r11, 1648
	ori %r11, %r11, 12377
	stw %r11, 3372(%r3)
	lis %r11, 11774
	ori %r11, %r11, 8090
	stw %r11, 3376(%r3)
	lis %r11, 7875
	ori %r11, %r11, 34721
	stw %r11, 3380(%r3)
	lis %r11, -14013
	ori %r11, %r11, 45128
	stw %r11, 3384(%r3)
	lis %r11, 11425
	ori %r11, %r11, 47327
	stw %r11, 3388(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 3312(%r3)
	ld %r5, 3352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3312(%r3)
	ld %r4, 3320(%r3)
	ld %r5, 3360(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3320(%r3)
	ld %r4, 3328(%r3)
	ld %r5, 3368(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3328(%r3)
	ld %r4, 3336(%r3)
	ld %r5, 3376(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3336(%r3)
	ld %r4, 3344(%r3)
	ld %r5, 3384(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3344(%r3)
	ld %r4, 3352(%r3)
	ld %r5, 184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3352(%r3)
	ld %r4, 3360(%r3)
	ld %r5, 192(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3360(%r3)
	ld %r4, 3368(%r3)
	ld %r5, 200(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3368(%r3)
	ld %r4, 3376(%r3)
	ld %r5, 208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3376(%r3)
	ld %r4, 3384(%r3)
	ld %r5, 216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3384(%r3)
	li %r4, 1224
	li %r5, 184
	li %r6, 3312
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 32
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	lbz %r4, 1059(%r4)
	addi %r10, %r4, -1
	ld %r4, 3312(%r3)
	ld %r5, 1224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3312(%r3)
	ld %r4, 3320(%r3)
	ld %r5, 1232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3320(%r3)
	ld %r4, 3328(%r3)
	ld %r5, 1240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3328(%r3)
	ld %r4, 3336(%r3)
	ld %r5, 1248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3336(%r3)
	ld %r4, 3344(%r3)
	ld %r5, 1256(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3344(%r3)
	addi %r6, %r30, -4
	cmpldi %cr0, %r6, 0
	beq %cr0, 24f
	bl {vg_brainpoolp320r1_point_zmadd}
	b 25f
24:
	ld %r4, 3272(%r3)
	std %r4, 3152(%r3)
	ld %r4, 3280(%r3)
	std %r4, 3160(%r3)
	ld %r4, 3288(%r3)
	std %r4, 3168(%r3)
	ld %r4, 3296(%r3)
	std %r4, 3176(%r3)
	ld %r4, 3304(%r3)
	std %r4, 3184(%r3)
	ld %r4, 3312(%r3)
	std %r4, 3192(%r3)
	ld %r4, 3320(%r3)
	std %r4, 3200(%r3)
	ld %r4, 3328(%r3)
	std %r4, 3208(%r3)
	ld %r4, 3336(%r3)
	std %r4, 3216(%r3)
	ld %r4, 3344(%r3)
	std %r4, 3224(%r3)
	ld %r4, 3352(%r3)
	std %r4, 3232(%r3)
	ld %r4, 3360(%r3)
	std %r4, 3240(%r3)
	ld %r4, 3368(%r3)
	std %r4, 3248(%r3)
	ld %r4, 3376(%r3)
	std %r4, 3256(%r3)
	ld %r4, 3384(%r3)
	std %r4, 3264(%r3)
	ld %r4, 3352(%r3)
	std %r4, 3112(%r3)
	ld %r4, 3360(%r3)
	std %r4, 3120(%r3)
	ld %r4, 3368(%r3)
	std %r4, 3128(%r3)
	ld %r4, 3376(%r3)
	std %r4, 3136(%r3)
	ld %r4, 3384(%r3)
	std %r4, 3144(%r3)
25:
	li %r31, 12
26:
	addi %r31, %r31, -1
	li %r4, 24
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 759(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 755(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 751(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 747(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 743(%r4)
	add %r9, %r9, %r5
	lbz %r10, 763(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_BRAINPOOLP320R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP320R1_HCOMB}
	li %r4, 2560
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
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
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 27b
	li %r4, 3272
	stxvd2x 32, %r3, %r4
	li %r4, 3288
	stxvd2x 33, %r3, %r4
	li %r4, 3304
	stxvd2x 34, %r3, %r4
	li %r4, 3320
	stxvd2x 35, %r3, %r4
	li %r4, 3336
	stxvd2x 36, %r3, %r4
	lis %r11, 3660
	ori %r11, %r11, 53721
	stw %r11, 3352(%r3)
	lis %r11, 811
	ori %r11, %r11, 60750
	stw %r11, 3356(%r3)
	lis %r11, -30868
	ori %r11, %r11, 5079
	stw %r11, 3360(%r3)
	lis %r11, -20371
	ori %r11, %r11, 17939
	stw %r11, 3364(%r3)
	lis %r11, 2315
	ori %r11, %r11, 61968
	stw %r11, 3368(%r3)
	lis %r11, 1648
	ori %r11, %r11, 12377
	stw %r11, 3372(%r3)
	lis %r11, 11774
	ori %r11, %r11, 8090
	stw %r11, 3376(%r3)
	lis %r11, 7875
	ori %r11, %r11, 34721
	stw %r11, 3380(%r3)
	lis %r11, -14013
	ori %r11, %r11, 45128
	stw %r11, 3384(%r3)
	lis %r11, 11425
	ori %r11, %r11, 47327
	stw %r11, 3388(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 3312(%r3)
	ld %r5, 3352(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3312(%r3)
	ld %r4, 3320(%r3)
	ld %r5, 3360(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3320(%r3)
	ld %r4, 3328(%r3)
	ld %r5, 3368(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3328(%r3)
	ld %r4, 3336(%r3)
	ld %r5, 3376(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3336(%r3)
	ld %r4, 3344(%r3)
	ld %r5, 3384(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3344(%r3)
	ld %r4, 3352(%r3)
	ld %r5, 184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3352(%r3)
	ld %r4, 3360(%r3)
	ld %r5, 192(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3360(%r3)
	ld %r4, 3368(%r3)
	ld %r5, 200(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3368(%r3)
	ld %r4, 3376(%r3)
	ld %r5, 208(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3376(%r3)
	ld %r4, 3384(%r3)
	ld %r5, 216(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3384(%r3)
	li %r4, 1224
	li %r5, 184
	li %r6, 3312
	bl {vg_brainpoolp320r1_sub_mod_p}
	li %r4, 24
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	lbz %r4, 763(%r4)
	addi %r10, %r4, -1
	ld %r4, 3312(%r3)
	ld %r5, 1224(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3312(%r3)
	ld %r4, 3320(%r3)
	ld %r5, 1232(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3320(%r3)
	ld %r4, 3328(%r3)
	ld %r5, 1240(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3328(%r3)
	ld %r4, 3336(%r3)
	ld %r5, 1248(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3336(%r3)
	ld %r4, 3344(%r3)
	ld %r5, 1256(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3344(%r3)
	bl {vg_brainpoolp320r1_point_zmadd}
	cmpldi %cr0, %r31, 0
	bne %cr0, 26b
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
	bl {vg_brainpoolp320r1_point_ztoh}
	ld %r4, 3152(%r3)
	std %r4, 624(%r3)
	ld %r4, 3160(%r3)
	std %r4, 632(%r3)
	ld %r4, 3168(%r3)
	std %r4, 640(%r3)
	ld %r4, 3176(%r3)
	std %r4, 648(%r3)
	ld %r4, 3184(%r3)
	std %r4, 656(%r3)
	ld %r4, 3192(%r3)
	std %r4, 664(%r3)
	ld %r4, 3200(%r3)
	std %r4, 672(%r3)
	ld %r4, 3208(%r3)
	std %r4, 680(%r3)
	ld %r4, 3216(%r3)
	std %r4, 688(%r3)
	ld %r4, 3224(%r3)
	std %r4, 696(%r3)
	ld %r4, 3232(%r3)
	std %r4, 704(%r3)
	ld %r4, 3240(%r3)
	std %r4, 712(%r3)
	ld %r4, 3248(%r3)
	std %r4, 720(%r3)
	ld %r4, 3256(%r3)
	std %r4, 728(%r3)
	ld %r4, 3264(%r3)
	std %r4, 736(%r3)
	ld %r4, 704(%r3)
	ld %r5, 712(%r3)
	or %r4, %r4, %r5
	ld %r5, 720(%r3)
	or %r4, %r4, %r5
	ld %r5, 728(%r3)
	or %r4, %r4, %r5
	ld %r5, 736(%r3)
	or %r4, %r4, %r5
	li %r5, 0
	subfc %r5, %r4, %r5
	subfe %r10, %r10, %r10
	ld %r4, 184(%r3)
	ld %r5, 624(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 624(%r3)
	ld %r4, 192(%r3)
	ld %r5, 632(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 632(%r3)
	ld %r4, 200(%r3)
	ld %r5, 640(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 640(%r3)
	ld %r4, 208(%r3)
	ld %r5, 648(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 648(%r3)
	ld %r4, 216(%r3)
	ld %r5, 656(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 656(%r3)
	ld %r4, 3352(%r3)
	ld %r5, 664(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 664(%r3)
	ld %r4, 3360(%r3)
	ld %r5, 672(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 672(%r3)
	ld %r4, 3368(%r3)
	ld %r5, 680(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 680(%r3)
	ld %r4, 3376(%r3)
	ld %r5, 688(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 688(%r3)
	ld %r4, 3384(%r3)
	ld %r5, 696(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 696(%r3)
	ld %r4, 184(%r3)
	ld %r5, 704(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 704(%r3)
	ld %r4, 192(%r3)
	ld %r5, 712(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 712(%r3)
	ld %r4, 200(%r3)
	ld %r5, 720(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 720(%r3)
	ld %r4, 208(%r3)
	ld %r5, 728(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 728(%r3)
	ld %r4, 216(%r3)
	ld %r5, 736(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 736(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	ld %r30, 4112(%r3)
	blr
