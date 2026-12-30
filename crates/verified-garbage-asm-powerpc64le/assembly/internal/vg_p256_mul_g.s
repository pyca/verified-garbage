// The functions of `src/internal/vg_p256_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p256_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
	std %r30, 4112(%r3)
	li %r11, 0
	std %r11, 640(%r3)
	addi %r4, %r3, 1024
	addi %r7, %r3, 96
	ld %r11, 608(%r3)
	ld %r12, 0(%r7)
	subfc %r11, %r12, %r11
	std %r11, 128(%r3)
	ld %r11, 616(%r3)
	ld %r12, 8(%r7)
	subfe %r11, %r12, %r11
	std %r11, 136(%r3)
	ld %r11, 624(%r3)
	ld %r12, 16(%r7)
	subfe %r11, %r12, %r11
	std %r11, 144(%r3)
	ld %r11, 632(%r3)
	ld %r12, 24(%r7)
	subfe %r11, %r12, %r11
	std %r11, 152(%r3)
	ld %r11, 640(%r3)
	addze %r10, %r11
	li %r11, 0
	subf %r10, %r10, %r11
	ld %r11, 608(%r3)
	ld %r12, 128(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 0(%r4)
	ld %r11, 616(%r3)
	ld %r12, 136(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 8(%r4)
	ld %r11, 624(%r3)
	ld %r12, 144(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 16(%r4)
	ld %r11, 632(%r3)
	ld %r12, 152(%r3)
	xor %r12, %r12, %r11
	and %r12, %r12, %r10
	xor %r11, %r11, %r12
	std %r11, 24(%r4)
	lis %r11, 28606
	ori %r11, %r11, 10220
	stw %r11, 608(%r3)
	lis %r11, 18628
	ori %r11, %r11, 4205
	stw %r11, 612(%r3)
	lis %r11, 28650
	ori %r11, %r11, 18774
	stw %r11, 616(%r3)
	lis %r11, -11761
	ori %r11, %r11, 26637
	stw %r11, 620(%r3)
	lis %r11, -1
	ori %r11, %r11, 65534
	stw %r11, 624(%r3)
	lis %r11, 32767
	ori %r11, %r11, 65535
	stw %r11, 628(%r3)
	lis %r11, -32768
	ori %r11, %r11, 4
	stw %r11, 632(%r3)
	lis %r11, 32767
	ori %r11, %r11, 65531
	stw %r11, 636(%r3)
	lis %r11, 0
	ori %r11, %r11, 12
	stw %r11, 640(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 644(%r3)
	ld %r11, 1024(%r3)
	ld %r12, 608(%r3)
	addc %r11, %r11, %r12
	std %r11, 992(%r3)
	ld %r11, 1032(%r3)
	ld %r12, 616(%r3)
	adde %r11, %r11, %r12
	std %r11, 1000(%r3)
	ld %r11, 1040(%r3)
	ld %r12, 624(%r3)
	adde %r11, %r11, %r12
	std %r11, 1008(%r3)
	ld %r11, 1048(%r3)
	ld %r12, 632(%r3)
	adde %r11, %r11, %r12
	std %r11, 1016(%r3)
	ld %r11, 640(%r3)
	addze %r11, %r11
	std %r11, 1024(%r3)
	li %r31, 40
20:
	addi %r31, %r31, -1
	add %r4, %r3, %r31
	lbz %r4, 992(%r4)
	rldicr %r5, %r31, 3, 60
	add %r5, %r3, %r5
	li %r7, 1
	and %r6, %r4, %r7
	stb %r6, 608(%r5)
	rldicl %r6, %r4, 63, 1
	and %r6, %r6, %r7
	stb %r6, 609(%r5)
	rldicl %r6, %r4, 62, 2
	and %r6, %r6, %r7
	stb %r6, 610(%r5)
	rldicl %r6, %r4, 61, 3
	and %r6, %r6, %r7
	stb %r6, 611(%r5)
	rldicl %r6, %r4, 60, 4
	and %r6, %r6, %r7
	stb %r6, 612(%r5)
	rldicl %r6, %r4, 59, 5
	and %r6, %r6, %r7
	stb %r6, 613(%r5)
	rldicl %r6, %r4, 58, 6
	and %r6, %r6, %r7
	stb %r6, 614(%r5)
	rldicl %r6, %r4, 57, 7
	and %r6, %r6, %r7
	stb %r6, 615(%r5)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 320(%r3)
	std %r4, 3424(%r3)
	ld %r4, 328(%r3)
	std %r4, 3432(%r3)
	ld %r4, 336(%r3)
	std %r4, 3440(%r3)
	ld %r4, 344(%r3)
	std %r4, 3448(%r3)
	ld %r4, 352(%r3)
	std %r4, 3456(%r3)
	ld %r4, 360(%r3)
	std %r4, 3464(%r3)
	ld %r4, 368(%r3)
	std %r4, 3472(%r3)
	ld %r4, 376(%r3)
	std %r4, 3480(%r3)
	ld %r4, 224(%r3)
	std %r4, 3488(%r3)
	ld %r4, 232(%r3)
	std %r4, 3496(%r3)
	ld %r4, 240(%r3)
	std %r4, 3504(%r3)
	ld %r4, 248(%r3)
	std %r4, 3512(%r3)
	ld %r4, 256(%r3)
	std %r4, 3520(%r3)
	ld %r4, 264(%r3)
	std %r4, 3528(%r3)
	ld %r4, 272(%r3)
	std %r4, 3536(%r3)
	ld %r4, 280(%r3)
	std %r4, 3544(%r3)
	ld %r4, 288(%r3)
	std %r4, 3552(%r3)
	ld %r4, 296(%r3)
	std %r4, 3560(%r3)
	ld %r4, 304(%r3)
	std %r4, 3568(%r3)
	ld %r4, 312(%r3)
	std %r4, 3576(%r3)
	lis %r11, 10692
	ori %r11, %r11, 48607
	stw %r11, 3552(%r3)
	lis %r11, -10084
	ori %r11, %r11, 57186
	stw %r11, 3556(%r3)
	lis %r11, 30852
	ori %r11, %r11, 12432
	stw %r11, 3560(%r3)
	lis %r11, -21264
	ori %r11, %r11, 1485
	stw %r11, 3564(%r3)
	lis %r11, -2271
	ori %r11, %r11, 11990
	stw %r11, 3568(%r3)
	lis %r11, -6750
	ori %r11, %r11, 8363
	stw %r11, 3572(%r3)
	lis %r11, 1159
	ori %r11, %r11, 18484
	stw %r11, 3576(%r3)
	lis %r11, -9168
	ori %r11, %r11, 1565
	stw %r11, 3580(%r3)
	li %r30, 4
21:
	addi %r6, %r30, -4
	cmpldi %cr0, %r6, 0
	beq %cr0, 22f
	bl {vg_p256_point_zdbla}
22:
	li %r31, 0
	li %r12, 20
	li %r4, 20
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 859(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 855(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 851(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 847(%r4)
	add %r9, %r9, %r5
	lbz %r10, 863(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 4, 60
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P256_COMB}
	addi %r8, %r8, ({VG_P256_COMB}
	li %r4, 1024
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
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
	addi %r7, %r7, 1
	addi %r6, %r7, -17
	cmpldi %cr0, %r6, 0
	bne %cr0, 23b
	li %r4, 3424
	stxvd2x 32, %r3, %r4
	li %r4, 3440
	stxvd2x 33, %r3, %r4
	li %r4, 3456
	stxvd2x 34, %r3, %r4
	li %r4, 3472
	stxvd2x 35, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3488(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3492(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3496(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3500(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3504(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3508(%r3)
	lis %r11, -1
	ori %r11, %r11, 65534
	stw %r11, 3512(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3516(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 3456(%r3)
	ld %r5, 3488(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3456(%r3)
	ld %r4, 3464(%r3)
	ld %r5, 3496(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3464(%r3)
	ld %r4, 3472(%r3)
	ld %r5, 3504(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3472(%r3)
	ld %r4, 3480(%r3)
	ld %r5, 3512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3480(%r3)
	ld %r4, 3488(%r3)
	ld %r5, 160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3488(%r3)
	ld %r4, 3496(%r3)
	ld %r5, 168(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3496(%r3)
	ld %r4, 3504(%r3)
	ld %r5, 176(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3504(%r3)
	ld %r4, 3512(%r3)
	ld %r5, 184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3512(%r3)
	li %r4, 992
	li %r5, 160
	li %r6, 3456
	bl {vg_p256_sub_mod_p}
	li %r4, 20
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	lbz %r4, 863(%r4)
	addi %r10, %r4, -1
	ld %r4, 3456(%r3)
	ld %r5, 992(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3456(%r3)
	ld %r4, 3464(%r3)
	ld %r5, 1000(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3464(%r3)
	ld %r4, 3472(%r3)
	ld %r5, 1008(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3472(%r3)
	ld %r4, 3480(%r3)
	ld %r5, 1016(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3480(%r3)
	addi %r6, %r30, -4
	cmpldi %cr0, %r6, 0
	beq %cr0, 24f
	bl {vg_p256_point_zmadd}
	b 25f
24:
	ld %r4, 3424(%r3)
	std %r4, 3328(%r3)
	ld %r4, 3432(%r3)
	std %r4, 3336(%r3)
	ld %r4, 3440(%r3)
	std %r4, 3344(%r3)
	ld %r4, 3448(%r3)
	std %r4, 3352(%r3)
	ld %r4, 3456(%r3)
	std %r4, 3360(%r3)
	ld %r4, 3464(%r3)
	std %r4, 3368(%r3)
	ld %r4, 3472(%r3)
	std %r4, 3376(%r3)
	ld %r4, 3480(%r3)
	std %r4, 3384(%r3)
	ld %r4, 3488(%r3)
	std %r4, 3392(%r3)
	ld %r4, 3496(%r3)
	std %r4, 3400(%r3)
	ld %r4, 3504(%r3)
	std %r4, 3408(%r3)
	ld %r4, 3512(%r3)
	std %r4, 3416(%r3)
	ld %r4, 3488(%r3)
	std %r4, 3296(%r3)
	ld %r4, 3496(%r3)
	std %r4, 3304(%r3)
	ld %r4, 3504(%r3)
	std %r4, 3312(%r3)
	ld %r4, 3512(%r3)
	std %r4, 3320(%r3)
25:
	li %r31, 10
26:
	addi %r31, %r31, -1
	li %r4, 24
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 623(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 619(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 615(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 611(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 607(%r4)
	add %r9, %r9, %r5
	lbz %r10, 627(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P256_COMB}
	addi %r8, %r8, ({VG_P256_COMB}
	li %r4, 2048
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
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
	addi %r7, %r7, 1
	addi %r6, %r7, -33
	cmpldi %cr0, %r6, 0
	bne %cr0, 27b
	li %r4, 3424
	stxvd2x 32, %r3, %r4
	li %r4, 3440
	stxvd2x 33, %r3, %r4
	li %r4, 3456
	stxvd2x 34, %r3, %r4
	li %r4, 3472
	stxvd2x 35, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 3488(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3492(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3496(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3500(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3504(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3508(%r3)
	lis %r11, -1
	ori %r11, %r11, 65534
	stw %r11, 3512(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3516(%r3)
	li %r7, 0
	xor %r10, %r9, %r7
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 3456(%r3)
	ld %r5, 3488(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3456(%r3)
	ld %r4, 3464(%r3)
	ld %r5, 3496(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3464(%r3)
	ld %r4, 3472(%r3)
	ld %r5, 3504(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3472(%r3)
	ld %r4, 3480(%r3)
	ld %r5, 3512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3480(%r3)
	ld %r4, 3488(%r3)
	ld %r5, 160(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3488(%r3)
	ld %r4, 3496(%r3)
	ld %r5, 168(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3496(%r3)
	ld %r4, 3504(%r3)
	ld %r5, 176(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3504(%r3)
	ld %r4, 3512(%r3)
	ld %r5, 184(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3512(%r3)
	li %r4, 992
	li %r5, 160
	li %r6, 3456
	bl {vg_p256_sub_mod_p}
	li %r4, 24
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	add %r4, %r4, %r30
	lbz %r4, 627(%r4)
	addi %r10, %r4, -1
	ld %r4, 3456(%r3)
	ld %r5, 992(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3456(%r3)
	ld %r4, 3464(%r3)
	ld %r5, 1000(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3464(%r3)
	ld %r4, 3472(%r3)
	ld %r5, 1008(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3472(%r3)
	ld %r4, 3480(%r3)
	ld %r5, 1016(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 3480(%r3)
	bl {vg_p256_point_zmadd}
	cmpldi %cr0, %r31, 0
	bne %cr0, 26b
	addi %r30, %r30, -1
	cmpldi %cr0, %r30, 0
	bne %cr0, 21b
	bl {vg_p256_point_ztoh}
	ld %r4, 3328(%r3)
	std %r4, 512(%r3)
	ld %r4, 3336(%r3)
	std %r4, 520(%r3)
	ld %r4, 3344(%r3)
	std %r4, 528(%r3)
	ld %r4, 3352(%r3)
	std %r4, 536(%r3)
	ld %r4, 3360(%r3)
	std %r4, 544(%r3)
	ld %r4, 3368(%r3)
	std %r4, 552(%r3)
	ld %r4, 3376(%r3)
	std %r4, 560(%r3)
	ld %r4, 3384(%r3)
	std %r4, 568(%r3)
	ld %r4, 3392(%r3)
	std %r4, 576(%r3)
	ld %r4, 3400(%r3)
	std %r4, 584(%r3)
	ld %r4, 3408(%r3)
	std %r4, 592(%r3)
	ld %r4, 3416(%r3)
	std %r4, 600(%r3)
	ld %r4, 576(%r3)
	ld %r5, 584(%r3)
	or %r4, %r4, %r5
	ld %r5, 592(%r3)
	or %r4, %r4, %r5
	ld %r5, 600(%r3)
	or %r4, %r4, %r5
	li %r5, 0
	subfc %r5, %r4, %r5
	subfe %r10, %r10, %r10
	ld %r4, 160(%r3)
	ld %r5, 512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 512(%r3)
	ld %r4, 168(%r3)
	ld %r5, 520(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 520(%r3)
	ld %r4, 176(%r3)
	ld %r5, 528(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 528(%r3)
	ld %r4, 184(%r3)
	ld %r5, 536(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 536(%r3)
	ld %r4, 3488(%r3)
	ld %r5, 544(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 544(%r3)
	ld %r4, 3496(%r3)
	ld %r5, 552(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 552(%r3)
	ld %r4, 3504(%r3)
	ld %r5, 560(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 560(%r3)
	ld %r4, 3512(%r3)
	ld %r5, 568(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 568(%r3)
	ld %r4, 160(%r3)
	ld %r5, 576(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 576(%r3)
	ld %r4, 168(%r3)
	ld %r5, 584(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 584(%r3)
	ld %r4, 176(%r3)
	ld %r5, 592(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 592(%r3)
	ld %r4, 184(%r3)
	ld %r5, 600(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 600(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	ld %r30, 4112(%r3)
	blr
