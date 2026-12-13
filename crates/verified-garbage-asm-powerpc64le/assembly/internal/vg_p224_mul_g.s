// The functions of `src/internal/vg_p224_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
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
	ld %r4, 1024(%r3)
	std %r4, 4112(%r3)
	ld %r4, 1032(%r3)
	std %r4, 4120(%r3)
	ld %r4, 1040(%r3)
	std %r4, 4128(%r3)
	ld %r4, 1048(%r3)
	std %r4, 4136(%r3)
	lis %r11, 0
	ori %r11, %r11, 1
	stw %r11, 704(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 708(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 712(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 716(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 720(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 724(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 728(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 732(%r3)
	lis %r11, -1
	ori %r11, %r11, 64301
	stw %r11, 608(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 612(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 616(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 620(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 624(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 628(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 632(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 636(%r3)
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
	ld %r5, 992(%r3)
	ld %r4, 1000(%r3)
	or %r5, %r5, %r4
	ld %r4, 1008(%r3)
	or %r5, %r5, %r4
	ld %r4, 1016(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	ld %r4, 704(%r3)
	ld %r5, 1024(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1024(%r3)
	ld %r4, 712(%r3)
	ld %r5, 1032(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1032(%r3)
	ld %r4, 720(%r3)
	ld %r5, 1040(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1040(%r3)
	ld %r4, 728(%r3)
	ld %r5, 1048(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1048(%r3)
	lis %r11, -23645
	ori %r11, %r11, 55958
	stw %r11, 608(%r3)
	lis %r11, -5086
	ori %r11, %r11, 54970
	stw %r11, 612(%r3)
	lis %r11, 8007
	ori %r11, %r11, 4033
	stw %r11, 616(%r3)
	lis %r11, 0
	ori %r11, %r11, 59741
	stw %r11, 620(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 624(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 628(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 632(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 636(%r3)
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
	ld %r5, 992(%r3)
	ld %r4, 1000(%r3)
	or %r5, %r5, %r4
	ld %r4, 1008(%r3)
	or %r5, %r5, %r4
	ld %r4, 1016(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	ld %r4, 704(%r3)
	ld %r5, 1024(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1024(%r3)
	ld %r4, 712(%r3)
	ld %r5, 1032(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1032(%r3)
	ld %r4, 720(%r3)
	ld %r5, 1040(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1040(%r3)
	ld %r4, 728(%r3)
	ld %r5, 1048(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 1048(%r3)
	lis %r11, 20945
	ori %r11, %r11, 60129
	stw %r11, 608(%r3)
	lis %r11, -2543
	ori %r11, %r11, 27485
	stw %r11, 612(%r3)
	lis %r11, -28765
	ori %r11, %r11, 34784
	stw %r11, 616(%r3)
	lis %r11, 0
	ori %r11, %r11, 29870
	stw %r11, 620(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 624(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 628(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 632(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 636(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	lis %r11, 25536
	ori %r11, %r11, 22989
	stw %r11, 3552(%r3)
	lis %r11, -6296
	ori %r11, %r11, 52726
	stw %r11, 3556(%r3)
	lis %r11, -13072
	ori %r11, %r11, 4880
	stw %r11, 3560(%r3)
	lis %r11, 4218
	ori %r11, %r11, 49907
	stw %r11, 3564(%r3)
	lis %r11, -14254
	ori %r11, %r11, 33105
	stw %r11, 3568(%r3)
	lis %r11, 15822
	ori %r11, %r11, 47768
	stw %r11, 3572(%r3)
	lis %r11, 32704
	ori %r11, %r11, 12179
	stw %r11, 3576(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3580(%r3)
	li %r31, 0
	li %r12, 72
	li %r4, 8
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 829(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 827(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 825(%r4)
	add %r9, %r9, %r5
	lbz %r10, 831(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 3, 61
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P224_HCOMB}
	addi %r8, %r8, ({VG_P224_HCOMB}
	li %r4, 512
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	li %r7, 1
21:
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
	addi %r6, %r7, -9
	cmpldi %cr0, %r6, 0
	bne %cr0, 21b
	li %r4, 3424
	stxvd2x 32, %r3, %r4
	li %r4, 3440
	stxvd2x 33, %r3, %r4
	li %r4, 3456
	stxvd2x 34, %r3, %r4
	li %r4, 3472
	stxvd2x 35, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3488(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3492(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3496(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3500(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3504(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3508(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	bl {vg_p224_sub_mod_p}
	li %r4, 8
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 831(%r4)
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
	li %r31, 18
22:
	addi %r31, %r31, -1
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 617(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 615(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 613(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 611(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 609(%r4)
	add %r9, %r9, %r5
	lbz %r10, 619(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P224_HCOMB}
	addi %r8, %r8, ({VG_P224_HCOMB}
	li %r4, 2048
	mulld %r4, %r4, %r31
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
	addi %r6, %r7, -33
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
	ori %r11, %r11, 0
	stw %r11, 3488(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3492(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3496(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3500(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3504(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3508(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	bl {vg_p224_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 619(%r4)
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
	bl {vg_p224_point_zmadd}
	cmpldi %cr0, %r31, 0
	bne %cr0, 22b
	bl {vg_p224_point_zdbla}
	li %r31, 0
	li %r12, 72
	li %r4, 8
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 828(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 826(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 824(%r4)
	add %r9, %r9, %r5
	lbz %r10, 830(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 3, 61
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P224_HCOMB}
	addi %r8, %r8, ({VG_P224_HCOMB}
	li %r4, 512
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	li %r7, 1
24:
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
	addi %r6, %r7, -9
	cmpldi %cr0, %r6, 0
	bne %cr0, 24b
	li %r4, 3424
	stxvd2x 32, %r3, %r4
	li %r4, 3440
	stxvd2x 33, %r3, %r4
	li %r4, 3456
	stxvd2x 34, %r3, %r4
	li %r4, 3472
	stxvd2x 35, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3488(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3492(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3496(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3500(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3504(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3508(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	bl {vg_p224_sub_mod_p}
	li %r4, 8
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 830(%r4)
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
	bl {vg_p224_point_zmadd}
	li %r31, 18
25:
	addi %r31, %r31, -1
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 616(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 614(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 612(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 610(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 608(%r4)
	add %r9, %r9, %r5
	lbz %r10, 618(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 5, 59
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P224_HCOMB}
	addi %r8, %r8, ({VG_P224_HCOMB}
	li %r4, 2048
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	li %r7, 1
26:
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
	bne %cr0, 26b
	li %r4, 3424
	stxvd2x 32, %r3, %r4
	li %r4, 3440
	stxvd2x 33, %r3, %r4
	li %r4, 3456
	stxvd2x 34, %r3, %r4
	li %r4, 3472
	stxvd2x 35, %r3, %r4
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3488(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3492(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3496(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 3500(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3504(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 3508(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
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
	bl {vg_p224_sub_mod_p}
	li %r4, 12
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 618(%r4)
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
	bl {vg_p224_point_zmadd}
	cmpldi %cr0, %r31, 0
	bne %cr0, 25b
	bl {vg_p224_point_ztoh}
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
	ld %r4, 4112(%r3)
	std %r4, 1024(%r3)
	ld %r4, 4120(%r3)
	std %r4, 1032(%r3)
	ld %r4, 4128(%r3)
	std %r4, 1040(%r3)
	ld %r4, 4136(%r3)
	std %r4, 1048(%r3)
	lis %r11, -1
	ori %r11, %r11, 64301
	stw %r11, 608(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 612(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 616(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 620(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 624(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 628(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 632(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 636(%r3)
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
	ld %r5, 992(%r3)
	ld %r4, 1000(%r3)
	or %r5, %r5, %r4
	ld %r4, 1008(%r3)
	or %r5, %r5, %r4
	ld %r4, 1016(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	lis %r11, -1362
	ori %r11, %r11, 61381
	stw %r11, 704(%r3)
	lis %r11, 30398
	ori %r11, %r11, 27979
	stw %r11, 708(%r3)
	lis %r11, 25848
	ori %r11, %r11, 12187
	stw %r11, 712(%r3)
	lis %r11, 8143
	ori %r11, %r11, 23062
	stw %r11, 716(%r3)
	lis %r11, -28588
	ori %r11, %r11, 37125
	stw %r11, 720(%r3)
	lis %r11, -26961
	ori %r11, %r11, 22013
	stw %r11, 724(%r3)
	lis %r11, -27364
	ori %r11, %r11, 31856
	stw %r11, 728(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 732(%r3)
	lis %r11, -17685
	ori %r11, %r11, 1481
	stw %r11, 736(%r3)
	lis %r11, 22823
	ori %r11, %r11, 61248
	stw %r11, 740(%r3)
	lis %r11, 9352
	ori %r11, %r11, 2828
	stw %r11, 744(%r3)
	lis %r11, -26499
	ori %r11, %r11, 31381
	stw %r11, 748(%r3)
	lis %r11, 32637
	ori %r11, %r11, 11335
	stw %r11, 752(%r3)
	lis %r11, 722
	ori %r11, %r11, 41101
	stw %r11, 756(%r3)
	lis %r11, 2477
	ori %r11, %r11, 55270
	stw %r11, 760(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 764(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 768(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 772(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 776(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 780(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 784(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 788(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 792(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 796(%r3)
	ld %r4, 704(%r3)
	ld %r5, 512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 512(%r3)
	ld %r4, 712(%r3)
	ld %r5, 520(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 520(%r3)
	ld %r4, 720(%r3)
	ld %r5, 528(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 528(%r3)
	ld %r4, 728(%r3)
	ld %r5, 536(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 536(%r3)
	ld %r4, 736(%r3)
	ld %r5, 544(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 544(%r3)
	ld %r4, 744(%r3)
	ld %r5, 552(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 552(%r3)
	ld %r4, 752(%r3)
	ld %r5, 560(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 560(%r3)
	ld %r4, 760(%r3)
	ld %r5, 568(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 568(%r3)
	ld %r4, 768(%r3)
	ld %r5, 576(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 576(%r3)
	ld %r4, 776(%r3)
	ld %r5, 584(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 584(%r3)
	ld %r4, 784(%r3)
	ld %r5, 592(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 592(%r3)
	ld %r4, 792(%r3)
	ld %r5, 600(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 600(%r3)
	lis %r11, -23645
	ori %r11, %r11, 55958
	stw %r11, 608(%r3)
	lis %r11, -5086
	ori %r11, %r11, 54970
	stw %r11, 612(%r3)
	lis %r11, 8007
	ori %r11, %r11, 4033
	stw %r11, 616(%r3)
	lis %r11, 0
	ori %r11, %r11, 59741
	stw %r11, 620(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 624(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 628(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 632(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 636(%r3)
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
	ld %r5, 992(%r3)
	ld %r4, 1000(%r3)
	or %r5, %r5, %r4
	ld %r4, 1008(%r3)
	or %r5, %r5, %r4
	ld %r4, 1016(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	lis %r11, -1362
	ori %r11, %r11, 61381
	stw %r11, 704(%r3)
	lis %r11, 30398
	ori %r11, %r11, 27979
	stw %r11, 708(%r3)
	lis %r11, 25848
	ori %r11, %r11, 12187
	stw %r11, 712(%r3)
	lis %r11, 8143
	ori %r11, %r11, 23062
	stw %r11, 716(%r3)
	lis %r11, -28588
	ori %r11, %r11, 37125
	stw %r11, 720(%r3)
	lis %r11, -26961
	ori %r11, %r11, 22013
	stw %r11, 724(%r3)
	lis %r11, -27364
	ori %r11, %r11, 31856
	stw %r11, 728(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 732(%r3)
	lis %r11, 17684
	ori %r11, %r11, 64056
	stw %r11, 736(%r3)
	lis %r11, -22824
	ori %r11, %r11, 4287
	stw %r11, 740(%r3)
	lis %r11, -9353
	ori %r11, %r11, 62707
	stw %r11, 744(%r3)
	lis %r11, 26498
	ori %r11, %r11, 34153
	stw %r11, 748(%r3)
	lis %r11, -32638
	ori %r11, %r11, 54200
	stw %r11, 752(%r3)
	lis %r11, -723
	ori %r11, %r11, 24434
	stw %r11, 756(%r3)
	lis %r11, -2478
	ori %r11, %r11, 10265
	stw %r11, 760(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 764(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 768(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 772(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 776(%r3)
	lis %r11, -1
	ori %r11, %r11, 65535
	stw %r11, 780(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 784(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 788(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 792(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 796(%r3)
	ld %r4, 704(%r3)
	ld %r5, 512(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 512(%r3)
	ld %r4, 712(%r3)
	ld %r5, 520(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 520(%r3)
	ld %r4, 720(%r3)
	ld %r5, 528(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 528(%r3)
	ld %r4, 728(%r3)
	ld %r5, 536(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 536(%r3)
	ld %r4, 736(%r3)
	ld %r5, 544(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 544(%r3)
	ld %r4, 744(%r3)
	ld %r5, 552(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 552(%r3)
	ld %r4, 752(%r3)
	ld %r5, 560(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 560(%r3)
	ld %r4, 760(%r3)
	ld %r5, 568(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 568(%r3)
	ld %r4, 768(%r3)
	ld %r5, 576(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 576(%r3)
	ld %r4, 776(%r3)
	ld %r5, 584(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 584(%r3)
	ld %r4, 784(%r3)
	ld %r5, 592(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 592(%r3)
	ld %r4, 792(%r3)
	ld %r5, 600(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 600(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	blr
	.p2align 6
