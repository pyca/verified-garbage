// The functions of `src/internal/vg_p224_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_mul_g:
	std %r31, 4096(%r3)
	mflr %r0
	std %r0, 4104(%r3)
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
20:
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 619(%r4)
	add %r9, %r9, %r5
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
	lbz %r10, 621(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P224_HCOMB}
	addi %r8, %r8, ({VG_P224_HCOMB}
	li %r4, 4096
	mulld %r4, %r4, %r31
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
	addi %r6, %r7, -65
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
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 621(%r4)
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
	addi %r6, %r31, -15
	cmpldi %cr0, %r6, 0
	beq %cr0, 22f
	cmpldi %cr0, %r31, 0
	beq %cr0, 24f
	bl {vg_p224_point_jmadd}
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
25:
	b 23f
22:
	ld %r4, 3424(%r3)
	std %r4, 3232(%r3)
	ld %r4, 3432(%r3)
	std %r4, 3240(%r3)
	ld %r4, 3440(%r3)
	std %r4, 3248(%r3)
	ld %r4, 3448(%r3)
	std %r4, 3256(%r3)
	ld %r4, 3456(%r3)
	std %r4, 3264(%r3)
	ld %r4, 3464(%r3)
	std %r4, 3272(%r3)
	ld %r4, 3472(%r3)
	std %r4, 3280(%r3)
	ld %r4, 3480(%r3)
	std %r4, 3288(%r3)
	ld %r4, 3488(%r3)
	std %r4, 3296(%r3)
	ld %r4, 3496(%r3)
	std %r4, 3304(%r3)
	ld %r4, 3504(%r3)
	std %r4, 3312(%r3)
	ld %r4, 3512(%r3)
	std %r4, 3320(%r3)
23:
	addi %r31, %r31, 1
	addi %r6, %r31, -16
	cmpldi %cr0, %r6, 0
	bne %cr0, 20b
	bl {vg_p224_point_jdbl}
	bl {vg_p224_point_jdbl_o}
	li %r31, 0
26:
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	li %r9, 0
	add %r9, %r9, %r9
	lbz %r5, 618(%r4)
	add %r9, %r9, %r5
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
	lbz %r10, 620(%r4)
	addi %r10, %r10, -1
	rldicl %r10, %r10, 6, 58
	xor %r9, %r9, %r10
	addi %r9, %r9, 1
	bcl 20, 31, 2f
2:
	mflr %r8
	addis %r8, %r8, ({VG_P224_HCOMB}
	addi %r8, %r8, ({VG_P224_HCOMB}
	li %r4, 4096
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
	addi %r6, %r7, -65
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
	li %r4, 14
	mulld %r4, %r4, %r31
	add %r4, %r3, %r4
	lbz %r4, 620(%r4)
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
	addi %r6, %r31, -15
	cmpldi %cr0, %r6, 0
	beq %cr0, 28f
	bl {vg_p224_point_jmadd}
	b 29f
28:
	bl {vg_p224_point_jmadd_o}
29:
	addi %r31, %r31, 1
	addi %r6, %r31, -16
	cmpldi %cr0, %r6, 0
	bne %cr0, 26b
	bl {vg_p224_point_jtoh}
	bl {vg_p224_point_jtoh_o}
	ld %r4, 3232(%r3)
	std %r4, 3424(%r3)
	ld %r4, 3240(%r3)
	std %r4, 3432(%r3)
	ld %r4, 3248(%r3)
	std %r4, 3440(%r3)
	ld %r4, 3256(%r3)
	std %r4, 3448(%r3)
	ld %r4, 3264(%r3)
	std %r4, 3456(%r3)
	ld %r4, 3272(%r3)
	std %r4, 3464(%r3)
	ld %r4, 3280(%r3)
	std %r4, 3472(%r3)
	ld %r4, 3288(%r3)
	std %r4, 3480(%r3)
	ld %r4, 3296(%r3)
	std %r4, 3488(%r3)
	ld %r4, 3304(%r3)
	std %r4, 3496(%r3)
	ld %r4, 3312(%r3)
	std %r4, 3504(%r3)
	ld %r4, 3320(%r3)
	std %r4, 3512(%r3)
	bl {vg_p224_point_a3_add}
	ld %r4, 3232(%r3)
	std %r4, 512(%r3)
	ld %r4, 3240(%r3)
	std %r4, 520(%r3)
	ld %r4, 3248(%r3)
	std %r4, 528(%r3)
	ld %r4, 3256(%r3)
	std %r4, 536(%r3)
	ld %r4, 3264(%r3)
	std %r4, 544(%r3)
	ld %r4, 3272(%r3)
	std %r4, 552(%r3)
	ld %r4, 3280(%r3)
	std %r4, 560(%r3)
	ld %r4, 3288(%r3)
	std %r4, 568(%r3)
	ld %r4, 3296(%r3)
	std %r4, 576(%r3)
	ld %r4, 3304(%r3)
	std %r4, 584(%r3)
	ld %r4, 3312(%r3)
	std %r4, 592(%r3)
	ld %r4, 3320(%r3)
	std %r4, 600(%r3)
	ld %r0, 4104(%r3)
	mtlr %r0
	ld %r31, 4096(%r3)
	blr
