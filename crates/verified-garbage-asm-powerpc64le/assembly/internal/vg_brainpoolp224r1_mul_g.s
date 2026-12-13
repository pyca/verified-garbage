// The functions of `src/internal/vg_brainpoolp224r1_mul_g.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_mul_g:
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
	addis %r8, %r8, ({VG_BRAINPOOLP224R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP224R1_HCOMB}
	li %r4, 512
	mulld %r4, %r4, %r12
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	li %r7, 1
20:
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
	bne %cr0, 20b
	li %r4, 3424
	stxvd2x 32, %r3, %r4
	li %r4, 3440
	stxvd2x 33, %r3, %r4
	li %r4, 3456
	stxvd2x 34, %r3, %r4
	li %r4, 3472
	stxvd2x 35, %r3, %r4
	lis %r11, 8373
	ori %r11, %r11, 25335
	stw %r11, 3488(%r3)
	lis %r11, -10622
	ori %r11, %r11, 30814
	stw %r11, 3492(%r3)
	lis %r11, 23743
	ori %r11, %r11, 905
	stw %r11, 3496(%r3)
	lis %r11, -22296
	ori %r11, %r11, 17039
	stw %r11, 3500(%r3)
	lis %r11, 31575
	ori %r11, %r11, 27893
	stw %r11, 3504(%r3)
	lis %r11, 7231
	ori %r11, %r11, 45636
	stw %r11, 3508(%r3)
	lis %r11, 31030
	ori %r11, %r11, 1553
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
	bl {vg_brainpoolp224r1_sub_mod_p}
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
21:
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
	addis %r8, %r8, ({VG_BRAINPOOLP224R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP224R1_HCOMB}
	li %r4, 2048
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	li %r7, 1
22:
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
	bne %cr0, 22b
	li %r4, 3424
	stxvd2x 32, %r3, %r4
	li %r4, 3440
	stxvd2x 33, %r3, %r4
	li %r4, 3456
	stxvd2x 34, %r3, %r4
	li %r4, 3472
	stxvd2x 35, %r3, %r4
	lis %r11, 8373
	ori %r11, %r11, 25335
	stw %r11, 3488(%r3)
	lis %r11, -10622
	ori %r11, %r11, 30814
	stw %r11, 3492(%r3)
	lis %r11, 23743
	ori %r11, %r11, 905
	stw %r11, 3496(%r3)
	lis %r11, -22296
	ori %r11, %r11, 17039
	stw %r11, 3500(%r3)
	lis %r11, 31575
	ori %r11, %r11, 27893
	stw %r11, 3504(%r3)
	lis %r11, 7231
	ori %r11, %r11, 45636
	stw %r11, 3508(%r3)
	lis %r11, 31030
	ori %r11, %r11, 1553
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
	bl {vg_brainpoolp224r1_sub_mod_p}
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
	bl {vg_brainpoolp224r1_point_zmadd}
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	bl {vg_brainpoolp224r1_point_zdbla}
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
	addis %r8, %r8, ({VG_BRAINPOOLP224R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP224R1_HCOMB}
	li %r4, 512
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
	addi %r6, %r7, -9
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
	lis %r11, 8373
	ori %r11, %r11, 25335
	stw %r11, 3488(%r3)
	lis %r11, -10622
	ori %r11, %r11, 30814
	stw %r11, 3492(%r3)
	lis %r11, 23743
	ori %r11, %r11, 905
	stw %r11, 3496(%r3)
	lis %r11, -22296
	ori %r11, %r11, 17039
	stw %r11, 3500(%r3)
	lis %r11, 31575
	ori %r11, %r11, 27893
	stw %r11, 3504(%r3)
	lis %r11, 7231
	ori %r11, %r11, 45636
	stw %r11, 3508(%r3)
	lis %r11, 31030
	ori %r11, %r11, 1553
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
	bl {vg_brainpoolp224r1_sub_mod_p}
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
	bl {vg_brainpoolp224r1_point_zmadd}
	li %r31, 18
24:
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
	addis %r8, %r8, ({VG_BRAINPOOLP224R1_HCOMB}
	addi %r8, %r8, ({VG_BRAINPOOLP224R1_HCOMB}
	li %r4, 2048
	mulld %r4, %r4, %r31
	add %r8, %r8, %r4
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	li %r7, 1
25:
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
	bne %cr0, 25b
	li %r4, 3424
	stxvd2x 32, %r3, %r4
	li %r4, 3440
	stxvd2x 33, %r3, %r4
	li %r4, 3456
	stxvd2x 34, %r3, %r4
	li %r4, 3472
	stxvd2x 35, %r3, %r4
	lis %r11, 8373
	ori %r11, %r11, 25335
	stw %r11, 3488(%r3)
	lis %r11, -10622
	ori %r11, %r11, 30814
	stw %r11, 3492(%r3)
	lis %r11, 23743
	ori %r11, %r11, 905
	stw %r11, 3496(%r3)
	lis %r11, -22296
	ori %r11, %r11, 17039
	stw %r11, 3500(%r3)
	lis %r11, 31575
	ori %r11, %r11, 27893
	stw %r11, 3504(%r3)
	lis %r11, 7231
	ori %r11, %r11, 45636
	stw %r11, 3508(%r3)
	lis %r11, 31030
	ori %r11, %r11, 1553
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
	bl {vg_brainpoolp224r1_sub_mod_p}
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
	bl {vg_brainpoolp224r1_point_zmadd}
	cmpldi %cr0, %r31, 0
	bne %cr0, 24b
	bl {vg_brainpoolp224r1_point_ztoh}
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
	blr
	.p2align 6
