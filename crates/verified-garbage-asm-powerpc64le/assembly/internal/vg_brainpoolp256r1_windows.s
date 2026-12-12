// The functions of `src/internal/vg_brainpoolp256r1_windows.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_windows:
	std %r31, 1504(%r3)
	mflr %r0
	std %r0, 1512(%r3)
	ld %r4, 160(%r3)
	std %r4, 4864(%r3)
	ld %r4, 168(%r3)
	std %r4, 4872(%r3)
	ld %r4, 176(%r3)
	std %r4, 4880(%r3)
	ld %r4, 184(%r3)
	std %r4, 4888(%r3)
	ld %r4, 224(%r3)
	std %r4, 4896(%r3)
	ld %r4, 232(%r3)
	std %r4, 4904(%r3)
	ld %r4, 240(%r3)
	std %r4, 4912(%r3)
	ld %r4, 248(%r3)
	std %r4, 4920(%r3)
	ld %r4, 160(%r3)
	std %r4, 4928(%r3)
	ld %r4, 168(%r3)
	std %r4, 4936(%r3)
	ld %r4, 176(%r3)
	std %r4, 4944(%r3)
	ld %r4, 184(%r3)
	std %r4, 4952(%r3)
	ld %r4, 1280(%r3)
	std %r4, 4960(%r3)
	ld %r4, 1288(%r3)
	std %r4, 4968(%r3)
	ld %r4, 1296(%r3)
	std %r4, 4976(%r3)
	ld %r4, 1304(%r3)
	std %r4, 4984(%r3)
	ld %r4, 1440(%r3)
	std %r4, 4992(%r3)
	ld %r4, 1448(%r3)
	std %r4, 5000(%r3)
	ld %r4, 1456(%r3)
	std %r4, 5008(%r3)
	ld %r4, 1464(%r3)
	std %r4, 5016(%r3)
	ld %r4, 224(%r3)
	std %r4, 5024(%r3)
	ld %r4, 232(%r3)
	std %r4, 5032(%r3)
	ld %r4, 240(%r3)
	std %r4, 5040(%r3)
	ld %r4, 248(%r3)
	std %r4, 5048(%r3)
	ld %r4, 1280(%r3)
	std %r4, 608(%r3)
	ld %r4, 1288(%r3)
	std %r4, 616(%r3)
	ld %r4, 1296(%r3)
	std %r4, 624(%r3)
	ld %r4, 1304(%r3)
	std %r4, 632(%r3)
	ld %r4, 1440(%r3)
	std %r4, 640(%r3)
	ld %r4, 1448(%r3)
	std %r4, 648(%r3)
	ld %r4, 1456(%r3)
	std %r4, 656(%r3)
	ld %r4, 1464(%r3)
	std %r4, 664(%r3)
	ld %r4, 224(%r3)
	std %r4, 672(%r3)
	ld %r4, 232(%r3)
	std %r4, 680(%r3)
	ld %r4, 240(%r3)
	std %r4, 688(%r3)
	ld %r4, 248(%r3)
	std %r4, 696(%r3)
	li %r31, 14
20:
	addi %r31, %r31, -1
	li %r4, 800
	li %r5, 608
	li %r6, 1280
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 640
	li %r6, 1440
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 672
	li %r6, 224
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 608
	li %r6, 640
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 1280
	li %r6, 1440
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 800
	li %r6, 832
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 928
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 928
	li %r5, 608
	li %r6, 672
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 1280
	li %r6, 224
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 960
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 960
	li %r5, 800
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 960
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 960
	li %r5, 640
	li %r6, 672
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 704
	li %r5, 1440
	li %r6, 224
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 960
	li %r6, 704
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 832
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 960
	li %r6, 704
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 768
	li %r5, 256
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 288
	li %r6, 864
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 768
	li %r5, 704
	li %r6, 768
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 704
	li %r5, 832
	li %r6, 768
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 768
	li %r5, 832
	li %r6, 768
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 736
	li %r5, 704
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 800
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 832
	li %r5, 832
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 256
	li %r6, 864
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 288
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 832
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 800
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 864
	li %r5, 256
	li %r6, 864
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 800
	li %r5, 832
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 736
	li %r5, 736
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 800
	li %r5, 960
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 896
	li %r6, 704
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 704
	li %r6, 800
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 800
	li %r5, 896
	li %r6, 832
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 768
	li %r5, 960
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 768
	li %r5, 768
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r6, 96
	mulld %r6, %r6, %r31
	addi %r5, %r3, 6304
	subf %r5, %r6, %r5
	ld %r4, 704(%r3)
	std %r4, 0(%r5)
	ld %r4, 712(%r3)
	std %r4, 8(%r5)
	ld %r4, 720(%r3)
	std %r4, 16(%r5)
	ld %r4, 728(%r3)
	std %r4, 24(%r5)
	ld %r4, 736(%r3)
	std %r4, 32(%r5)
	ld %r4, 744(%r3)
	std %r4, 40(%r5)
	ld %r4, 752(%r3)
	std %r4, 48(%r5)
	ld %r4, 760(%r3)
	std %r4, 56(%r5)
	ld %r4, 768(%r3)
	std %r4, 64(%r5)
	ld %r4, 776(%r3)
	std %r4, 72(%r5)
	ld %r4, 784(%r3)
	std %r4, 80(%r5)
	ld %r4, 792(%r3)
	std %r4, 88(%r5)
	ld %r4, 704(%r3)
	std %r4, 608(%r3)
	ld %r4, 712(%r3)
	std %r4, 616(%r3)
	ld %r4, 720(%r3)
	std %r4, 624(%r3)
	ld %r4, 728(%r3)
	std %r4, 632(%r3)
	ld %r4, 736(%r3)
	std %r4, 640(%r3)
	ld %r4, 744(%r3)
	std %r4, 648(%r3)
	ld %r4, 752(%r3)
	std %r4, 656(%r3)
	ld %r4, 760(%r3)
	std %r4, 664(%r3)
	ld %r4, 768(%r3)
	std %r4, 672(%r3)
	ld %r4, 776(%r3)
	std %r4, 680(%r3)
	ld %r4, 784(%r3)
	std %r4, 688(%r3)
	ld %r4, 792(%r3)
	std %r4, 696(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 160(%r3)
	std %r4, 512(%r3)
	ld %r4, 168(%r3)
	std %r4, 520(%r3)
	ld %r4, 176(%r3)
	std %r4, 528(%r3)
	ld %r4, 184(%r3)
	std %r4, 536(%r3)
	ld %r4, 224(%r3)
	std %r4, 544(%r3)
	ld %r4, 232(%r3)
	std %r4, 552(%r3)
	ld %r4, 240(%r3)
	std %r4, 560(%r3)
	ld %r4, 248(%r3)
	std %r4, 568(%r3)
	ld %r4, 160(%r3)
	std %r4, 576(%r3)
	ld %r4, 168(%r3)
	std %r4, 584(%r3)
	ld %r4, 176(%r3)
	std %r4, 592(%r3)
	ld %r4, 184(%r3)
	std %r4, 600(%r3)
	li %r31, 64
21:
	addi %r31, %r31, -1
	li %r4, 608
	li %r5, 512
	li %r6, 576
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 800
	li %r5, 576
	li %r6, 576
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 640
	li %r5, 544
	li %r6, 800
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 672
	li %r5, 576
	li %r6, 160
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 800
	li %r5, 608
	li %r6, 608
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 640
	li %r6, 640
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 832
	li %r6, 832
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 608
	li %r6, 832
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 896
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 800
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 896
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 672
	li %r6, 672
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 256
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 960
	li %r5, 800
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 960
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 960
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 768
	li %r5, 640
	li %r6, 672
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 768
	li %r5, 768
	li %r6, 768
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 704
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 704
	li %r6, 896
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 704
	li %r5, 704
	li %r6, 896
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 736
	li %r5, 896
	li %r6, 704
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 736
	li %r5, 928
	li %r6, 736
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 736
	li %r5, 736
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 800
	li %r5, 704
	li %r6, 704
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 736
	li %r6, 736
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 832
	li %r6, 832
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 704
	li %r6, 832
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 896
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 800
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 896
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 768
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 256
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 960
	li %r5, 800
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 960
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 960
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 672
	li %r5, 736
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 672
	li %r5, 672
	li %r6, 672
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 608
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 608
	li %r5, 608
	li %r6, 896
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 608
	li %r5, 608
	li %r6, 896
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 640
	li %r5, 896
	li %r6, 608
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 640
	li %r5, 928
	li %r6, 640
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 640
	li %r5, 640
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 800
	li %r5, 608
	li %r6, 608
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 640
	li %r6, 640
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 832
	li %r6, 832
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 608
	li %r6, 832
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 896
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 800
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 896
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 672
	li %r6, 672
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 256
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 960
	li %r5, 800
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 960
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 960
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 768
	li %r5, 640
	li %r6, 672
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 768
	li %r5, 768
	li %r6, 768
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 704
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 704
	li %r6, 896
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 704
	li %r5, 704
	li %r6, 896
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 736
	li %r5, 896
	li %r6, 704
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 736
	li %r5, 928
	li %r6, 736
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 736
	li %r5, 736
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 800
	li %r5, 704
	li %r6, 704
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 736
	li %r6, 736
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 832
	li %r6, 832
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 704
	li %r6, 832
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 896
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 800
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 896
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 768
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 256
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 960
	li %r5, 800
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 960
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 960
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 672
	li %r5, 736
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 672
	li %r5, 672
	li %r6, 672
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 608
	li %r5, 928
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 608
	li %r5, 608
	li %r6, 896
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 608
	li %r5, 608
	li %r6, 896
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 640
	li %r5, 896
	li %r6, 608
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 640
	li %r5, 928
	li %r6, 640
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 864
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 640
	li %r5, 640
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 512
	li %r5, 608
	li %r6, 672
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 800
	li %r5, 672
	li %r6, 672
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 576
	li %r5, 800
	li %r6, 672
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 544
	li %r5, 640
	li %r6, 160
	bl {vg_brainpoolp256r1_add_mod_p}
	ld %r5, 576(%r3)
	ld %r4, 584(%r3)
	or %r5, %r5, %r4
	ld %r4, 592(%r3)
	or %r5, %r5, %r4
	ld %r4, 600(%r3)
	or %r5, %r5, %r4
	li %r4, 0
	subf %r4, %r5, %r4
	or %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	li %r5, 0
	subf %r5, %r4, %r5
	or %r10, %r5, %r5
	ld %r4, 224(%r3)
	ld %r5, 544(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 544(%r3)
	ld %r4, 232(%r3)
	ld %r5, 552(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 552(%r3)
	ld %r4, 240(%r3)
	ld %r5, 560(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 560(%r3)
	ld %r4, 248(%r3)
	ld %r5, 568(%r3)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 568(%r3)
	rldicr %r4, %r31, 2, 61
	add %r4, %r3, %r4
	lbz %r9, 4099(%r4)
	add %r9, %r9, %r9
	lbz %r5, 4098(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 4097(%r4)
	add %r9, %r9, %r5
	add %r9, %r9, %r9
	lbz %r5, 4096(%r4)
	add %r9, %r9, %r5
	li %r8, 16
	addi %r6, %r3, 6400
22:
	addi %r8, %r8, -1
	addi %r6, %r6, -96
	xor %r10, %r9, %r8
	addi %r10, %r10, -1
	rldicl %r10, %r10, 1, 63
	li %r5, 0
	subf %r10, %r10, %r5
	ld %r4, 608(%r3)
	ld %r5, 0(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 608(%r3)
	ld %r4, 616(%r3)
	ld %r5, 8(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 616(%r3)
	ld %r4, 624(%r3)
	ld %r5, 16(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 624(%r3)
	ld %r4, 632(%r3)
	ld %r5, 24(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 632(%r3)
	ld %r4, 640(%r3)
	ld %r5, 32(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 640(%r3)
	ld %r4, 648(%r3)
	ld %r5, 40(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 648(%r3)
	ld %r4, 656(%r3)
	ld %r5, 48(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 656(%r3)
	ld %r4, 664(%r3)
	ld %r5, 56(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 664(%r3)
	ld %r4, 672(%r3)
	ld %r5, 64(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 672(%r3)
	ld %r4, 680(%r3)
	ld %r5, 72(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 680(%r3)
	ld %r4, 688(%r3)
	ld %r5, 80(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 688(%r3)
	ld %r4, 696(%r3)
	ld %r5, 88(%r6)
	xor %r5, %r5, %r4
	and %r5, %r5, %r10
	xor %r4, %r4, %r5
	std %r4, 696(%r3)
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	li %r4, 800
	li %r5, 512
	li %r6, 608
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 544
	li %r6, 640
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 864
	li %r5, 576
	li %r6, 672
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 896
	li %r5, 512
	li %r6, 544
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 608
	li %r6, 640
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 800
	li %r6, 832
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 896
	li %r5, 896
	li %r6, 928
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 928
	li %r5, 512
	li %r6, 576
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 608
	li %r6, 672
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 960
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 960
	li %r5, 800
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 960
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 960
	li %r5, 544
	li %r6, 576
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 704
	li %r5, 640
	li %r6, 672
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 960
	li %r6, 704
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 832
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 960
	li %r5, 960
	li %r6, 704
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 768
	li %r5, 256
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 288
	li %r6, 864
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 768
	li %r5, 704
	li %r6, 768
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 704
	li %r5, 832
	li %r6, 768
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 768
	li %r5, 832
	li %r6, 768
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 736
	li %r5, 704
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 800
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 832
	li %r5, 832
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 256
	li %r6, 864
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 288
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 832
	li %r5, 832
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 864
	li %r5, 800
	li %r6, 864
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 864
	li %r5, 256
	li %r6, 864
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 928
	li %r5, 928
	li %r6, 864
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 800
	li %r5, 832
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 736
	li %r5, 736
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 800
	li %r5, 960
	li %r6, 928
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 896
	li %r6, 704
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 704
	li %r5, 704
	li %r6, 800
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 800
	li %r5, 896
	li %r6, 832
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 768
	li %r5, 960
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 768
	li %r5, 768
	li %r6, 800
	bl {vg_brainpoolp256r1_add_mod_p}
	ld %r4, 704(%r3)
	std %r4, 512(%r3)
	ld %r4, 712(%r3)
	std %r4, 520(%r3)
	ld %r4, 720(%r3)
	std %r4, 528(%r3)
	ld %r4, 728(%r3)
	std %r4, 536(%r3)
	ld %r4, 736(%r3)
	std %r4, 544(%r3)
	ld %r4, 744(%r3)
	std %r4, 552(%r3)
	ld %r4, 752(%r3)
	std %r4, 560(%r3)
	ld %r4, 760(%r3)
	std %r4, 568(%r3)
	ld %r4, 768(%r3)
	std %r4, 576(%r3)
	ld %r4, 776(%r3)
	std %r4, 584(%r3)
	ld %r4, 784(%r3)
	std %r4, 592(%r3)
	ld %r4, 792(%r3)
	std %r4, 600(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 21b
	ld %r0, 1512(%r3)
	mtlr %r0
	ld %r31, 1504(%r3)
	blr
