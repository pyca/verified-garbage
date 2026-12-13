// The functions of `src/internal/vg_ed25519_verify_store_cached.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_verify_store_cached:
	lwz %r7, 64(%r6)
	stw %r7, 608(%r6)
	lwz %r7, 68(%r6)
	stw %r7, 612(%r6)
	lwz %r7, 72(%r6)
	stw %r7, 616(%r6)
	lwz %r7, 76(%r6)
	stw %r7, 620(%r6)
	lwz %r7, 80(%r6)
	stw %r7, 624(%r6)
	lwz %r7, 84(%r6)
	stw %r7, 628(%r6)
	lwz %r7, 88(%r6)
	stw %r7, 632(%r6)
	lwz %r7, 92(%r6)
	stw %r7, 636(%r6)
	lwz %r7, 96(%r6)
	stw %r7, 640(%r6)
	lwz %r7, 100(%r6)
	stw %r7, 644(%r6)
	lwz %r7, 104(%r6)
	stw %r7, 648(%r6)
	lwz %r7, 108(%r6)
	stw %r7, 652(%r6)
	lwz %r7, 112(%r6)
	stw %r7, 656(%r6)
	lwz %r7, 116(%r6)
	stw %r7, 660(%r6)
	lwz %r7, 120(%r6)
	stw %r7, 664(%r6)
	lwz %r7, 124(%r6)
	stw %r7, 668(%r6)
	lwz %r7, 128(%r6)
	stw %r7, 672(%r6)
	lwz %r7, 132(%r6)
	stw %r7, 676(%r6)
	lwz %r7, 136(%r6)
	stw %r7, 680(%r6)
	lwz %r7, 140(%r6)
	stw %r7, 684(%r6)
	lwz %r7, 144(%r6)
	stw %r7, 688(%r6)
	lwz %r7, 148(%r6)
	stw %r7, 692(%r6)
	lwz %r7, 152(%r6)
	stw %r7, 696(%r6)
	lwz %r7, 156(%r6)
	stw %r7, 700(%r6)
	lwz %r7, 160(%r6)
	stw %r7, 704(%r6)
	lwz %r7, 164(%r6)
	stw %r7, 708(%r6)
	lwz %r7, 168(%r6)
	stw %r7, 712(%r6)
	lwz %r7, 172(%r6)
	stw %r7, 716(%r6)
	lwz %r7, 176(%r6)
	stw %r7, 720(%r6)
	lwz %r7, 180(%r6)
	stw %r7, 724(%r6)
	lwz %r7, 184(%r6)
	stw %r7, 728(%r6)
	lwz %r7, 188(%r6)
	stw %r7, 732(%r6)
	ld %r8, 640(%r6)
	ld %r4, 608(%r6)
	subfc %r8, %r4, %r8
	ld %r9, 648(%r6)
	ld %r4, 616(%r6)
	subfe %r9, %r4, %r9
	ld %r10, 656(%r6)
	ld %r4, 624(%r6)
	subfe %r10, %r4, %r10
	ld %r11, 664(%r6)
	ld %r4, 632(%r6)
	subfe %r11, %r4, %r11
	li %r5, 38
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	subfe %r7, %r7, %r7
	and %r4, %r7, %r5
	li %r7, 0
	subfc %r8, %r4, %r8
	subfe %r9, %r7, %r9
	subfe %r10, %r7, %r10
	subfe %r11, %r7, %r11
	std %r8, 64(%r6)
	std %r9, 72(%r6)
	std %r10, 80(%r6)
	std %r11, 88(%r6)
	ld %r8, 640(%r6)
	ld %r4, 608(%r6)
	addc %r8, %r8, %r4
	ld %r9, 648(%r6)
	ld %r4, 616(%r6)
	adde %r9, %r9, %r4
	ld %r10, 656(%r6)
	ld %r4, 624(%r6)
	adde %r10, %r10, %r4
	ld %r11, 664(%r6)
	ld %r4, 632(%r6)
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	li %r5, 38
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 96(%r6)
	std %r9, 104(%r6)
	std %r10, 112(%r6)
	std %r11, 120(%r6)
	ld %r8, 704(%r6)
	ld %r4, 704(%r6)
	addc %r8, %r8, %r4
	ld %r9, 712(%r6)
	ld %r4, 712(%r6)
	adde %r9, %r9, %r4
	ld %r10, 720(%r6)
	ld %r4, 720(%r6)
	adde %r10, %r10, %r4
	ld %r11, 728(%r6)
	ld %r4, 728(%r6)
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	li %r5, 38
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 128(%r6)
	std %r9, 136(%r6)
	std %r10, 144(%r6)
	std %r11, 152(%r6)
	li %r8, 0
	li %r9, 0
	li %r10, 0
	ld %r4, 128(%r6)
	ld %r5, 576(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 864(%r6)
	li %r8, 0
	ld %r4, 136(%r6)
	ld %r5, 576(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 128(%r6)
	ld %r5, 584(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 872(%r6)
	li %r9, 0
	ld %r4, 144(%r6)
	ld %r5, 576(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 136(%r6)
	ld %r5, 584(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 128(%r6)
	ld %r5, 592(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 880(%r6)
	li %r10, 0
	ld %r4, 152(%r6)
	ld %r5, 576(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 144(%r6)
	ld %r5, 584(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 136(%r6)
	ld %r5, 592(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	ld %r4, 128(%r6)
	ld %r5, 600(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 888(%r6)
	li %r8, 0
	ld %r4, 152(%r6)
	ld %r5, 584(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 144(%r6)
	ld %r5, 592(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	ld %r4, 136(%r6)
	ld %r5, 600(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r7
	adde %r10, %r10, %r4
	addze %r8, %r8
	std %r9, 896(%r6)
	li %r9, 0
	ld %r4, 152(%r6)
	ld %r5, 592(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	ld %r4, 144(%r6)
	ld %r5, 600(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r10, %r10, %r7
	adde %r8, %r8, %r4
	addze %r9, %r9
	std %r10, 904(%r6)
	li %r10, 0
	ld %r4, 152(%r6)
	ld %r5, 600(%r6)
	mulld %r7, %r4, %r5
	mulhdu %r4, %r4, %r5
	addc %r8, %r8, %r7
	adde %r9, %r9, %r4
	addze %r10, %r10
	std %r8, 912(%r6)
	li %r8, 0
	std %r9, 920(%r6)
	li %r9, 0
	li %r5, 38
	ld %r8, 864(%r6)
	ld %r4, 896(%r6)
	mulld %r4, %r4, %r5
	addc %r8, %r8, %r4
	ld %r9, 872(%r6)
	ld %r4, 904(%r6)
	mulld %r4, %r4, %r5
	adde %r9, %r9, %r4
	ld %r10, 880(%r6)
	ld %r4, 912(%r6)
	mulld %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r11, 888(%r6)
	ld %r4, 920(%r6)
	mulld %r4, %r4, %r5
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	ld %r4, 896(%r6)
	mulhdu %r4, %r4, %r5
	addc %r9, %r9, %r4
	ld %r4, 904(%r6)
	mulhdu %r4, %r4, %r5
	adde %r10, %r10, %r4
	ld %r4, 912(%r6)
	mulhdu %r4, %r4, %r5
	adde %r11, %r11, %r4
	ld %r4, 920(%r6)
	mulhdu %r4, %r4, %r5
	adde %r7, %r7, %r4
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 128(%r6)
	std %r9, 136(%r6)
	std %r10, 144(%r6)
	std %r11, 152(%r6)
	ld %r8, 672(%r6)
	ld %r4, 672(%r6)
	addc %r8, %r8, %r4
	ld %r9, 680(%r6)
	ld %r4, 680(%r6)
	adde %r9, %r9, %r4
	ld %r10, 688(%r6)
	ld %r4, 688(%r6)
	adde %r10, %r10, %r4
	ld %r11, 696(%r6)
	ld %r4, 696(%r6)
	adde %r11, %r11, %r4
	li %r7, 0
	addze %r7, %r7
	li %r5, 38
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	mulld %r4, %r7, %r5
	addc %r8, %r8, %r4
	addze %r9, %r9
	addze %r10, %r10
	addze %r11, %r11
	li %r7, 0
	addze %r7, %r7
	std %r8, 160(%r6)
	std %r9, 168(%r6)
	std %r10, 176(%r6)
	std %r11, 184(%r6)
	addi %r14, %r6, 1632
	rldicr %r7, %r16, 7, 56
	add %r14, %r14, %r7
	lwz %r7, 64(%r6)
	stw %r7, 0(%r14)
	lwz %r7, 68(%r6)
	stw %r7, 4(%r14)
	lwz %r7, 72(%r6)
	stw %r7, 8(%r14)
	lwz %r7, 76(%r6)
	stw %r7, 12(%r14)
	lwz %r7, 80(%r6)
	stw %r7, 16(%r14)
	lwz %r7, 84(%r6)
	stw %r7, 20(%r14)
	lwz %r7, 88(%r6)
	stw %r7, 24(%r14)
	lwz %r7, 92(%r6)
	stw %r7, 28(%r14)
	lwz %r7, 96(%r6)
	stw %r7, 32(%r14)
	lwz %r7, 100(%r6)
	stw %r7, 36(%r14)
	lwz %r7, 104(%r6)
	stw %r7, 40(%r14)
	lwz %r7, 108(%r6)
	stw %r7, 44(%r14)
	lwz %r7, 112(%r6)
	stw %r7, 48(%r14)
	lwz %r7, 116(%r6)
	stw %r7, 52(%r14)
	lwz %r7, 120(%r6)
	stw %r7, 56(%r14)
	lwz %r7, 124(%r6)
	stw %r7, 60(%r14)
	lwz %r7, 128(%r6)
	stw %r7, 64(%r14)
	lwz %r7, 132(%r6)
	stw %r7, 68(%r14)
	lwz %r7, 136(%r6)
	stw %r7, 72(%r14)
	lwz %r7, 140(%r6)
	stw %r7, 76(%r14)
	lwz %r7, 144(%r6)
	stw %r7, 80(%r14)
	lwz %r7, 148(%r6)
	stw %r7, 84(%r14)
	lwz %r7, 152(%r6)
	stw %r7, 88(%r14)
	lwz %r7, 156(%r6)
	stw %r7, 92(%r14)
	lwz %r7, 160(%r6)
	stw %r7, 96(%r14)
	lwz %r7, 164(%r6)
	stw %r7, 100(%r14)
	lwz %r7, 168(%r6)
	stw %r7, 104(%r14)
	lwz %r7, 172(%r6)
	stw %r7, 108(%r14)
	lwz %r7, 176(%r6)
	stw %r7, 112(%r14)
	lwz %r7, 180(%r6)
	stw %r7, 116(%r14)
	lwz %r7, 184(%r6)
	stw %r7, 120(%r14)
	lwz %r7, 188(%r6)
	stw %r7, 124(%r14)
	lwz %r7, 608(%r6)
	stw %r7, 64(%r6)
	lwz %r7, 612(%r6)
	stw %r7, 68(%r6)
	lwz %r7, 616(%r6)
	stw %r7, 72(%r6)
	lwz %r7, 620(%r6)
	stw %r7, 76(%r6)
	lwz %r7, 624(%r6)
	stw %r7, 80(%r6)
	lwz %r7, 628(%r6)
	stw %r7, 84(%r6)
	lwz %r7, 632(%r6)
	stw %r7, 88(%r6)
	lwz %r7, 636(%r6)
	stw %r7, 92(%r6)
	lwz %r7, 640(%r6)
	stw %r7, 96(%r6)
	lwz %r7, 644(%r6)
	stw %r7, 100(%r6)
	lwz %r7, 648(%r6)
	stw %r7, 104(%r6)
	lwz %r7, 652(%r6)
	stw %r7, 108(%r6)
	lwz %r7, 656(%r6)
	stw %r7, 112(%r6)
	lwz %r7, 660(%r6)
	stw %r7, 116(%r6)
	lwz %r7, 664(%r6)
	stw %r7, 120(%r6)
	lwz %r7, 668(%r6)
	stw %r7, 124(%r6)
	lwz %r7, 672(%r6)
	stw %r7, 128(%r6)
	lwz %r7, 676(%r6)
	stw %r7, 132(%r6)
	lwz %r7, 680(%r6)
	stw %r7, 136(%r6)
	lwz %r7, 684(%r6)
	stw %r7, 140(%r6)
	lwz %r7, 688(%r6)
	stw %r7, 144(%r6)
	lwz %r7, 692(%r6)
	stw %r7, 148(%r6)
	lwz %r7, 696(%r6)
	stw %r7, 152(%r6)
	lwz %r7, 700(%r6)
	stw %r7, 156(%r6)
	lwz %r7, 704(%r6)
	stw %r7, 160(%r6)
	lwz %r7, 708(%r6)
	stw %r7, 164(%r6)
	lwz %r7, 712(%r6)
	stw %r7, 168(%r6)
	lwz %r7, 716(%r6)
	stw %r7, 172(%r6)
	lwz %r7, 720(%r6)
	stw %r7, 176(%r6)
	lwz %r7, 724(%r6)
	stw %r7, 180(%r6)
	lwz %r7, 728(%r6)
	stw %r7, 184(%r6)
	lwz %r7, 732(%r6)
	stw %r7, 188(%r6)
	blr
