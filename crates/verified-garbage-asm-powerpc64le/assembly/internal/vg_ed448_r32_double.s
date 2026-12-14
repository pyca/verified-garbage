// The functions of `src/internal/vg_ed448_r32_double.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r32_double:
	mflr %r12
	ld %r7, 56(%r6)
	ld %r8, 0(%r6)
	addc %r7, %r7, %r8
	std %r7, 280(%r6)
	ld %r7, 64(%r6)
	ld %r8, 8(%r6)
	adde %r7, %r7, %r8
	std %r7, 288(%r6)
	ld %r7, 72(%r6)
	ld %r8, 16(%r6)
	adde %r7, %r7, %r8
	std %r7, 296(%r6)
	ld %r7, 80(%r6)
	ld %r8, 24(%r6)
	adde %r7, %r7, %r8
	std %r7, 304(%r6)
	ld %r7, 88(%r6)
	ld %r8, 32(%r6)
	adde %r7, %r7, %r8
	std %r7, 312(%r6)
	ld %r7, 96(%r6)
	ld %r8, 40(%r6)
	adde %r7, %r7, %r8
	std %r7, 320(%r6)
	ld %r7, 104(%r6)
	ld %r8, 48(%r6)
	adde %r7, %r7, %r8
	std %r7, 328(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 280(%r6)
	addc %r7, %r7, %r4
	std %r7, 280(%r6)
	ld %r7, 288(%r6)
	adde %r7, %r7, %r8
	std %r7, 288(%r6)
	ld %r7, 296(%r6)
	adde %r7, %r7, %r8
	std %r7, 296(%r6)
	ld %r7, 304(%r6)
	adde %r7, %r7, %r5
	std %r7, 304(%r6)
	ld %r7, 312(%r6)
	adde %r7, %r7, %r8
	std %r7, 312(%r6)
	ld %r7, 320(%r6)
	adde %r7, %r7, %r8
	std %r7, 320(%r6)
	ld %r7, 328(%r6)
	adde %r7, %r7, %r8
	std %r7, 328(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 280(%r6)
	addc %r7, %r7, %r4
	std %r7, 280(%r6)
	ld %r7, 288(%r6)
	adde %r7, %r7, %r8
	std %r7, 288(%r6)
	ld %r7, 296(%r6)
	adde %r7, %r7, %r8
	std %r7, 296(%r6)
	ld %r7, 304(%r6)
	adde %r7, %r7, %r5
	std %r7, 304(%r6)
	ld %r7, 312(%r6)
	adde %r7, %r7, %r8
	std %r7, 312(%r6)
	ld %r7, 320(%r6)
	adde %r7, %r7, %r8
	std %r7, 320(%r6)
	ld %r7, 328(%r6)
	adde %r7, %r7, %r8
	std %r7, 328(%r6)
	ld %r15, 280(%r6)
	ld %r16, 288(%r6)
	ld %r17, 296(%r6)
	ld %r18, 304(%r6)
	ld %r19, 312(%r6)
	ld %r20, 320(%r6)
	ld %r21, 328(%r6)
	ld %r22, 280(%r6)
	ld %r23, 288(%r6)
	ld %r24, 296(%r6)
	ld %r25, 304(%r6)
	ld %r26, 312(%r6)
	ld %r27, 320(%r6)
	ld %r28, 328(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 280(%r6)
	std %r8, 288(%r6)
	std %r9, 296(%r6)
	std %r10, 304(%r6)
	std %r11, 312(%r6)
	std %r29, 320(%r6)
	std %r30, 328(%r6)
	ld %r15, 56(%r6)
	ld %r16, 64(%r6)
	ld %r17, 72(%r6)
	ld %r18, 80(%r6)
	ld %r19, 88(%r6)
	ld %r20, 96(%r6)
	ld %r21, 104(%r6)
	ld %r22, 56(%r6)
	ld %r23, 64(%r6)
	ld %r24, 72(%r6)
	ld %r25, 80(%r6)
	ld %r26, 88(%r6)
	ld %r27, 96(%r6)
	ld %r28, 104(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 392(%r6)
	std %r8, 400(%r6)
	std %r9, 408(%r6)
	std %r10, 416(%r6)
	std %r11, 424(%r6)
	std %r29, 432(%r6)
	std %r30, 440(%r6)
	ld %r15, 0(%r6)
	ld %r16, 8(%r6)
	ld %r17, 16(%r6)
	ld %r18, 24(%r6)
	ld %r19, 32(%r6)
	ld %r20, 40(%r6)
	ld %r21, 48(%r6)
	ld %r22, 0(%r6)
	ld %r23, 8(%r6)
	ld %r24, 16(%r6)
	ld %r25, 24(%r6)
	ld %r26, 32(%r6)
	ld %r27, 40(%r6)
	ld %r28, 48(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 448(%r6)
	std %r8, 456(%r6)
	std %r9, 464(%r6)
	std %r10, 472(%r6)
	std %r11, 480(%r6)
	std %r29, 488(%r6)
	std %r30, 496(%r6)
	ld %r7, 392(%r6)
	ld %r8, 448(%r6)
	addc %r7, %r7, %r8
	std %r7, 504(%r6)
	ld %r7, 400(%r6)
	ld %r8, 456(%r6)
	adde %r7, %r7, %r8
	std %r7, 512(%r6)
	ld %r7, 408(%r6)
	ld %r8, 464(%r6)
	adde %r7, %r7, %r8
	std %r7, 520(%r6)
	ld %r7, 416(%r6)
	ld %r8, 472(%r6)
	adde %r7, %r7, %r8
	std %r7, 528(%r6)
	ld %r7, 424(%r6)
	ld %r8, 480(%r6)
	adde %r7, %r7, %r8
	std %r7, 536(%r6)
	ld %r7, 432(%r6)
	ld %r8, 488(%r6)
	adde %r7, %r7, %r8
	std %r7, 544(%r6)
	ld %r7, 440(%r6)
	ld %r8, 496(%r6)
	adde %r7, %r7, %r8
	std %r7, 552(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 504(%r6)
	addc %r7, %r7, %r4
	std %r7, 504(%r6)
	ld %r7, 512(%r6)
	adde %r7, %r7, %r8
	std %r7, 512(%r6)
	ld %r7, 520(%r6)
	adde %r7, %r7, %r8
	std %r7, 520(%r6)
	ld %r7, 528(%r6)
	adde %r7, %r7, %r5
	std %r7, 528(%r6)
	ld %r7, 536(%r6)
	adde %r7, %r7, %r8
	std %r7, 536(%r6)
	ld %r7, 544(%r6)
	adde %r7, %r7, %r8
	std %r7, 544(%r6)
	ld %r7, 552(%r6)
	adde %r7, %r7, %r8
	std %r7, 552(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 504(%r6)
	addc %r7, %r7, %r4
	std %r7, 504(%r6)
	ld %r7, 512(%r6)
	adde %r7, %r7, %r8
	std %r7, 512(%r6)
	ld %r7, 520(%r6)
	adde %r7, %r7, %r8
	std %r7, 520(%r6)
	ld %r7, 528(%r6)
	adde %r7, %r7, %r5
	std %r7, 528(%r6)
	ld %r7, 536(%r6)
	adde %r7, %r7, %r8
	std %r7, 536(%r6)
	ld %r7, 544(%r6)
	adde %r7, %r7, %r8
	std %r7, 544(%r6)
	ld %r7, 552(%r6)
	adde %r7, %r7, %r8
	std %r7, 552(%r6)
	ld %r15, 112(%r6)
	ld %r16, 120(%r6)
	ld %r17, 128(%r6)
	ld %r18, 136(%r6)
	ld %r19, 144(%r6)
	ld %r20, 152(%r6)
	ld %r21, 160(%r6)
	ld %r22, 112(%r6)
	ld %r23, 120(%r6)
	ld %r24, 128(%r6)
	ld %r25, 136(%r6)
	ld %r26, 144(%r6)
	ld %r27, 152(%r6)
	ld %r28, 160(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 560(%r6)
	std %r8, 568(%r6)
	std %r9, 576(%r6)
	std %r10, 584(%r6)
	std %r11, 592(%r6)
	std %r29, 600(%r6)
	std %r30, 608(%r6)
	ld %r7, 560(%r6)
	ld %r8, 560(%r6)
	addc %r7, %r7, %r8
	std %r7, 616(%r6)
	ld %r7, 568(%r6)
	ld %r8, 568(%r6)
	adde %r7, %r7, %r8
	std %r7, 624(%r6)
	ld %r7, 576(%r6)
	ld %r8, 576(%r6)
	adde %r7, %r7, %r8
	std %r7, 632(%r6)
	ld %r7, 584(%r6)
	ld %r8, 584(%r6)
	adde %r7, %r7, %r8
	std %r7, 640(%r6)
	ld %r7, 592(%r6)
	ld %r8, 592(%r6)
	adde %r7, %r7, %r8
	std %r7, 648(%r6)
	ld %r7, 600(%r6)
	ld %r8, 600(%r6)
	adde %r7, %r7, %r8
	std %r7, 656(%r6)
	ld %r7, 608(%r6)
	ld %r8, 608(%r6)
	adde %r7, %r7, %r8
	std %r7, 664(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 616(%r6)
	addc %r7, %r7, %r4
	std %r7, 616(%r6)
	ld %r7, 624(%r6)
	adde %r7, %r7, %r8
	std %r7, 624(%r6)
	ld %r7, 632(%r6)
	adde %r7, %r7, %r8
	std %r7, 632(%r6)
	ld %r7, 640(%r6)
	adde %r7, %r7, %r5
	std %r7, 640(%r6)
	ld %r7, 648(%r6)
	adde %r7, %r7, %r8
	std %r7, 648(%r6)
	ld %r7, 656(%r6)
	adde %r7, %r7, %r8
	std %r7, 656(%r6)
	ld %r7, 664(%r6)
	adde %r7, %r7, %r8
	std %r7, 664(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 616(%r6)
	addc %r7, %r7, %r4
	std %r7, 616(%r6)
	ld %r7, 624(%r6)
	adde %r7, %r7, %r8
	std %r7, 624(%r6)
	ld %r7, 632(%r6)
	adde %r7, %r7, %r8
	std %r7, 632(%r6)
	ld %r7, 640(%r6)
	adde %r7, %r7, %r5
	std %r7, 640(%r6)
	ld %r7, 648(%r6)
	adde %r7, %r7, %r8
	std %r7, 648(%r6)
	ld %r7, 656(%r6)
	adde %r7, %r7, %r8
	std %r7, 656(%r6)
	ld %r7, 664(%r6)
	adde %r7, %r7, %r8
	std %r7, 664(%r6)
	ld %r7, 504(%r6)
	ld %r8, 616(%r6)
	subfc %r7, %r8, %r7
	std %r7, 616(%r6)
	ld %r7, 512(%r6)
	ld %r8, 624(%r6)
	subfe %r7, %r8, %r7
	std %r7, 624(%r6)
	ld %r7, 520(%r6)
	ld %r8, 632(%r6)
	subfe %r7, %r8, %r7
	std %r7, 632(%r6)
	ld %r7, 528(%r6)
	ld %r8, 640(%r6)
	subfe %r7, %r8, %r7
	std %r7, 640(%r6)
	ld %r7, 536(%r6)
	ld %r8, 648(%r6)
	subfe %r7, %r8, %r7
	std %r7, 648(%r6)
	ld %r7, 544(%r6)
	ld %r8, 656(%r6)
	subfe %r7, %r8, %r7
	std %r7, 656(%r6)
	ld %r7, 552(%r6)
	ld %r8, 664(%r6)
	subfe %r7, %r8, %r7
	std %r7, 664(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 616(%r6)
	subfc %r7, %r4, %r7
	std %r7, 616(%r6)
	ld %r7, 624(%r6)
	subfe %r7, %r8, %r7
	std %r7, 624(%r6)
	ld %r7, 632(%r6)
	subfe %r7, %r8, %r7
	std %r7, 632(%r6)
	ld %r7, 640(%r6)
	subfe %r7, %r5, %r7
	std %r7, 640(%r6)
	ld %r7, 648(%r6)
	subfe %r7, %r8, %r7
	std %r7, 648(%r6)
	ld %r7, 656(%r6)
	subfe %r7, %r8, %r7
	std %r7, 656(%r6)
	ld %r7, 664(%r6)
	subfe %r7, %r8, %r7
	std %r7, 664(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 616(%r6)
	subfc %r7, %r4, %r7
	std %r7, 616(%r6)
	ld %r7, 624(%r6)
	subfe %r7, %r8, %r7
	std %r7, 624(%r6)
	ld %r7, 632(%r6)
	subfe %r7, %r8, %r7
	std %r7, 632(%r6)
	ld %r7, 640(%r6)
	subfe %r7, %r5, %r7
	std %r7, 640(%r6)
	ld %r7, 648(%r6)
	subfe %r7, %r8, %r7
	std %r7, 648(%r6)
	ld %r7, 656(%r6)
	subfe %r7, %r8, %r7
	std %r7, 656(%r6)
	ld %r7, 664(%r6)
	subfe %r7, %r8, %r7
	std %r7, 664(%r6)
	ld %r7, 280(%r6)
	ld %r8, 504(%r6)
	subfc %r7, %r8, %r7
	std %r7, 672(%r6)
	ld %r7, 288(%r6)
	ld %r8, 512(%r6)
	subfe %r7, %r8, %r7
	std %r7, 680(%r6)
	ld %r7, 296(%r6)
	ld %r8, 520(%r6)
	subfe %r7, %r8, %r7
	std %r7, 688(%r6)
	ld %r7, 304(%r6)
	ld %r8, 528(%r6)
	subfe %r7, %r8, %r7
	std %r7, 696(%r6)
	ld %r7, 312(%r6)
	ld %r8, 536(%r6)
	subfe %r7, %r8, %r7
	std %r7, 704(%r6)
	ld %r7, 320(%r6)
	ld %r8, 544(%r6)
	subfe %r7, %r8, %r7
	std %r7, 712(%r6)
	ld %r7, 328(%r6)
	ld %r8, 552(%r6)
	subfe %r7, %r8, %r7
	std %r7, 720(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 672(%r6)
	subfc %r7, %r4, %r7
	std %r7, 672(%r6)
	ld %r7, 680(%r6)
	subfe %r7, %r8, %r7
	std %r7, 680(%r6)
	ld %r7, 688(%r6)
	subfe %r7, %r8, %r7
	std %r7, 688(%r6)
	ld %r7, 696(%r6)
	subfe %r7, %r5, %r7
	std %r7, 696(%r6)
	ld %r7, 704(%r6)
	subfe %r7, %r8, %r7
	std %r7, 704(%r6)
	ld %r7, 712(%r6)
	subfe %r7, %r8, %r7
	std %r7, 712(%r6)
	ld %r7, 720(%r6)
	subfe %r7, %r8, %r7
	std %r7, 720(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 672(%r6)
	subfc %r7, %r4, %r7
	std %r7, 672(%r6)
	ld %r7, 680(%r6)
	subfe %r7, %r8, %r7
	std %r7, 680(%r6)
	ld %r7, 688(%r6)
	subfe %r7, %r8, %r7
	std %r7, 688(%r6)
	ld %r7, 696(%r6)
	subfe %r7, %r5, %r7
	std %r7, 696(%r6)
	ld %r7, 704(%r6)
	subfe %r7, %r8, %r7
	std %r7, 704(%r6)
	ld %r7, 712(%r6)
	subfe %r7, %r8, %r7
	std %r7, 712(%r6)
	ld %r7, 720(%r6)
	subfe %r7, %r8, %r7
	std %r7, 720(%r6)
	ld %r15, 672(%r6)
	ld %r16, 680(%r6)
	ld %r17, 688(%r6)
	ld %r18, 696(%r6)
	ld %r19, 704(%r6)
	ld %r20, 712(%r6)
	ld %r21, 720(%r6)
	ld %r22, 616(%r6)
	ld %r23, 624(%r6)
	ld %r24, 632(%r6)
	ld %r25, 640(%r6)
	ld %r26, 648(%r6)
	ld %r27, 656(%r6)
	ld %r28, 664(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 56(%r6)
	std %r8, 64(%r6)
	std %r9, 72(%r6)
	std %r10, 80(%r6)
	std %r11, 88(%r6)
	std %r29, 96(%r6)
	std %r30, 104(%r6)
	ld %r7, 392(%r6)
	ld %r8, 448(%r6)
	subfc %r7, %r8, %r7
	std %r7, 728(%r6)
	ld %r7, 400(%r6)
	ld %r8, 456(%r6)
	subfe %r7, %r8, %r7
	std %r7, 736(%r6)
	ld %r7, 408(%r6)
	ld %r8, 464(%r6)
	subfe %r7, %r8, %r7
	std %r7, 744(%r6)
	ld %r7, 416(%r6)
	ld %r8, 472(%r6)
	subfe %r7, %r8, %r7
	std %r7, 752(%r6)
	ld %r7, 424(%r6)
	ld %r8, 480(%r6)
	subfe %r7, %r8, %r7
	std %r7, 760(%r6)
	ld %r7, 432(%r6)
	ld %r8, 488(%r6)
	subfe %r7, %r8, %r7
	std %r7, 768(%r6)
	ld %r7, 440(%r6)
	ld %r8, 496(%r6)
	subfe %r7, %r8, %r7
	std %r7, 776(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 728(%r6)
	subfc %r7, %r4, %r7
	std %r7, 728(%r6)
	ld %r7, 736(%r6)
	subfe %r7, %r8, %r7
	std %r7, 736(%r6)
	ld %r7, 744(%r6)
	subfe %r7, %r8, %r7
	std %r7, 744(%r6)
	ld %r7, 752(%r6)
	subfe %r7, %r5, %r7
	std %r7, 752(%r6)
	ld %r7, 760(%r6)
	subfe %r7, %r8, %r7
	std %r7, 760(%r6)
	ld %r7, 768(%r6)
	subfe %r7, %r8, %r7
	std %r7, 768(%r6)
	ld %r7, 776(%r6)
	subfe %r7, %r8, %r7
	std %r7, 776(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 728(%r6)
	subfc %r7, %r4, %r7
	std %r7, 728(%r6)
	ld %r7, 736(%r6)
	subfe %r7, %r8, %r7
	std %r7, 736(%r6)
	ld %r7, 744(%r6)
	subfe %r7, %r8, %r7
	std %r7, 744(%r6)
	ld %r7, 752(%r6)
	subfe %r7, %r5, %r7
	std %r7, 752(%r6)
	ld %r7, 760(%r6)
	subfe %r7, %r8, %r7
	std %r7, 760(%r6)
	ld %r7, 768(%r6)
	subfe %r7, %r8, %r7
	std %r7, 768(%r6)
	ld %r7, 776(%r6)
	subfe %r7, %r8, %r7
	std %r7, 776(%r6)
	ld %r15, 504(%r6)
	ld %r16, 512(%r6)
	ld %r17, 520(%r6)
	ld %r18, 528(%r6)
	ld %r19, 536(%r6)
	ld %r20, 544(%r6)
	ld %r21, 552(%r6)
	ld %r22, 728(%r6)
	ld %r23, 736(%r6)
	ld %r24, 744(%r6)
	ld %r25, 752(%r6)
	ld %r26, 760(%r6)
	ld %r27, 768(%r6)
	ld %r28, 776(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 0(%r6)
	std %r8, 8(%r6)
	std %r9, 16(%r6)
	std %r10, 24(%r6)
	std %r11, 32(%r6)
	std %r29, 40(%r6)
	std %r30, 48(%r6)
	ld %r15, 504(%r6)
	ld %r16, 512(%r6)
	ld %r17, 520(%r6)
	ld %r18, 528(%r6)
	ld %r19, 536(%r6)
	ld %r20, 544(%r6)
	ld %r21, 552(%r6)
	ld %r22, 616(%r6)
	ld %r23, 624(%r6)
	ld %r24, 632(%r6)
	ld %r25, 640(%r6)
	ld %r26, 648(%r6)
	ld %r27, 656(%r6)
	ld %r28, 664(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 112(%r6)
	std %r8, 120(%r6)
	std %r9, 128(%r6)
	std %r10, 136(%r6)
	std %r11, 144(%r6)
	std %r29, 152(%r6)
	std %r30, 160(%r6)
	mtlr %r12
	blr
