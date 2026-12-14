// The functions of `src/internal/vg_ed448_r32_add.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_r32_add:
	mflr %r12
	ld %r15, 112(%r6)
	ld %r16, 120(%r6)
	ld %r17, 128(%r6)
	ld %r18, 136(%r6)
	ld %r19, 144(%r6)
	ld %r20, 152(%r6)
	ld %r21, 160(%r6)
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
	std %r7, 560(%r6)
	std %r8, 568(%r6)
	std %r9, 576(%r6)
	std %r10, 584(%r6)
	std %r11, 592(%r6)
	std %r29, 600(%r6)
	std %r30, 608(%r6)
	ld %r15, 560(%r6)
	ld %r16, 568(%r6)
	ld %r17, 576(%r6)
	ld %r18, 584(%r6)
	ld %r19, 592(%r6)
	ld %r20, 600(%r6)
	ld %r21, 608(%r6)
	ld %r22, 560(%r6)
	ld %r23, 568(%r6)
	ld %r24, 576(%r6)
	ld %r25, 584(%r6)
	ld %r26, 592(%r6)
	ld %r27, 600(%r6)
	ld %r28, 608(%r6)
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
	ld %r15, 56(%r6)
	ld %r16, 64(%r6)
	ld %r17, 72(%r6)
	ld %r18, 80(%r6)
	ld %r19, 88(%r6)
	ld %r20, 96(%r6)
	ld %r21, 104(%r6)
	ld %r22, 168(%r6)
	ld %r23, 176(%r6)
	ld %r24, 184(%r6)
	ld %r25, 192(%r6)
	ld %r26, 200(%r6)
	ld %r27, 208(%r6)
	ld %r28, 216(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 616(%r6)
	std %r8, 624(%r6)
	std %r9, 632(%r6)
	std %r10, 640(%r6)
	std %r11, 648(%r6)
	std %r29, 656(%r6)
	std %r30, 664(%r6)
	ld %r15, 0(%r6)
	ld %r16, 8(%r6)
	ld %r17, 16(%r6)
	ld %r18, 24(%r6)
	ld %r19, 32(%r6)
	ld %r20, 40(%r6)
	ld %r21, 48(%r6)
	ld %r22, 224(%r6)
	ld %r23, 232(%r6)
	ld %r24, 240(%r6)
	ld %r25, 248(%r6)
	ld %r26, 256(%r6)
	ld %r27, 264(%r6)
	ld %r28, 272(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 672(%r6)
	std %r8, 680(%r6)
	std %r9, 688(%r6)
	std %r10, 696(%r6)
	std %r11, 704(%r6)
	std %r29, 712(%r6)
	std %r30, 720(%r6)
	ld %r15, 336(%r6)
	ld %r16, 344(%r6)
	ld %r17, 352(%r6)
	ld %r18, 360(%r6)
	ld %r19, 368(%r6)
	ld %r20, 376(%r6)
	ld %r21, 384(%r6)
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
	std %r7, 504(%r6)
	std %r8, 512(%r6)
	std %r9, 520(%r6)
	std %r10, 528(%r6)
	std %r11, 536(%r6)
	std %r29, 544(%r6)
	std %r30, 552(%r6)
	ld %r15, 504(%r6)
	ld %r16, 512(%r6)
	ld %r17, 520(%r6)
	ld %r18, 528(%r6)
	ld %r19, 536(%r6)
	ld %r20, 544(%r6)
	ld %r21, 552(%r6)
	ld %r22, 672(%r6)
	ld %r23, 680(%r6)
	ld %r24, 688(%r6)
	ld %r25, 696(%r6)
	ld %r26, 704(%r6)
	ld %r27, 712(%r6)
	ld %r28, 720(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 504(%r6)
	std %r8, 512(%r6)
	std %r9, 520(%r6)
	std %r10, 528(%r6)
	std %r11, 536(%r6)
	std %r29, 544(%r6)
	std %r30, 552(%r6)
	ld %r7, 448(%r6)
	ld %r8, 504(%r6)
	subfc %r7, %r8, %r7
	std %r7, 728(%r6)
	ld %r7, 456(%r6)
	ld %r8, 512(%r6)
	subfe %r7, %r8, %r7
	std %r7, 736(%r6)
	ld %r7, 464(%r6)
	ld %r8, 520(%r6)
	subfe %r7, %r8, %r7
	std %r7, 744(%r6)
	ld %r7, 472(%r6)
	ld %r8, 528(%r6)
	subfe %r7, %r8, %r7
	std %r7, 752(%r6)
	ld %r7, 480(%r6)
	ld %r8, 536(%r6)
	subfe %r7, %r8, %r7
	std %r7, 760(%r6)
	ld %r7, 488(%r6)
	ld %r8, 544(%r6)
	subfe %r7, %r8, %r7
	std %r7, 768(%r6)
	ld %r7, 496(%r6)
	ld %r8, 552(%r6)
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
	ld %r7, 448(%r6)
	ld %r8, 504(%r6)
	addc %r7, %r7, %r8
	std %r7, 784(%r6)
	ld %r7, 456(%r6)
	ld %r8, 512(%r6)
	adde %r7, %r7, %r8
	std %r7, 792(%r6)
	ld %r7, 464(%r6)
	ld %r8, 520(%r6)
	adde %r7, %r7, %r8
	std %r7, 800(%r6)
	ld %r7, 472(%r6)
	ld %r8, 528(%r6)
	adde %r7, %r7, %r8
	std %r7, 808(%r6)
	ld %r7, 480(%r6)
	ld %r8, 536(%r6)
	adde %r7, %r7, %r8
	std %r7, 816(%r6)
	ld %r7, 488(%r6)
	ld %r8, 544(%r6)
	adde %r7, %r7, %r8
	std %r7, 824(%r6)
	ld %r7, 496(%r6)
	ld %r8, 552(%r6)
	adde %r7, %r7, %r8
	std %r7, 832(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 784(%r6)
	addc %r7, %r7, %r4
	std %r7, 784(%r6)
	ld %r7, 792(%r6)
	adde %r7, %r7, %r8
	std %r7, 792(%r6)
	ld %r7, 800(%r6)
	adde %r7, %r7, %r8
	std %r7, 800(%r6)
	ld %r7, 808(%r6)
	adde %r7, %r7, %r5
	std %r7, 808(%r6)
	ld %r7, 816(%r6)
	adde %r7, %r7, %r8
	std %r7, 816(%r6)
	ld %r7, 824(%r6)
	adde %r7, %r7, %r8
	std %r7, 824(%r6)
	ld %r7, 832(%r6)
	adde %r7, %r7, %r8
	std %r7, 832(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 784(%r6)
	addc %r7, %r7, %r4
	std %r7, 784(%r6)
	ld %r7, 792(%r6)
	adde %r7, %r7, %r8
	std %r7, 792(%r6)
	ld %r7, 800(%r6)
	adde %r7, %r7, %r8
	std %r7, 800(%r6)
	ld %r7, 808(%r6)
	adde %r7, %r7, %r5
	std %r7, 808(%r6)
	ld %r7, 816(%r6)
	adde %r7, %r7, %r8
	std %r7, 816(%r6)
	ld %r7, 824(%r6)
	adde %r7, %r7, %r8
	std %r7, 824(%r6)
	ld %r7, 832(%r6)
	adde %r7, %r7, %r8
	std %r7, 832(%r6)
	ld %r7, 56(%r6)
	ld %r8, 0(%r6)
	addc %r7, %r7, %r8
	std %r7, 840(%r6)
	ld %r7, 64(%r6)
	ld %r8, 8(%r6)
	adde %r7, %r7, %r8
	std %r7, 848(%r6)
	ld %r7, 72(%r6)
	ld %r8, 16(%r6)
	adde %r7, %r7, %r8
	std %r7, 856(%r6)
	ld %r7, 80(%r6)
	ld %r8, 24(%r6)
	adde %r7, %r7, %r8
	std %r7, 864(%r6)
	ld %r7, 88(%r6)
	ld %r8, 32(%r6)
	adde %r7, %r7, %r8
	std %r7, 872(%r6)
	ld %r7, 96(%r6)
	ld %r8, 40(%r6)
	adde %r7, %r7, %r8
	std %r7, 880(%r6)
	ld %r7, 104(%r6)
	ld %r8, 48(%r6)
	adde %r7, %r7, %r8
	std %r7, 888(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 840(%r6)
	addc %r7, %r7, %r4
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	adde %r7, %r7, %r8
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	adde %r7, %r7, %r8
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	adde %r7, %r7, %r5
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	adde %r7, %r7, %r8
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	adde %r7, %r7, %r8
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	adde %r7, %r7, %r8
	std %r7, 888(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 840(%r6)
	addc %r7, %r7, %r4
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	adde %r7, %r7, %r8
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	adde %r7, %r7, %r8
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	adde %r7, %r7, %r5
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	adde %r7, %r7, %r8
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	adde %r7, %r7, %r8
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	adde %r7, %r7, %r8
	std %r7, 888(%r6)
	ld %r7, 168(%r6)
	ld %r8, 224(%r6)
	addc %r7, %r7, %r8
	std %r7, 392(%r6)
	ld %r7, 176(%r6)
	ld %r8, 232(%r6)
	adde %r7, %r7, %r8
	std %r7, 400(%r6)
	ld %r7, 184(%r6)
	ld %r8, 240(%r6)
	adde %r7, %r7, %r8
	std %r7, 408(%r6)
	ld %r7, 192(%r6)
	ld %r8, 248(%r6)
	adde %r7, %r7, %r8
	std %r7, 416(%r6)
	ld %r7, 200(%r6)
	ld %r8, 256(%r6)
	adde %r7, %r7, %r8
	std %r7, 424(%r6)
	ld %r7, 208(%r6)
	ld %r8, 264(%r6)
	adde %r7, %r7, %r8
	std %r7, 432(%r6)
	ld %r7, 216(%r6)
	ld %r8, 272(%r6)
	adde %r7, %r7, %r8
	std %r7, 440(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 392(%r6)
	addc %r7, %r7, %r4
	std %r7, 392(%r6)
	ld %r7, 400(%r6)
	adde %r7, %r7, %r8
	std %r7, 400(%r6)
	ld %r7, 408(%r6)
	adde %r7, %r7, %r8
	std %r7, 408(%r6)
	ld %r7, 416(%r6)
	adde %r7, %r7, %r5
	std %r7, 416(%r6)
	ld %r7, 424(%r6)
	adde %r7, %r7, %r8
	std %r7, 424(%r6)
	ld %r7, 432(%r6)
	adde %r7, %r7, %r8
	std %r7, 432(%r6)
	ld %r7, 440(%r6)
	adde %r7, %r7, %r8
	std %r7, 440(%r6)
	li %r4, 0
	addze %r4, %r4
	rldicr %r5, %r4, 32, 31
	li %r8, 0
	ld %r7, 392(%r6)
	addc %r7, %r7, %r4
	std %r7, 392(%r6)
	ld %r7, 400(%r6)
	adde %r7, %r7, %r8
	std %r7, 400(%r6)
	ld %r7, 408(%r6)
	adde %r7, %r7, %r8
	std %r7, 408(%r6)
	ld %r7, 416(%r6)
	adde %r7, %r7, %r5
	std %r7, 416(%r6)
	ld %r7, 424(%r6)
	adde %r7, %r7, %r8
	std %r7, 424(%r6)
	ld %r7, 432(%r6)
	adde %r7, %r7, %r8
	std %r7, 432(%r6)
	ld %r7, 440(%r6)
	adde %r7, %r7, %r8
	std %r7, 440(%r6)
	ld %r15, 840(%r6)
	ld %r16, 848(%r6)
	ld %r17, 856(%r6)
	ld %r18, 864(%r6)
	ld %r19, 872(%r6)
	ld %r20, 880(%r6)
	ld %r21, 888(%r6)
	ld %r22, 392(%r6)
	ld %r23, 400(%r6)
	ld %r24, 408(%r6)
	ld %r25, 416(%r6)
	ld %r26, 424(%r6)
	ld %r27, 432(%r6)
	ld %r28, 440(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 840(%r6)
	std %r8, 848(%r6)
	std %r9, 856(%r6)
	std %r10, 864(%r6)
	std %r11, 872(%r6)
	std %r29, 880(%r6)
	std %r30, 888(%r6)
	ld %r15, 560(%r6)
	ld %r16, 568(%r6)
	ld %r17, 576(%r6)
	ld %r18, 584(%r6)
	ld %r19, 592(%r6)
	ld %r20, 600(%r6)
	ld %r21, 608(%r6)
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
	std %r7, 392(%r6)
	std %r8, 400(%r6)
	std %r9, 408(%r6)
	std %r10, 416(%r6)
	std %r11, 424(%r6)
	std %r29, 432(%r6)
	std %r30, 440(%r6)
	ld %r7, 840(%r6)
	ld %r8, 616(%r6)
	subfc %r7, %r8, %r7
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	ld %r8, 624(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	ld %r8, 632(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	ld %r8, 640(%r6)
	subfe %r7, %r8, %r7
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	ld %r8, 648(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	ld %r8, 656(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	ld %r8, 664(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 840(%r6)
	subfc %r7, %r4, %r7
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	subfe %r7, %r5, %r7
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 840(%r6)
	subfc %r7, %r4, %r7
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	subfe %r7, %r5, %r7
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	ld %r7, 840(%r6)
	ld %r8, 672(%r6)
	subfc %r7, %r8, %r7
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	ld %r8, 680(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	ld %r8, 688(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	ld %r8, 696(%r6)
	subfe %r7, %r8, %r7
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	ld %r8, 704(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	ld %r8, 712(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	ld %r8, 720(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 840(%r6)
	subfc %r7, %r4, %r7
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	subfe %r7, %r5, %r7
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 840(%r6)
	subfc %r7, %r4, %r7
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	subfe %r7, %r5, %r7
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	ld %r15, 392(%r6)
	ld %r16, 400(%r6)
	ld %r17, 408(%r6)
	ld %r18, 416(%r6)
	ld %r19, 424(%r6)
	ld %r20, 432(%r6)
	ld %r21, 440(%r6)
	ld %r22, 840(%r6)
	ld %r23, 848(%r6)
	ld %r24, 856(%r6)
	ld %r25, 864(%r6)
	ld %r26, 872(%r6)
	ld %r27, 880(%r6)
	ld %r28, 888(%r6)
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
	ld %r15, 560(%r6)
	ld %r16, 568(%r6)
	ld %r17, 576(%r6)
	ld %r18, 584(%r6)
	ld %r19, 592(%r6)
	ld %r20, 600(%r6)
	ld %r21, 608(%r6)
	ld %r22, 784(%r6)
	ld %r23, 792(%r6)
	ld %r24, 800(%r6)
	ld %r25, 808(%r6)
	ld %r26, 816(%r6)
	ld %r27, 824(%r6)
	ld %r28, 832(%r6)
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
	ld %r7, 672(%r6)
	ld %r8, 616(%r6)
	subfc %r7, %r8, %r7
	std %r7, 840(%r6)
	ld %r7, 680(%r6)
	ld %r8, 624(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 688(%r6)
	ld %r8, 632(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 696(%r6)
	ld %r8, 640(%r6)
	subfe %r7, %r8, %r7
	std %r7, 864(%r6)
	ld %r7, 704(%r6)
	ld %r8, 648(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 712(%r6)
	ld %r8, 656(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 720(%r6)
	ld %r8, 664(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 840(%r6)
	subfc %r7, %r4, %r7
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	subfe %r7, %r5, %r7
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	li %r8, 0
	subfe %r4, %r8, %r8
	subf %r4, %r4, %r8
	rldicr %r5, %r4, 32, 31
	ld %r7, 840(%r6)
	subfc %r7, %r4, %r7
	std %r7, 840(%r6)
	ld %r7, 848(%r6)
	subfe %r7, %r8, %r7
	std %r7, 848(%r6)
	ld %r7, 856(%r6)
	subfe %r7, %r8, %r7
	std %r7, 856(%r6)
	ld %r7, 864(%r6)
	subfe %r7, %r5, %r7
	std %r7, 864(%r6)
	ld %r7, 872(%r6)
	subfe %r7, %r8, %r7
	std %r7, 872(%r6)
	ld %r7, 880(%r6)
	subfe %r7, %r8, %r7
	std %r7, 880(%r6)
	ld %r7, 888(%r6)
	subfe %r7, %r8, %r7
	std %r7, 888(%r6)
	ld %r15, 448(%r6)
	ld %r16, 456(%r6)
	ld %r17, 464(%r6)
	ld %r18, 472(%r6)
	ld %r19, 480(%r6)
	ld %r20, 488(%r6)
	ld %r21, 496(%r6)
	ld %r22, 840(%r6)
	ld %r23, 848(%r6)
	ld %r24, 856(%r6)
	ld %r25, 864(%r6)
	ld %r26, 872(%r6)
	ld %r27, 880(%r6)
	ld %r28, 888(%r6)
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
	ld %r15, 728(%r6)
	ld %r16, 736(%r6)
	ld %r17, 744(%r6)
	ld %r18, 752(%r6)
	ld %r19, 760(%r6)
	ld %r20, 768(%r6)
	ld %r21, 776(%r6)
	ld %r22, 784(%r6)
	ld %r23, 792(%r6)
	ld %r24, 800(%r6)
	ld %r25, 808(%r6)
	ld %r26, 816(%r6)
	ld %r27, 824(%r6)
	ld %r28, 832(%r6)
	addi %r4, %r12, 0
	or %r5, %r0, %r0
	bl {vg_x448_mul_core}
	std %r7, 504(%r6)
	std %r8, 512(%r6)
	std %r9, 520(%r6)
	std %r10, 528(%r6)
	std %r11, 536(%r6)
	std %r29, 544(%r6)
	std %r30, 552(%r6)
	mtlr %r12
	blr
