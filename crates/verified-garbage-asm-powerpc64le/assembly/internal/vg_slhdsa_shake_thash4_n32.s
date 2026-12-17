// The functions of `src/internal/vg_slhdsa_shake_thash4_n32.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n32:
	mflr %r0
	std %r0, 1000(%r7)
	std %r21, 928(%r7)
	std %r22, 936(%r7)
	std %r23, 944(%r7)
	std %r24, 952(%r7)
	std %r25, 960(%r7)
	std %r26, 968(%r7)
	std %r27, 976(%r7)
	std %r28, 984(%r7)
	std %r29, 992(%r7)
	addi %r21, %r7, 0
	addi %r22, %r3, 0
	add %r23, %r22, %r4
	add %r24, %r23, %r4
	add %r25, %r24, %r4
	li %r26, 0
	addi %r27, %r5, 0
	addi %r28, %r21, 0
	li %r29, 17
	li %r9, 0
	std %r9, 0(%r21)
	std %r9, 8(%r21)
	std %r9, 16(%r21)
	std %r9, 24(%r21)
	std %r9, 32(%r21)
	std %r9, 40(%r21)
	std %r9, 48(%r21)
	std %r9, 56(%r21)
	std %r9, 64(%r21)
	std %r9, 72(%r21)
	std %r9, 80(%r21)
	std %r9, 88(%r21)
	std %r9, 96(%r21)
	std %r9, 104(%r21)
	std %r9, 112(%r21)
	std %r9, 120(%r21)
	std %r9, 128(%r21)
	std %r9, 136(%r21)
	std %r9, 144(%r21)
	std %r9, 152(%r21)
	std %r9, 160(%r21)
	std %r9, 168(%r21)
	std %r9, 176(%r21)
	std %r9, 184(%r21)
	std %r9, 192(%r21)
	std %r9, 200(%r21)
	std %r9, 208(%r21)
	std %r9, 216(%r21)
	std %r9, 224(%r21)
	std %r9, 232(%r21)
	std %r9, 240(%r21)
	std %r9, 248(%r21)
	std %r9, 256(%r21)
	std %r9, 264(%r21)
	std %r9, 272(%r21)
	std %r9, 280(%r21)
	std %r9, 288(%r21)
	std %r9, 296(%r21)
	std %r9, 304(%r21)
	std %r9, 312(%r21)
	std %r9, 320(%r21)
	std %r9, 328(%r21)
	std %r9, 336(%r21)
	std %r9, 344(%r21)
	std %r9, 352(%r21)
	std %r9, 360(%r21)
	std %r9, 368(%r21)
	std %r9, 376(%r21)
	std %r9, 384(%r21)
	std %r9, 392(%r21)
	std %r9, 400(%r21)
	std %r9, 408(%r21)
	std %r9, 416(%r21)
	std %r9, 424(%r21)
	std %r9, 432(%r21)
	std %r9, 440(%r21)
	std %r9, 448(%r21)
	std %r9, 456(%r21)
	std %r9, 464(%r21)
	std %r9, 472(%r21)
	std %r9, 480(%r21)
	std %r9, 488(%r21)
	std %r9, 496(%r21)
	std %r9, 504(%r21)
	std %r9, 512(%r21)
	std %r9, 520(%r21)
	std %r9, 528(%r21)
	std %r9, 536(%r21)
	std %r9, 544(%r21)
	std %r9, 552(%r21)
	std %r9, 560(%r21)
	std %r9, 568(%r21)
	std %r9, 576(%r21)
	std %r9, 584(%r21)
	std %r9, 592(%r21)
	std %r9, 600(%r21)
	std %r9, 608(%r21)
	std %r9, 616(%r21)
	std %r9, 624(%r21)
	std %r9, 632(%r21)
	std %r9, 640(%r21)
	std %r9, 648(%r21)
	std %r9, 656(%r21)
	std %r9, 664(%r21)
	std %r9, 672(%r21)
	std %r9, 680(%r21)
	std %r9, 688(%r21)
	std %r9, 696(%r21)
	std %r9, 704(%r21)
	std %r9, 712(%r21)
	std %r9, 720(%r21)
	std %r9, 728(%r21)
	std %r9, 736(%r21)
	std %r9, 744(%r21)
	std %r9, 752(%r21)
	std %r9, 760(%r21)
	std %r9, 768(%r21)
	std %r9, 776(%r21)
	std %r9, 784(%r21)
	std %r9, 792(%r21)
20:
	add %r9, %r22, %r26
	ld %r9, 0(%r9)
	add %r10, %r23, %r26
	ld %r10, 0(%r10)
	ld %r11, 0(%r28)
	ld %r12, 8(%r28)
	xor %r11, %r11, %r9
	xor %r12, %r12, %r10
	std %r11, 0(%r28)
	std %r12, 8(%r28)
	add %r9, %r24, %r26
	ld %r9, 0(%r9)
	add %r10, %r25, %r26
	ld %r10, 0(%r10)
	ld %r11, 400(%r28)
	ld %r12, 408(%r28)
	xor %r11, %r11, %r9
	xor %r12, %r12, %r10
	std %r11, 400(%r28)
	std %r12, 408(%r28)
	addi %r26, %r26, 8
	addi %r28, %r28, 16
	addi %r27, %r27, -8
	addi %r29, %r29, -1
	cmpldi %cr0, %r29, 0
	beq %cr0, 21f
	b 22f
21:
	addi %r3, %r21, 0
	addi %r4, %r21, 800
	bl {vg_keccak_f1600_x2}
	addi %r3, %r21, 400
	addi %r4, %r21, 800
	bl {vg_keccak_f1600_x2}
	addi %r28, %r21, 0
	li %r29, 17
22:
	cmpldi %cr0, %r27, 0
	bne %cr0, 20b
	li %r10, 31
	ld %r9, 0(%r28)
	xor %r9, %r9, %r10
	std %r9, 0(%r28)
	ld %r9, 8(%r28)
	xor %r9, %r9, %r10
	std %r9, 8(%r28)
	ld %r9, 400(%r28)
	xor %r9, %r9, %r10
	std %r9, 400(%r28)
	ld %r9, 408(%r28)
	xor %r9, %r9, %r10
	std %r9, 408(%r28)
	li %r10, 128
	rldicr %r10, %r10, 56, 7
	ld %r9, 256(%r21)
	xor %r9, %r9, %r10
	std %r9, 256(%r21)
	ld %r9, 264(%r21)
	xor %r9, %r9, %r10
	std %r9, 264(%r21)
	ld %r9, 656(%r21)
	xor %r9, %r9, %r10
	std %r9, 656(%r21)
	ld %r9, 664(%r21)
	xor %r9, %r9, %r10
	std %r9, 664(%r21)
	addi %r3, %r21, 0
	addi %r4, %r21, 800
	bl {vg_keccak_f1600_x2}
	addi %r3, %r21, 400
	addi %r4, %r21, 800
	bl {vg_keccak_f1600_x2}
	ld %r9, 0(%r21)
	ld %r10, 8(%r21)
	std %r9, 64(%r22)
	std %r10, 64(%r23)
	ld %r9, 16(%r21)
	ld %r10, 24(%r21)
	std %r9, 72(%r22)
	std %r10, 72(%r23)
	ld %r9, 32(%r21)
	ld %r10, 40(%r21)
	std %r9, 80(%r22)
	std %r10, 80(%r23)
	ld %r9, 48(%r21)
	ld %r10, 56(%r21)
	std %r9, 88(%r22)
	std %r10, 88(%r23)
	ld %r9, 400(%r21)
	ld %r10, 408(%r21)
	std %r9, 64(%r24)
	std %r10, 64(%r25)
	ld %r9, 416(%r21)
	ld %r10, 424(%r21)
	std %r9, 72(%r24)
	std %r10, 72(%r25)
	ld %r9, 432(%r21)
	ld %r10, 440(%r21)
	std %r9, 80(%r24)
	std %r10, 80(%r25)
	ld %r9, 448(%r21)
	ld %r10, 456(%r21)
	std %r9, 88(%r24)
	std %r10, 88(%r25)
	ld %r0, 1000(%r21)
	mtlr %r0
	ld %r22, 936(%r21)
	ld %r23, 944(%r21)
	ld %r24, 952(%r21)
	ld %r25, 960(%r21)
	ld %r26, 968(%r21)
	ld %r27, 976(%r21)
	ld %r28, 984(%r21)
	ld %r29, 992(%r21)
	ld %r21, 928(%r21)
	blr
