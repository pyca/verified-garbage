// The functions of `src/cmac_triple_des.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_triple_des_stream_init:
	stdu %r1, -1056(%r1)
	addi %r6, %r1, 32
	mflr %r0
	std %r0, 912(%r6)
	std %r30, 928(%r6)
	std %r31, 936(%r6)
	or %r31, %r3, %r3
	or %r30, %r6, %r6
	or %r3, %r4, %r4
	or %r4, %r5, %r5
	or %r5, %r31, %r31
	bl {vg_triple_des_expand_key}
	or %r10, %r31, %r31
	addi %r11, %r30, 512
	li %r12, 16
20:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, 8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 20b
	addi %r11, %r30, 760
	li %r12, 16
21:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, -8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 21b
	addi %r11, %r30, 768
	li %r12, 16
22:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, 8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 22b
	or %r3, %r31, %r31
	or %r5, %r30, %r30
	addi %r4, %r30, 896
	li %r0, 0
	std %r0, 0(%r4)
	bl {vg_triple_des_block}
	li %r6, 0
	ldbrx %r7, %r4, %r6
	rldicl %r8, %r7, 1, 63
	subf %r9, %r8, %r6
	li %r10, 27
	and %r9, %r9, %r10
	rldicr %r7, %r7, 1, 62
	xor %r7, %r7, %r9
	li %r11, 384
	stdbrx %r7, %r3, %r11
	rldicl %r8, %r7, 1, 63
	subf %r9, %r8, %r6
	li %r10, 27
	and %r9, %r9, %r10
	rldicr %r7, %r7, 1, 62
	xor %r7, %r7, %r9
	li %r11, 392
	stdbrx %r7, %r3, %r11
	li %r0, 0
	std %r0, 400(%r3)
	ld %r0, 912(%r30)
	ld %r31, 936(%r30)
	ld %r30, 928(%r30)
	mtlr %r0
	addi %r1, %r1, 1056
	li %r0, 0
	stdu %r1, -1056(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r1, %r1, 1056
	li %r3, 0
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	blr

vg_cmac_triple_des_absorb:
	stdu %r1, -1104(%r1)
	addi %r7, %r1, 32
	mflr %r0
	std %r0, 912(%r7)
	std %r29, 920(%r7)
	std %r30, 928(%r7)
	std %r31, 936(%r7)
	or %r29, %r5, %r5
	or %r5, %r7, %r7
	cmpldi %cr0, %r4, 0
	beq %cr0, 20f
	addi %r8, %r4, -1
	li %r9, 7
	and %r8, %r8, %r9
	addi %r8, %r8, 1
	b 21f
20:
	li %r8, 0
21:
	li %r9, 8
	subf %r9, %r8, %r9
	rldicl %r10, %r6, 60, 4
	subf %r11, %r6, %r9
	rldicl %r11, %r11, 1, 63
	or %r10, %r10, %r11
	cmpldi %cr0, %r10, 0
	bne %cr0, 22f
	addi %r11, %r3, 408
	add %r11, %r11, %r8
	or %r10, %r29, %r29
	or %r12, %r6, %r6
	cmpldi %cr0, %r12, 0
	beq %cr0, 24f
25:
	lbz %r0, 0(%r10)
	stb %r0, 0(%r11)
	addi %r10, %r10, 1
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 25b
24:
	b 23f
22:
	or %r10, %r3, %r3
	addi %r11, %r5, 512
	li %r12, 16
26:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, 8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 26b
	addi %r11, %r5, 760
	li %r12, 16
27:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, -8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 27b
	addi %r11, %r5, 768
	li %r12, 16
28:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, 8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 28b
	addi %r11, %r3, 408
	add %r11, %r11, %r8
	or %r10, %r29, %r29
	or %r12, %r9, %r9
	cmpldi %cr0, %r12, 0
	beq %cr0, 29f
210:
	lbz %r0, 0(%r10)
	stb %r0, 0(%r11)
	addi %r10, %r10, 1
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 210b
29:
	or %r29, %r10, %r10
	subf %r30, %r9, %r6
	addi %r30, %r30, -1
	rldicl %r30, %r30, 61, 3
	subf %r31, %r9, %r6
	rldicr %r12, %r30, 3, 60
	subf %r31, %r12, %r31
	ld %r7, 400(%r3)
	ld %r9, 408(%r3)
	xor %r7, %r7, %r9
	std %r7, 896(%r5)
	addi %r4, %r5, 896
	bl {vg_triple_des_block}
	cmpldi %cr0, %r30, 0
	beq %cr0, 211f
212:
	ld %r7, 896(%r5)
	ld %r9, 0(%r29)
	xor %r7, %r7, %r9
	std %r7, 896(%r5)
	addi %r29, %r29, 8
	addi %r30, %r30, -1
	bl {vg_triple_des_block}
	cmpldi %cr0, %r30, 0
	bne %cr0, 212b
211:
	ld %r7, 896(%r5)
	std %r7, 400(%r3)
	addi %r11, %r3, 408
	or %r10, %r29, %r29
	or %r12, %r31, %r31
	cmpldi %cr0, %r12, 0
	beq %cr0, 213f
214:
	lbz %r0, 0(%r10)
	stb %r0, 0(%r11)
	addi %r10, %r10, 1
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 214b
213:
23:
	ld %r0, 912(%r5)
	ld %r29, 920(%r5)
	ld %r30, 928(%r5)
	ld %r31, 936(%r5)
	mtlr %r0
	addi %r1, %r1, 1104
	li %r0, 0
	stdu %r1, -1104(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	addi %r1, %r1, 1104
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	blr

vg_cmac_triple_des_finish:
	stdu %r1, -1056(%r1)
	addi %r6, %r1, 32
	mflr %r0
	std %r0, 912(%r6)
	std %r31, 936(%r6)
	or %r31, %r5, %r5
	or %r5, %r6, %r6
	cmpldi %cr0, %r4, 0
	beq %cr0, 20f
	addi %r8, %r4, -1
	li %r9, 7
	and %r8, %r8, %r9
	addi %r8, %r8, 1
	b 21f
20:
	li %r8, 0
21:
	addi %r9, %r8, -8
	cmpldi %cr0, %r9, 0
	beq %cr0, 22f
	li %r0, 0
	std %r0, 904(%r5)
	addi %r10, %r3, 408
	addi %r11, %r5, 904
	or %r12, %r8, %r8
	cmpldi %cr0, %r12, 0
	beq %cr0, 24f
25:
	lbz %r0, 0(%r10)
	stb %r0, 0(%r11)
	addi %r10, %r10, 1
	addi %r11, %r11, 1
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 25b
24:
	li %r9, 128
	stb %r9, 0(%r11)
	ld %r7, 904(%r5)
	ld %r9, 392(%r3)
	xor %r7, %r7, %r9
	ld %r9, 400(%r3)
	xor %r7, %r7, %r9
	std %r7, 896(%r5)
	b 23f
22:
	ld %r7, 408(%r3)
	ld %r9, 384(%r3)
	xor %r7, %r7, %r9
	ld %r9, 400(%r3)
	xor %r7, %r7, %r9
	std %r7, 896(%r5)
23:
	or %r10, %r3, %r3
	addi %r11, %r5, 512
	li %r12, 16
26:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, 8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 26b
	addi %r11, %r5, 760
	li %r12, 16
27:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, -8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 27b
	addi %r11, %r5, 768
	li %r12, 16
28:
	ld %r0, 0(%r10)
	std %r0, 0(%r11)
	addi %r10, %r10, 8
	addi %r11, %r11, 8
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 28b
	addi %r4, %r5, 896
	bl {vg_triple_des_block}
	ld %r7, 896(%r5)
	std %r7, 0(%r31)
	ld %r0, 912(%r5)
	ld %r31, 936(%r5)
	mtlr %r0
	addi %r1, %r1, 1056
	li %r0, 0
	stdu %r1, -1056(%r1)
	addi %r12, %r1, 32
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	addi %r12, %r12, 128
	dcbz %r12, %r0
	std %r0, 0(%r12)
	std %r0, 8(%r12)
	std %r0, 16(%r12)
	std %r0, 24(%r12)
	std %r0, 32(%r12)
	std %r0, 40(%r12)
	std %r0, 48(%r12)
	std %r0, 56(%r12)
	std %r0, 64(%r12)
	std %r0, 72(%r12)
	std %r0, 80(%r12)
	std %r0, 88(%r12)
	std %r0, 96(%r12)
	std %r0, 104(%r12)
	std %r0, 112(%r12)
	std %r0, 120(%r12)
	addi %r1, %r1, 1056
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	blr
