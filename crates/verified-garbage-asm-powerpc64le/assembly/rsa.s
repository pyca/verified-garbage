// The functions of `src/rsa.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_public_precompute:
	std %r14, 128(%r7)
	std %r15, 136(%r7)
	std %r16, 144(%r7)
	std %r17, 152(%r7)
	std %r18, 160(%r7)
	std %r19, 168(%r7)
	std %r20, 176(%r7)
	std %r22, 184(%r7)
	std %r21, 192(%r7)
	addi %r21, %r7, 0
	addi %r19, %r3, 0
	addi %r12, %r5, 0
	addi %r11, %r6, 7
	rldicl %r11, %r11, 61, 3
	std %r11, 48(%r21)
	rldicr %r4, %r11, 3, 60
	addi %r4, %r4, 16
	addi %r10, %r21, 256
	add %r5, %r10, %r4
	add %r8, %r5, %r4
	add %r9, %r8, %r4
	rldicr %r11, %r11, 1, 62
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
20:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
21:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 21b
	add %r15, %r12, %r6
	addi %r15, %r15, -1
	lbz %r0, 0(%r15)
	li %r18, 1
	and %r0, %r0, %r18
	xor %r0, %r0, %r18
	lbz %r15, 0(%r12)
	cmpldi %cr0, %r15, 0
	beq %cr0, 22f
	b 23f
22:
	li %r0, 1
23:
	addi %r16, %r6, -64
	cmpldi %cr0, %r16, 0
	beq %cr0, 24f
	b 25f
24:
	rldicl %r15, %r15, 57, 7
	xor %r15, %r15, %r18
	or %r0, %r0, %r15
25:
	cmpldi %cr0, %r0, 0
	beq %cr0, 26f
	addi %r14, %r19, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
28:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 28b
	rldicl %r17, %r11, 63, 1
	li %r0, 0
29:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 29b
	li %r3, 0
	b 27f
26:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
210:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 210b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
211:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 211b
	std %r18, 16(%r9)
	addi %r14, %r5, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
212:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 212b
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -8
	li %r0, 1
	std %r0, 0(%r14)
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
213:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	li %r16, 0
	addi %r6, %r20, -1
214:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 214b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
215:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 215b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 213b
	addi %r14, %r19, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
216:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 216b
	addi %r15, %r5, 0
	rldicl %r17, %r11, 63, 1
217:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 217b
	li %r3, 1
27:
	ld %r14, 128(%r21)
	ld %r15, 136(%r21)
	ld %r16, 144(%r21)
	ld %r17, 152(%r21)
	ld %r18, 160(%r21)
	ld %r19, 168(%r21)
	ld %r20, 176(%r21)
	ld %r22, 184(%r21)
	ld %r21, 192(%r21)
	li %r0, 0
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	blr

vg_rsa_private_precompute:
	addi %r11, %r1, 96
	ld %r11, 0(%r11)
	std %r14, 112(%r11)
	std %r15, 120(%r11)
	std %r16, 128(%r11)
	std %r17, 136(%r11)
	std %r18, 144(%r11)
	std %r19, 152(%r11)
	std %r20, 160(%r11)
	std %r21, 168(%r11)
	std %r22, 176(%r11)
	std %r24, 184(%r11)
	std %r25, 192(%r11)
	std %r26, 200(%r11)
	std %r27, 208(%r11)
	std %r28, 216(%r11)
	std %r29, 224(%r11)
	std %r30, 232(%r11)
	std %r31, 240(%r11)
	std %r23, 248(%r11)
	addi %r23, %r11, 0
	std %r3, 0(%r23)
	std %r5, 8(%r23)
	std %r6, 16(%r23)
	std %r3, 24(%r23)
	std %r7, 32(%r23)
	std %r8, 40(%r23)
	std %r9, 48(%r23)
	std %r10, 56(%r23)
	std %r3, 80(%r23)
	addi %r14, %r3, 0
	addi %r11, %r6, 7
	rldicl %r11, %r11, 61, 3
	rldicr %r11, %r11, 1, 62
	rldicl %r17, %r11, 63, 1
	li %r0, 0
20:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	addi %r4, %r6, 7
	rldicl %r4, %r4, 61, 3
	rldicr %r4, %r4, 1, 62
	addi %r10, %r23, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	addi %r27, %r10, 0
	addi %r28, %r29, 0
	rldicr %r5, %r29, 3, 60
	add %r5, %r10, %r5
	std %r5, 96(%r23)
	ld %r3, 40(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	rldicr %r3, %r4, 3, 60
	addi %r3, %r3, 16
	rldicr %r3, %r3, 3, 60
	add %r0, %r3, %r3
	add %r3, %r3, %r0
	addi %r3, %r3, 256
	add %r5, %r5, %r3
	std %r5, 104(%r23)
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
	li %r3, 1
	subf %r0, %r3, %r0
21:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 21b
	ld %r12, 8(%r23)
	ld %r6, 16(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
22:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 22b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
23:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 23b
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 32(%r23)
	ld %r6, 40(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
24:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 24b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
25:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 25b
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 48(%r23)
	ld %r6, 56(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
26:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 26b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
27:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 27b
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 24(%r23)
	ld %r6, 16(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
28:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 28b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
29:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 29b
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r12, 80(%r23)
	ld %r6, 40(%r23)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
210:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 210b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
211:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 211b
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r21, 0
	ld %r5, 40(%r23)
	addi %r5, %r5, 7
	rldicl %r5, %r5, 61, 3
	ld %r7, 56(%r23)
	addi %r7, %r7, 7
	rldicl %r7, %r7, 61, 3
	ld %r12, 8(%r23)
	ld %r6, 16(%r23)
	add %r15, %r12, %r6
	addi %r15, %r15, -1
	lbz %r0, 0(%r15)
	li %r18, 1
	and %r0, %r0, %r18
	xor %r0, %r0, %r18
	lbz %r15, 0(%r12)
	cmpldi %cr0, %r15, 0
	beq %cr0, 212f
	b 213f
212:
	li %r0, 1
213:
	addi %r16, %r6, -64
	cmpldi %cr0, %r16, 0
	beq %cr0, 214f
	b 215f
214:
	rldicl %r15, %r15, 57, 7
	xor %r15, %r15, %r18
	or %r0, %r0, %r15
215:
	rldicl %r3, %r0, 63, 1
	li %r4, 1
	and %r4, %r0, %r4
	or %r3, %r3, %r4
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	li %r4, 0
	subf %r26, %r3, %r4
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
216:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 216b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	and %r26, %r26, %r20
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
217:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 217b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	and %r26, %r26, %r20
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
	li %r0, 0
218:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 218b
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
219:
	ld %r12, 0(%r8)
	addi %r14, %r9, 0
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	addi %r16, %r7, 0
	li %r3, 0
220:
	ld %r0, 0(%r15)
	mulld %r4, %r0, %r12
	mulhdu %r0, %r0, %r12
	ld %r6, 0(%r14)
	addc %r4, %r4, %r6
	addze %r0, %r0
	addc %r4, %r4, %r3
	addze %r3, %r0
	std %r4, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, -1
	cmpldi %cr0, %r16, 0
	bne %cr0, 220b
	std %r3, 0(%r14)
	addi %r8, %r8, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 219b
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
221:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 221b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	addi %r24, %r20, 0
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
222:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 222b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	or %r0, %r24, %r20
	li %r3, 0
	addi %r3, %r3, -1
	xor %r0, %r0, %r3
	and %r26, %r26, %r0
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
223:
	ld %r0, 0(%r14)
	and %r0, %r0, %r26
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 223b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	ld %r0, 0(%r14)
	li %r3, 0
	addi %r3, %r3, -1
	xor %r3, %r3, %r26
	li %r4, 3
	and %r3, %r3, %r4
	or %r0, %r0, %r3
	std %r0, 0(%r14)
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
224:
	ld %r0, 0(%r14)
	and %r0, %r0, %r26
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 224b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	ld %r0, 0(%r14)
	li %r3, 0
	addi %r3, %r3, -1
	xor %r3, %r3, %r26
	li %r4, 3
	and %r3, %r3, %r4
	or %r0, %r0, %r3
	std %r0, 0(%r14)
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
225:
	ld %r0, 0(%r14)
	and %r0, %r0, %r26
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 225b
	ld %r19, 0(%r23)
	ld %r12, 8(%r23)
	ld %r6, 16(%r23)
	addi %r21, %r23, 0
	addi %r11, %r6, 7
	rldicl %r11, %r11, 61, 3
	rldicr %r4, %r11, 3, 60
	addi %r4, %r4, 16
	addi %r10, %r21, 256
	add %r5, %r10, %r4
	add %r8, %r5, %r4
	add %r9, %r8, %r4
	rldicr %r11, %r11, 1, 62
	addi %r14, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
226:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 226b
	add %r15, %r10, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
227:
	lbz %r0, 0(%r16)
	stb %r0, 0(%r15)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 227b
	add %r15, %r12, %r6
	addi %r15, %r15, -1
	lbz %r0, 0(%r15)
	li %r18, 1
	and %r0, %r0, %r18
	xor %r0, %r0, %r18
	lbz %r15, 0(%r12)
	cmpldi %cr0, %r15, 0
	beq %cr0, 228f
	b 229f
228:
	li %r0, 1
229:
	addi %r16, %r6, -64
	cmpldi %cr0, %r16, 0
	beq %cr0, 230f
	b 231f
230:
	rldicl %r15, %r15, 57, 7
	xor %r15, %r15, %r18
	or %r0, %r0, %r15
231:
	cmpldi %cr0, %r0, 0
	beq %cr0, 232f
	addi %r14, %r19, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
234:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 234b
	rldicl %r17, %r11, 63, 1
	li %r0, 0
235:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 235b
	li %r3, 0
	b 233f
232:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
236:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 236b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
237:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 237b
	std %r18, 16(%r9)
	addi %r14, %r5, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
238:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 238b
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -8
	li %r0, 1
	std %r0, 0(%r14)
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
239:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	li %r16, 0
	addi %r6, %r20, -1
240:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 240b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
241:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 241b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 239b
	addi %r14, %r19, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
242:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 242b
	addi %r15, %r5, 0
	rldicl %r17, %r11, 63, 1
243:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 243b
	li %r3, 1
233:
	addi %r14, %r27, 0
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	rldicr %r11, %r11, 1, 62
	rldicl %r17, %r11, 63, 1
	li %r0, 0
244:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 244b
	rldicl %r11, %r11, 63, 1
	addi %r14, %r27, 0
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	add %r14, %r14, %r28
	rldicr %r3, %r11, 2, 61
	add %r15, %r19, %r3
	rldicl %r17, %r11, 63, 1
245:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 245b
	ld %r30, 0(%r23)
	ld %r3, 16(%r23)
	addi %r3, %r3, 7
	rldicl %r3, %r3, 61, 3
	rldicr %r3, %r3, 4, 59
	add %r30, %r30, %r3
	ld %r3, 40(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r3, 96(%r23)
	addi %r10, %r3, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	addi %r14, %r10, 0
	addi %r15, %r27, 0
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	rldicl %r17, %r11, 63, 1
246:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 246b
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r14, %r5, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
247:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 247b
	li %r0, 1
	stw %r0, 0(%r5)
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
	li %r0, 0
248:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 248b
	addi %r25, %r27, 0
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	rldicl %r31, %r28, 60, 4
	addi %r31, %r31, -1
249:
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r25, 0
	rldicl %r17, %r11, 63, 1
250:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 250b
	addi %r25, %r15, 0
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
251:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 251b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
252:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 252b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
253:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 253b
	rldicl %r3, %r11, 63, 1
	subf %r31, %r3, %r31
	addi %r3, %r31, -1
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	cmpldi %cr0, %r3, 0
	bne %cr0, 249b
	rldicl %r3, %r28, 60, 4
	addi %r3, %r3, -1
	add %r31, %r31, %r3
	subf %r3, %r31, %r11
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 254f
	b 255f
254:
256:
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicl %r3, %r11, 63, 1
	subf %r31, %r3, %r31
	subf %r3, %r31, %r11
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 256b
255:
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
257:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 257b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
	li %r0, 0
258:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 258b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
259:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 259b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
260:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 260b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
261:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 261b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
262:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 262b
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	rldicl %r4, %r11, 63, 1
	subf %r3, %r31, %r4
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 263f
	rldicl %r4, %r11, 63, 1
	subf %r3, %r31, %r4
	rldicr %r3, %r3, 6, 57
	add %r4, %r3, %r4
265:
	li %r20, 0
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	rldicl %r17, %r11, 63, 1
266:
	ld %r0, 0(%r15)
	rldicr %r3, %r0, 1, 62
	add %r3, %r3, %r20
	rldicl %r20, %r0, 1, 63
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 266b
	std %r20, 0(%r14)
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	rldicl %r17, %r11, 63, 1
	subfc %r0, %r0, %r0
267:
	ld %r0, 0(%r14)
	ld %r3, 0(%r16)
	subfe %r0, %r3, %r0
	std %r0, 0(%r15)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 267b
	ld %r0, 0(%r14)
	li %r3, 0
	subfe %r0, %r3, %r0
	subfe %r20, %r20, %r20
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
268:
	ld %r0, 0(%r15)
	ld %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	std %r3, 0(%r16)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 268b
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 265b
	li %r24, 6
269:
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r24, %r24, -1
	cmpldi %cr0, %r24, 0
	bne %cr0, 269b
	b 264f
263:
	subf %r4, %r31, %r11
	rldicr %r4, %r4, 6, 57
	cmpldi %cr0, %r4, 0
	bne %cr0, 270f
	b 271f
270:
272:
	li %r20, 0
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	rldicl %r17, %r11, 63, 1
273:
	ld %r0, 0(%r15)
	rldicr %r3, %r0, 1, 62
	add %r3, %r3, %r20
	rldicl %r20, %r0, 1, 63
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 273b
	std %r20, 0(%r14)
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	rldicl %r17, %r11, 63, 1
	subfc %r0, %r0, %r0
274:
	ld %r0, 0(%r14)
	ld %r3, 0(%r16)
	subfe %r0, %r3, %r0
	std %r0, 0(%r15)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 274b
	ld %r0, 0(%r14)
	li %r3, 0
	subfe %r0, %r3, %r0
	subfe %r20, %r20, %r20
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
275:
	ld %r0, 0(%r15)
	ld %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	std %r3, 0(%r16)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 275b
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 272b
271:
264:
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
276:
	ld %r0, 0(%r15)
	and %r0, %r0, %r26
	std %r0, 0(%r30)
	addi %r15, %r15, 8
	addi %r30, %r30, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 276b
	ld %r3, 56(%r23)
	addi %r4, %r3, 7
	rldicl %r4, %r4, 61, 3
	addi %r0, %r4, -2
	rldicl %r0, %r0, 1, 63
	add %r4, %r4, %r0
	ld %r3, 104(%r23)
	addi %r10, %r3, 256
	addi %r21, %r10, 0
	rldicr %r29, %r4, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r4, 1, 62
	addi %r14, %r10, 0
	addi %r15, %r27, 0
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	add %r15, %r15, %r28
	rldicl %r17, %r11, 63, 1
277:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 277b
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r14, %r5, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
278:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 278b
	li %r0, 1
	stw %r0, 0(%r5)
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
	li %r0, 0
279:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 279b
	addi %r25, %r27, 0
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	add %r25, %r25, %r28
	rldicl %r31, %r28, 60, 4
	addi %r31, %r31, -1
280:
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r25, 0
	rldicl %r17, %r11, 63, 1
281:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 281b
	addi %r25, %r15, 0
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
282:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 282b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
283:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 283b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
284:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 284b
	rldicl %r3, %r11, 63, 1
	subf %r31, %r3, %r31
	addi %r3, %r31, -1
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	cmpldi %cr0, %r3, 0
	bne %cr0, 280b
	rldicl %r3, %r28, 60, 4
	addi %r3, %r3, -1
	add %r31, %r31, %r3
	subf %r3, %r31, %r11
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 285f
	b 286f
285:
287:
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicl %r3, %r11, 63, 1
	subf %r31, %r3, %r31
	subf %r3, %r31, %r11
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 287b
286:
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
288:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 288b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
	li %r0, 0
289:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 289b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
290:
	lwz %r0, 0(%r14)
	lwz %r3, 0(%r16)
	subf %r0, %r3, %r0
	subf %r0, %r20, %r0
	stw %r0, 0(%r15)
	rldicl %r20, %r0, 1, 63
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 290b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r21, 0
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
291:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r16)
	and %r3, %r3, %r20
	add %r0, %r0, %r3
	add %r0, %r0, %r24
	stw %r0, 0(%r15)
	rldicl %r24, %r0, 32, 32
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 291b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
292:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 292b
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
293:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 293b
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	rldicl %r4, %r11, 63, 1
	subf %r3, %r31, %r4
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 294f
	rldicl %r4, %r11, 63, 1
	subf %r3, %r31, %r4
	rldicr %r3, %r3, 6, 57
	add %r4, %r3, %r4
296:
	li %r20, 0
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	rldicl %r17, %r11, 63, 1
297:
	ld %r0, 0(%r15)
	rldicr %r3, %r0, 1, 62
	add %r3, %r3, %r20
	rldicl %r20, %r0, 1, 63
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 297b
	std %r20, 0(%r14)
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	rldicl %r17, %r11, 63, 1
	subfc %r0, %r0, %r0
298:
	ld %r0, 0(%r14)
	ld %r3, 0(%r16)
	subfe %r0, %r3, %r0
	std %r0, 0(%r15)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 298b
	ld %r0, 0(%r14)
	li %r3, 0
	subfe %r0, %r3, %r0
	subfe %r20, %r20, %r20
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
299:
	ld %r0, 0(%r15)
	ld %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	std %r3, 0(%r16)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 299b
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 296b
	li %r24, 6
2100:
	mflr %r14
	addi %r3, %r12, 0
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r6, %r10, 0
	add %r6, %r6, %r29
	addi %r7, %r10, 0
	add %r7, %r7, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	add %r9, %r9, %r29
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r24, %r24, -1
	cmpldi %cr0, %r24, 0
	bne %cr0, 2100b
	b 295f
294:
	subf %r4, %r31, %r11
	rldicr %r4, %r4, 6, 57
	cmpldi %cr0, %r4, 0
	bne %cr0, 2101f
	b 2102f
2101:
2103:
	li %r20, 0
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	rldicl %r17, %r11, 63, 1
2104:
	ld %r0, 0(%r15)
	rldicr %r3, %r0, 1, 62
	add %r3, %r3, %r20
	rldicl %r20, %r0, 1, 63
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2104b
	std %r20, 0(%r14)
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	rldicl %r17, %r11, 63, 1
	subfc %r0, %r0, %r0
2105:
	ld %r0, 0(%r14)
	ld %r3, 0(%r16)
	subfe %r0, %r3, %r0
	std %r0, 0(%r15)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2105b
	ld %r0, 0(%r14)
	li %r3, 0
	subfe %r0, %r3, %r0
	subfe %r20, %r20, %r20
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
2106:
	ld %r0, 0(%r15)
	ld %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	std %r3, 0(%r16)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2106b
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2103b
2102:
295:
	addi %r15, %r10, 0
	add %r15, %r15, %r29
	rldicl %r17, %r11, 63, 1
2107:
	ld %r0, 0(%r15)
	and %r0, %r0, %r26
	std %r0, 0(%r30)
	addi %r15, %r15, 8
	addi %r30, %r30, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2107b
	ld %r14, 0(%r23)
	ld %r17, 16(%r23)
	addi %r17, %r17, 7
	rldicl %r17, %r17, 61, 3
	rldicr %r17, %r17, 1, 62
2108:
	ld %r0, 0(%r14)
	and %r0, %r0, %r26
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2108b
	li %r3, 1
	and %r3, %r3, %r26
	ld %r14, 112(%r23)
	ld %r15, 120(%r23)
	ld %r16, 128(%r23)
	ld %r17, 136(%r23)
	ld %r18, 144(%r23)
	ld %r19, 152(%r23)
	ld %r20, 160(%r23)
	ld %r21, 168(%r23)
	ld %r22, 176(%r23)
	ld %r24, 184(%r23)
	ld %r25, 192(%r23)
	ld %r26, 200(%r23)
	ld %r27, 208(%r23)
	ld %r28, 216(%r23)
	ld %r29, 224(%r23)
	ld %r30, 232(%r23)
	ld %r31, 240(%r23)
	ld %r23, 248(%r23)
	li %r0, 0
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	vxor %v0, %v0, %v0
	vxor %v1, %v1, %v1
	vxor %v2, %v2, %v2
	vxor %v3, %v3, %v3
	vxor %v4, %v4, %v4
	vxor %v5, %v5, %v5
	vxor %v6, %v6, %v6
	vxor %v7, %v7, %v7
	vxor %v8, %v8, %v8
	vxor %v9, %v9, %v9
	vxor %v10, %v10, %v10
	blr

vg_rsa_crt_values:
	addi %r11, %r1, 144
	ld %r11, 0(%r11)
	std %r14, 0(%r11)
	std %r15, 8(%r11)
	std %r16, 16(%r11)
	std %r17, 24(%r11)
	std %r18, 32(%r11)
	std %r19, 40(%r11)
	std %r20, 48(%r11)
	std %r21, 56(%r11)
	std %r22, 64(%r11)
	std %r23, 72(%r11)
	std %r24, 80(%r11)
	std %r29, 88(%r11)
	std %r30, 96(%r11)
	std %r31, 104(%r11)
	addi %r31, %r11, 0
	addi %r14, %r3, 0
	addi %r15, %r5, 0
	addi %r16, %r7, 0
	addi %r17, %r9, 0
	addi %r18, %r10, 0
	addi %r19, %r1, 96
	ld %r19, 0(%r19)
	addi %r20, %r1, 104
	ld %r20, 0(%r20)
	addi %r21, %r1, 112
	ld %r21, 0(%r21)
	addi %r22, %r1, 120
	ld %r22, 0(%r22)
	addi %r23, %r1, 128
	ld %r23, 0(%r23)
	addi %r24, %r1, 136
	ld %r24, 0(%r24)
	add %r11, %r9, %r10
	addi %r11, %r11, -1
	lbz %r0, 0(%r11)
	li %r12, 1
	and %r0, %r0, %r12
	xor %r0, %r0, %r12
	lbz %r11, 0(%r9)
	cmpldi %cr0, %r11, 0
	beq %cr0, 20f
	b 21f
20:
	li %r0, 1
21:
	addi %r12, %r10, -64
	cmpldi %cr0, %r12, 0
	beq %cr0, 22f
	b 23f
22:
	rldicl %r11, %r11, 57, 7
	li %r12, 1
	xor %r11, %r11, %r12
	or %r0, %r0, %r11
23:
	cmpldi %cr0, %r0, 0
	beq %cr0, 24f
	addi %r5, %r14, 0
	addi %r8, %r20, 0
	li %r0, 0
26:
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 26b
	addi %r5, %r15, 0
	addi %r8, %r22, 0
	li %r0, 0
27:
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 27b
	addi %r5, %r16, 0
	addi %r8, %r20, 0
	li %r0, 0
28:
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 28b
	li %r3, 0
	b 25f
24:
	addi %r29, %r18, 7
	rldicl %r29, %r29, 61, 3
	rldicr %r29, %r29, 1, 62
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r8, 25
	mulld %r8, %r8, %r30
	rldicl %r8, %r8, 62, 2
	addi %r5, %r31, 160
	li %r0, 0
29:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 29b
	addi %r6, %r17, 0
	addi %r8, %r18, 0
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
210:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 210b
	addi %r6, %r19, 0
	addi %r8, %r20, 0
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
211:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 211b
	addi %r6, %r21, 0
	addi %r8, %r22, 0
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
212:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 212b
	addi %r6, %r23, 0
	addi %r8, %r24, 0
	li %r5, 24
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
213:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 213b
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 136(%r31)
	li %r0, 7
	and %r0, %r20, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r20
	or %r0, %r0, %r3
	xor %r3, %r20, %r22
	or %r0, %r0, %r3
	rldicl %r3, %r20, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 214f
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 0
	li %r0, 0
216:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 216b
	li %r10, 17
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	addi %r4, %r20, 3
	rldicl %r4, %r4, 62, 2
	addi %r12, %r29, 0
217:
	lwz %r11, 0(%r10)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 16
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
218:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 218b
	addi %r10, %r10, 4
	addi %r12, %r12, -1
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 217b
	b 215f
214:
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 0
	li %r0, 0
219:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 219b
	li %r10, 17
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	addi %r4, %r20, 3
	rldicl %r4, %r4, 62, 2
	addi %r12, %r4, 0
220:
	lwz %r11, 0(%r10)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 16
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
221:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 221b
	stw %r9, 0(%r5)
	addi %r10, %r10, 4
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 220b
215:
	li %r6, 19
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 18
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 222f
	addi %r8, %r29, 0
224:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 224b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 140(%r31)
	b 223f
222:
	rldicl %r8, %r29, 63, 1
225:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 225b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 140(%r31)
223:
	li %r0, 7
	and %r0, %r20, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r20
	or %r0, %r0, %r3
	xor %r3, %r20, %r22
	or %r0, %r0, %r3
	rldicl %r3, %r20, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 226f
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 228f
	addi %r8, %r29, 0
230:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 230b
	b 229f
228:
	rldicl %r8, %r29, 63, 1
231:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 231b
229:
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	stw %r0, 0(%r5)
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r0, %r29, 2, 61
	add %r5, %r5, %r0
	li %r3, 0
	stw %r3, 0(%r5)
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r0
	stw %r3, 0(%r5)
	li %r10, 20
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	stw %r12, 0(%r5)
	addi %r12, %r20, 3
	rldicl %r12, %r12, 62, 2
	addi %r12, %r12, 1
	li %r10, 18
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
232:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 232b
	addi %r4, %r29, 0
233:
	lwz %r11, 0(%r10)
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 21
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 23
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
234:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 234b
	stw %r9, 0(%r5)
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r3, 0(%r5)
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	mulld %r11, %r0, %r3
	rlwinm %r11, %r11, 0, 0, 31
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 21
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 20
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
235:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 235b
	lwz %r0, 0(%r5)
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r6, %r5, 4
	addi %r8, %r12, 0
236:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 236b
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r0, %r12, 2, 61
	add %r5, %r5, %r0
	li %r0, 0
	stw %r0, 0(%r5)
	addi %r10, %r10, 4
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 233b
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 21
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 20
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
237:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subf %r0, %r3, %r0
	subf %r0, %r9, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 237b
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r0, 0
	subf %r9, %r9, %r0
238:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 238b
	b 227f
226:
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 239f
	addi %r8, %r29, 0
241:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 241b
	b 240f
239:
	rldicl %r8, %r29, 63, 1
242:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 242b
240:
227:
	li %r6, 21
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 10
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 243f
	addi %r8, %r29, 0
245:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 245b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 144(%r31)
	b 244f
243:
	rldicl %r8, %r29, 63, 1
246:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 246b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 144(%r31)
244:
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 16
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 247f
	addi %r8, %r29, 0
249:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 249b
	b 248f
247:
	rldicl %r8, %r29, 63, 1
250:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 250b
248:
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 251f
	addi %r8, %r29, 0
253:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 253b
	b 252f
251:
	rldicl %r8, %r29, 63, 1
254:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 254b
252:
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	li %r5, 15
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	stw %r0, 0(%r5)
	subf %r11, %r22, %r20
	rldicl %r0, %r11, 1, 63
	li %r3, 0
	subf %r0, %r0, %r3
	and %r11, %r11, %r0
	subf %r11, %r11, %r20
	addi %r11, %r11, 3
	rldicl %r11, %r11, 62, 2
	li %r0, 7
	and %r0, %r20, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r20
	or %r0, %r0, %r3
	xor %r3, %r20, %r22
	or %r0, %r0, %r3
	rldicl %r3, %r20, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 255f
	mflr %r0
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	addi %r10, %r11, 0
	bl {vg_rsa_inv_batch}
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	b 256f
255:
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 8
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	addi %r10, %r11, 0
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
257:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 257b
	li %r6, 2
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	rldicr %r8, %r8, 3, 60
	add %r6, %r6, %r8
	li %r0, 0
	std %r0, 0(%r6)
	li %r4, 2
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	ld %r5, 0(%r4)
	addi %r6, %r5, 0
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	li %r3, 0
	subf %r12, %r6, %r3
	li %r4, 14
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	std %r12, 40(%r4)
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 2
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
258:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 258b
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r11, 0(%r5)
	li %r0, 1
	and %r11, %r11, %r0
	xor %r11, %r11, %r0
	li %r5, 5
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	li %r9, 0
259:
	ld %r0, 0(%r7)
	mulld %r3, %r11, %r0
	mulhdu %r0, %r11, %r0
	ld %r12, 0(%r6)
	addc %r3, %r3, %r12
	addze %r0, %r0
	addc %r3, %r3, %r9
	addze %r9, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 259b
	std %r9, 0(%r5)
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	li %r0, 0
260:
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 260b
	li %r5, 7
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	li %r0, 0
261:
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 261b
	li %r5, 7
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	std %r0, 0(%r5)
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	add %r3, %r8, %r8
	add %r3, %r3, %r8
	addi %r3, %r3, 2
	rldicr %r3, %r3, 15, 48
	add %r10, %r10, %r3
262:
	mflr %r0
	li %r4, 14
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	std %r0, 8(%r4)
	bl {vg_rsa_divsteps59}
	li %r4, 14
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	ld %r0, 8(%r4)
	mtlr %r0
	std %r3, 0(%r4)
	std %r6, 8(%r4)
	std %r7, 16(%r4)
	std %r8, 24(%r4)
	std %r9, 32(%r4)
	li %r3, 11
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	std %r14, 0(%r3)
	std %r15, 8(%r3)
	std %r16, 16(%r3)
	std %r17, 24(%r3)
	std %r18, 32(%r3)
	std %r19, 40(%r3)
	li %r3, 12
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	std %r20, 0(%r3)
	std %r21, 8(%r3)
	std %r22, 16(%r3)
	std %r23, 24(%r3)
	std %r24, 32(%r3)
	std %r25, 40(%r3)
	li %r3, 13
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	std %r26, 0(%r3)
	std %r27, 8(%r3)
	std %r28, 16(%r3)
	li %r14, 14
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	ld %r14, 8(%r14)
	li %r15, 14
	mulld %r15, %r15, %r30
	add %r15, %r15, %r31
	addi %r15, %r15, 160
	ld %r15, 16(%r15)
	li %r16, 14
	mulld %r16, %r16, %r30
	add %r16, %r16, %r31
	addi %r16, %r16, 160
	ld %r16, 24(%r16)
	li %r17, 14
	mulld %r17, %r17, %r30
	add %r17, %r17, %r31
	addi %r17, %r17, 160
	ld %r17, 32(%r17)
	li %r0, 0
	rldicl %r18, %r14, 1, 63
	subf %r18, %r18, %r0
	rldicl %r19, %r15, 1, 63
	subf %r19, %r19, %r0
	rldicl %r20, %r16, 1, 63
	subf %r20, %r20, %r0
	rldicl %r21, %r17, 1, 63
	subf %r21, %r21, %r0
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 5
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r22, 0
	li %r23, 0
	li %r24, 0
	li %r25, 0
	ld %r26, 0(%r5)
	ld %r27, 0(%r6)
	mulld %r3, %r14, %r26
	addc %r22, %r22, %r3
	mulhdu %r3, %r14, %r26
	adde %r23, %r23, %r3
	and %r3, %r18, %r26
	subf %r23, %r3, %r23
	mulld %r3, %r15, %r27
	addc %r22, %r22, %r3
	mulhdu %r3, %r15, %r27
	adde %r23, %r23, %r3
	and %r3, %r19, %r27
	subf %r23, %r3, %r23
	mulld %r3, %r16, %r26
	addc %r24, %r24, %r3
	mulhdu %r3, %r16, %r26
	adde %r25, %r25, %r3
	and %r3, %r20, %r26
	subf %r25, %r3, %r25
	mulld %r3, %r17, %r27
	addc %r24, %r24, %r3
	mulhdu %r3, %r17, %r27
	adde %r25, %r25, %r3
	and %r3, %r21, %r27
	subf %r25, %r3, %r25
	rldicl %r28, %r22, 5, 59
	rldicl %r12, %r24, 5, 59
	addi %r22, %r23, 0
	rldicl %r0, %r23, 1, 63
	li %r23, 0
	subf %r23, %r0, %r23
	addi %r24, %r25, 0
	rldicl %r0, %r25, 1, 63
	li %r25, 0
	subf %r25, %r0, %r25
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
263:
	ld %r26, 8(%r5)
	ld %r27, 8(%r6)
	mulld %r3, %r14, %r26
	addc %r22, %r22, %r3
	mulhdu %r3, %r14, %r26
	adde %r23, %r23, %r3
	and %r3, %r18, %r26
	subf %r23, %r3, %r23
	mulld %r3, %r15, %r27
	addc %r22, %r22, %r3
	mulhdu %r3, %r15, %r27
	adde %r23, %r23, %r3
	and %r3, %r19, %r27
	subf %r23, %r3, %r23
	mulld %r3, %r16, %r26
	addc %r24, %r24, %r3
	mulhdu %r3, %r16, %r26
	adde %r25, %r25, %r3
	and %r3, %r20, %r26
	subf %r25, %r3, %r25
	mulld %r3, %r17, %r27
	addc %r24, %r24, %r3
	mulhdu %r3, %r17, %r27
	adde %r25, %r25, %r3
	and %r3, %r21, %r27
	subf %r25, %r3, %r25
	rldicr %r3, %r22, 5, 58
	add %r3, %r3, %r28
	std %r3, 0(%r5)
	rldicl %r28, %r22, 5, 59
	rldicr %r3, %r24, 5, 58
	add %r3, %r3, %r12
	std %r3, 0(%r6)
	rldicl %r12, %r24, 5, 59
	addi %r22, %r23, 0
	rldicl %r0, %r23, 1, 63
	li %r23, 0
	subf %r23, %r0, %r23
	addi %r24, %r25, 0
	rldicl %r0, %r25, 1, 63
	li %r25, 0
	subf %r25, %r0, %r25
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 263b
	rldicl %r0, %r28, 60, 4
	rldicr %r0, %r0, 5, 58
	subf %r0, %r0, %r28
	std %r0, 0(%r5)
	rldicl %r0, %r12, 60, 4
	rldicr %r0, %r0, 5, 58
	subf %r0, %r0, %r12
	std %r0, 0(%r6)
	li %r14, 14
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	ld %r14, 8(%r14)
	li %r15, 14
	mulld %r15, %r15, %r30
	add %r15, %r15, %r31
	addi %r15, %r15, 160
	ld %r15, 16(%r15)
	li %r16, 14
	mulld %r16, %r16, %r30
	add %r16, %r16, %r31
	addi %r16, %r16, 160
	ld %r16, 24(%r16)
	li %r17, 14
	mulld %r17, %r17, %r30
	add %r17, %r17, %r31
	addi %r17, %r17, 160
	ld %r17, 32(%r17)
	li %r0, 0
	rldicl %r18, %r14, 1, 63
	subf %r18, %r18, %r0
	rldicl %r19, %r15, 1, 63
	subf %r19, %r19, %r0
	rldicl %r20, %r16, 1, 63
	subf %r20, %r20, %r0
	rldicl %r21, %r17, 1, 63
	subf %r21, %r21, %r0
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 7
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r22, 0
	li %r23, 0
	li %r24, 0
	li %r25, 0
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r4, 14
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	ld %r4, 40(%r4)
	li %r9, 0
	li %r11, 0
	ld %r26, 0(%r5)
	ld %r27, 0(%r6)
	mulld %r3, %r14, %r26
	addc %r22, %r22, %r3
	mulhdu %r3, %r14, %r26
	adde %r23, %r23, %r3
	and %r3, %r18, %r26
	subf %r23, %r3, %r23
	mulld %r3, %r15, %r27
	addc %r22, %r22, %r3
	mulhdu %r3, %r15, %r27
	adde %r23, %r23, %r3
	and %r3, %r19, %r27
	subf %r23, %r3, %r23
	mulld %r3, %r16, %r26
	addc %r24, %r24, %r3
	mulhdu %r3, %r16, %r26
	adde %r25, %r25, %r3
	and %r3, %r20, %r26
	subf %r25, %r3, %r25
	mulld %r3, %r17, %r27
	addc %r24, %r24, %r3
	mulhdu %r3, %r17, %r27
	adde %r25, %r25, %r3
	and %r3, %r21, %r27
	subf %r25, %r3, %r25
	mulld %r28, %r22, %r4
	mulld %r12, %r24, %r4
	ld %r4, 0(%r7)
	mulld %r3, %r28, %r4
	addc %r3, %r3, %r22
	mulhdu %r0, %r28, %r4
	addze %r0, %r0
	addc %r22, %r3, %r9
	addze %r9, %r0
	mulld %r3, %r12, %r4
	addc %r3, %r3, %r24
	mulhdu %r0, %r12, %r4
	addze %r0, %r0
	addc %r24, %r3, %r11
	addze %r11, %r0
	addi %r22, %r23, 0
	rldicl %r0, %r23, 1, 63
	li %r23, 0
	subf %r23, %r0, %r23
	addi %r24, %r25, 0
	rldicl %r0, %r25, 1, 63
	li %r25, 0
	subf %r25, %r0, %r25
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	beq %cr0, 264f
265:
	ld %r26, 8(%r5)
	ld %r27, 8(%r6)
	mulld %r3, %r14, %r26
	addc %r22, %r22, %r3
	mulhdu %r3, %r14, %r26
	adde %r23, %r23, %r3
	and %r3, %r18, %r26
	subf %r23, %r3, %r23
	mulld %r3, %r15, %r27
	addc %r22, %r22, %r3
	mulhdu %r3, %r15, %r27
	adde %r23, %r23, %r3
	and %r3, %r19, %r27
	subf %r23, %r3, %r23
	mulld %r3, %r16, %r26
	addc %r24, %r24, %r3
	mulhdu %r3, %r16, %r26
	adde %r25, %r25, %r3
	and %r3, %r20, %r26
	subf %r25, %r3, %r25
	mulld %r3, %r17, %r27
	addc %r24, %r24, %r3
	mulhdu %r3, %r17, %r27
	adde %r25, %r25, %r3
	and %r3, %r21, %r27
	subf %r25, %r3, %r25
	ld %r4, 8(%r7)
	mulld %r3, %r28, %r4
	addc %r3, %r3, %r22
	mulhdu %r0, %r28, %r4
	addze %r0, %r0
	addc %r22, %r3, %r9
	addze %r9, %r0
	std %r22, 0(%r5)
	mulld %r3, %r12, %r4
	addc %r3, %r3, %r24
	mulhdu %r0, %r12, %r4
	addze %r0, %r0
	addc %r24, %r3, %r11
	addze %r11, %r0
	std %r24, 0(%r6)
	addi %r22, %r23, 0
	rldicl %r0, %r23, 1, 63
	li %r23, 0
	subf %r23, %r0, %r23
	addi %r24, %r25, 0
	rldicl %r0, %r25, 1, 63
	li %r25, 0
	subf %r25, %r0, %r25
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 265b
264:
	ld %r26, 8(%r5)
	ld %r27, 8(%r6)
	mulld %r3, %r14, %r26
	addc %r22, %r22, %r3
	mulhdu %r3, %r14, %r26
	adde %r23, %r23, %r3
	and %r3, %r18, %r26
	subf %r23, %r3, %r23
	mulld %r3, %r15, %r27
	addc %r22, %r22, %r3
	mulhdu %r3, %r15, %r27
	adde %r23, %r23, %r3
	and %r3, %r19, %r27
	subf %r23, %r3, %r23
	mulld %r3, %r16, %r26
	addc %r24, %r24, %r3
	mulhdu %r3, %r16, %r26
	adde %r25, %r25, %r3
	and %r3, %r20, %r26
	subf %r25, %r3, %r25
	mulld %r3, %r17, %r27
	addc %r24, %r24, %r3
	mulhdu %r3, %r17, %r27
	adde %r25, %r25, %r3
	and %r3, %r21, %r27
	subf %r25, %r3, %r25
	rldicl %r3, %r22, 1, 63
	li %r4, 0
	subf %r3, %r3, %r4
	addc %r22, %r22, %r9
	addze %r3, %r3
	std %r22, 0(%r5)
	std %r3, 8(%r5)
	rldicl %r3, %r24, 1, 63
	subf %r3, %r3, %r4
	addc %r24, %r24, %r11
	addze %r3, %r3
	std %r24, 0(%r6)
	std %r3, 8(%r6)
	li %r3, 11
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	ld %r14, 0(%r3)
	ld %r15, 8(%r3)
	ld %r16, 16(%r3)
	ld %r17, 24(%r3)
	ld %r18, 32(%r3)
	ld %r19, 40(%r3)
	li %r3, 12
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	ld %r20, 0(%r3)
	ld %r21, 8(%r3)
	ld %r22, 16(%r3)
	ld %r23, 24(%r3)
	ld %r24, 32(%r3)
	ld %r25, 40(%r3)
	li %r3, 13
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	ld %r26, 0(%r3)
	ld %r27, 8(%r3)
	ld %r28, 16(%r3)
	addi %r10, %r10, -32768
	rldicl %r3, %r10, 49, 15
	cmpldi %cr0, %r3, 0
	bne %cr0, 262b
	li %r11, 1
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	li %r9, 0
266:
	ld %r0, 0(%r7)
	mulld %r3, %r11, %r0
	mulhdu %r0, %r11, %r0
	ld %r12, 0(%r6)
	addc %r3, %r3, %r12
	addze %r0, %r0
	addc %r3, %r3, %r9
	addze %r9, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 266b
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	rldicr %r8, %r8, 3, 60
	add %r6, %r6, %r8
	ld %r9, 0(%r6)
	rldicl %r9, %r9, 1, 63
	li %r0, 0
	subf %r9, %r9, %r0
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 13
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
267:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 267b
	li %r5, 11
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	subfc %r0, %r8, %r8
268:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 268b
	li %r9, 0
	adde %r9, %r9, %r9
	addi %r9, %r9, -1
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 11
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 6
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
269:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 269b
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 2
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 6
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	subfc %r0, %r8, %r8
270:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 270b
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	rldicr %r8, %r8, 3, 60
	add %r6, %r6, %r8
	ld %r9, 0(%r6)
	rldicl %r9, %r9, 1, 63
	li %r0, 0
	subf %r9, %r9, %r0
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 13
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
271:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 271b
	li %r5, 11
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	subfc %r0, %r8, %r8
272:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 272b
	li %r9, 0
	adde %r9, %r9, %r9
	addi %r9, %r9, -1
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 11
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 6
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
273:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 273b
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
274:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 274b
	li %r5, 11
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 4
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	subfc %r0, %r8, %r8
275:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 275b
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	rldicr %r8, %r8, 3, 60
	add %r6, %r6, %r8
	ld %r9, 0(%r6)
	rldicl %r9, %r9, 1, 63
	li %r0, 0
	subf %r9, %r9, %r0
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 11
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
276:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 276b
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
277:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 277b
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
278:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 278b
256:
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 279f
	addi %r8, %r29, 0
281:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 281b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 148(%r31)
	b 280f
279:
	rldicl %r8, %r29, 63, 1
282:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 282b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 148(%r31)
280:
	lwz %r0, 136(%r31)
	lwz %r3, 140(%r31)
	and %r0, %r0, %r3
	stw %r0, 152(%r31)
	lwz %r0, 152(%r31)
	lwz %r3, 144(%r31)
	and %r0, %r0, %r3
	stw %r0, 152(%r31)
	lwz %r0, 152(%r31)
	lwz %r3, 148(%r31)
	and %r0, %r0, %r3
	stw %r0, 152(%r31)
	li %r0, 7
	and %r0, %r20, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r20
	or %r0, %r0, %r3
	xor %r3, %r20, %r22
	or %r0, %r0, %r3
	rldicl %r3, %r20, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 283f
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 24
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 285f
	addi %r8, %r29, 0
287:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 287b
	b 286f
285:
	rldicl %r8, %r29, 63, 1
288:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 288b
286:
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 289f
	addi %r8, %r29, 0
291:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 291b
	b 290f
289:
	rldicl %r8, %r29, 63, 1
292:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 292b
290:
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	rldicl %r0, %r0, 63, 1
	rldicr %r0, %r0, 1, 62
	stw %r0, 0(%r5)
	addi %r12, %r20, 0
	addi %r12, %r12, 7
	rldicl %r12, %r12, 61, 3
	rldicr %r12, %r12, 1, 62
	subf %r0, %r12, %r29
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	beq %cr0, 293f
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
295:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 295b
	rldicr %r4, %r29, 5, 58
296:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 297f
	addi %r8, %r29, 0
299:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 299b
	b 298f
297:
	rldicl %r8, %r29, 63, 1
2100:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2100b
298:
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2101f
	addi %r8, %r29, 1
2103:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2103b
	b 2102f
2101:
	rldicl %r8, %r29, 63, 1
2104:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2104b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
2102:
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 20
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2105f
	addi %r8, %r29, 1
	li %r9, 0
2107:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subf %r0, %r3, %r0
	subf %r0, %r9, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2107b
	b 2106f
2105:
	rldicl %r8, %r29, 63, 1
	subfc %r0, %r8, %r8
2108:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2108b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
2106:
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2109f
	addi %r8, %r29, 1
2111:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2111b
	b 2110f
2109:
	rldicl %r8, %r29, 63, 1
2112:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2112b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
2110:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 296b
	b 294f
293:
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
2113:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2113b
	rldicr %r4, %r29, 5, 58
2114:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2115f
	addi %r8, %r29, 0
2117:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2117b
	b 2116f
2115:
	rldicl %r8, %r29, 63, 1
2118:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2118b
2116:
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r8, %r12, 63, 1
2119:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2119b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 20
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicl %r8, %r12, 63, 1
	subfc %r0, %r8, %r8
2120:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2120b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicl %r8, %r12, 63, 1
2121:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2121b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2114b
294:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 24
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2122f
	addi %r8, %r29, 0
2124:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2124b
	b 2123f
2122:
	rldicl %r8, %r29, 63, 1
2125:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2125b
2123:
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 16
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2126f
	addi %r8, %r29, 0
2128:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2128b
	b 2127f
2126:
	rldicl %r8, %r29, 63, 1
2129:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2129b
2127:
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	rldicl %r0, %r0, 63, 1
	rldicr %r0, %r0, 1, 62
	stw %r0, 0(%r5)
	addi %r12, %r22, 0
	addi %r12, %r12, 7
	rldicl %r12, %r12, 61, 3
	rldicr %r12, %r12, 1, 62
	subf %r0, %r12, %r29
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	beq %cr0, 2130f
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
2132:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2132b
	rldicr %r4, %r29, 5, 58
2133:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2134f
	addi %r8, %r29, 0
2136:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2136b
	b 2135f
2134:
	rldicl %r8, %r29, 63, 1
2137:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2137b
2135:
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2138f
	addi %r8, %r29, 1
2140:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2140b
	b 2139f
2138:
	rldicl %r8, %r29, 63, 1
2141:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2141b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
2139:
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 23
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 20
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2142f
	addi %r8, %r29, 1
	li %r9, 0
2144:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subf %r0, %r3, %r0
	subf %r0, %r9, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2144b
	b 2143f
2142:
	rldicl %r8, %r29, 63, 1
	subfc %r0, %r8, %r8
2145:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2145b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
2143:
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 23
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2146f
	addi %r8, %r29, 1
2148:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2148b
	b 2147f
2146:
	rldicl %r8, %r29, 63, 1
2149:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2149b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
2147:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2133b
	b 2131f
2130:
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
2150:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2150b
	rldicr %r4, %r29, 5, 58
2151:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2152f
	addi %r8, %r29, 0
2154:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2154b
	b 2153f
2152:
	rldicl %r8, %r29, 63, 1
2155:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2155b
2153:
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r8, %r12, 63, 1
2156:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2156b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 23
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 20
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicl %r8, %r12, 63, 1
	subfc %r0, %r8, %r8
2157:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2157b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 23
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicl %r8, %r12, 63, 1
2158:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2158b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2151b
2131:
	b 284f
283:
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
2159:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2159b
	li %r6, 3
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r3, %r29, 62, 2
	rldicr %r4, %r3, 4, 59
	subf %r4, %r3, %r4
	addi %r4, %r4, 10
	li %r0, 63
	and %r7, %r4, %r0
	rldicl %r4, %r4, 58, 6
	rldicr %r4, %r4, 3, 60
	add %r5, %r5, %r4
	addi %r8, %r3, 1
	li %r9, 0
	li %r12, 1
	cmpldi %cr0, %r7, 0
	beq %cr0, 2160f
2161:
	add %r12, %r12, %r12
	addi %r7, %r7, -1
	cmpldi %cr0, %r7, 0
	bne %cr0, 2161b
2160:
2162:
	ld %r0, 0(%r6)
	mulhdu %r3, %r0, %r12
	mulld %r0, %r0, %r12
	or %r0, %r0, %r9
	std %r0, 0(%r5)
	addi %r9, %r3, 0
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2162b
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
2163:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2163b
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 8
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2164f
	addi %r8, %r29, 0
2166:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2166b
	b 2165f
2164:
	rldicl %r8, %r29, 63, 1
2167:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2167b
2165:
	li %r10, 4
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r12, %r11, 2, 61
	add %r12, %r12, %r10
	addi %r12, %r12, -8
	ld %r0, 0(%r12)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r6, 1
	xor %r3, %r3, %r6
	add %r0, %r0, %r3
	std %r0, 0(%r12)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 3
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2168:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2168b
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 19
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r0, %r29, 1, 62
	add %r6, %r6, %r0
	addi %r6, %r6, 8
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
2169:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2169b
	li %r10, 4
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 5
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2170:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2170b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2171:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2171b
	std %r18, 16(%r9)
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 19
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicr %r0, %r11, 2, 61
	add %r8, %r8, %r0
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
2172:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2173:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2173b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2174:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2174b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2172b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2175f
	addi %r8, %r29, 0
2177:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2177b
	b 2176f
2175:
	rldicl %r8, %r29, 63, 1
2178:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2178b
2176:
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	rldicl %r0, %r0, 63, 1
	rldicr %r0, %r0, 1, 62
	stw %r0, 0(%r5)
	li %r10, 20
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r12, %r11, 2, 61
	add %r12, %r12, %r10
	addi %r12, %r12, -8
	ld %r0, 0(%r12)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r6, 1
	xor %r3, %r3, %r6
	add %r0, %r0, %r3
	std %r0, 0(%r12)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 22
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2179:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2179b
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 24
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r0, %r29, 1, 62
	add %r6, %r6, %r0
	addi %r6, %r6, 8
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
2180:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2180b
	li %r10, 20
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 21
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2181:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2181b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2182:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2182b
	std %r18, 16(%r9)
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 24
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicr %r0, %r11, 2, 61
	add %r8, %r8, %r0
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
2183:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2184:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2184b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2185:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2185b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2183b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 16
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2186f
	addi %r8, %r29, 0
2188:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2188b
	b 2187f
2186:
	rldicl %r8, %r29, 63, 1
2189:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2189b
2187:
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	rldicl %r0, %r0, 63, 1
	rldicr %r0, %r0, 1, 62
	stw %r0, 0(%r5)
	li %r10, 20
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r12, %r11, 2, 61
	add %r12, %r12, %r10
	addi %r12, %r12, -8
	ld %r0, 0(%r12)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r6, 1
	xor %r3, %r3, %r6
	add %r0, %r0, %r3
	std %r0, 0(%r12)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 23
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2190:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2190b
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 24
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r0, %r29, 1, 62
	add %r6, %r6, %r0
	addi %r6, %r6, 8
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
2191:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2191b
	li %r10, 20
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 21
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2192:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2192b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2193:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2193b
	std %r18, 16(%r9)
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 24
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicr %r0, %r11, 2, 61
	add %r8, %r8, %r0
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
2194:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2195:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2195b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2196:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2196b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2194b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
284:
	addi %r5, %r14, 0
	addi %r8, %r20, 0
	lwz %r9, 152(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2197:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2197b
	addi %r5, %r15, 0
	addi %r8, %r22, 0
	lwz %r9, 152(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 23
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2198:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2198b
	addi %r5, %r16, 0
	addi %r8, %r20, 0
	lwz %r9, 152(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 3
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2199:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2199b
	lwz %r3, 152(%r31)
25:
	ld %r14, 0(%r31)
	ld %r15, 8(%r31)
	ld %r16, 16(%r31)
	ld %r17, 24(%r31)
	ld %r18, 32(%r31)
	ld %r19, 40(%r31)
	ld %r20, 48(%r31)
	ld %r21, 56(%r31)
	ld %r22, 64(%r31)
	ld %r23, 72(%r31)
	ld %r24, 80(%r31)
	ld %r29, 88(%r31)
	ld %r30, 96(%r31)
	ld %r31, 104(%r31)
	li %r0, 0
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	blr

vg_rsa_check_key:
	addi %r11, %r1, 160
	ld %r11, 0(%r11)
	std %r14, 0(%r11)
	std %r15, 8(%r11)
	std %r16, 16(%r11)
	std %r17, 24(%r11)
	std %r18, 32(%r11)
	std %r19, 40(%r11)
	std %r20, 48(%r11)
	std %r21, 56(%r11)
	std %r22, 64(%r11)
	std %r23, 72(%r11)
	std %r24, 80(%r11)
	std %r26, 88(%r11)
	std %r29, 96(%r11)
	std %r30, 104(%r11)
	std %r31, 112(%r11)
	addi %r31, %r11, 0
	addi %r14, %r3, 0
	addi %r15, %r4, 0
	addi %r16, %r7, 0
	addi %r17, %r8, 0
	addi %r18, %r9, 0
	addi %r19, %r10, 0
	addi %r7, %r5, 0
	addi %r8, %r6, 0
	li %r24, 0
20:
	lbz %r0, 0(%r7)
	rldicr %r24, %r24, 8, 55
	or %r24, %r24, %r0
	rldicl %r3, %r24, 31, 33
	li %r4, 0
	subf %r3, %r3, %r4
	rldicl %r3, %r3, 1, 63
	subf %r3, %r3, %r4
	li %r4, 1
	rldicr %r4, %r4, 33, 30
	xor %r0, %r24, %r4
	and %r0, %r0, %r3
	xor %r24, %r24, %r0
	addi %r7, %r7, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 20b
	li %r4, 1
	and %r0, %r24, %r4
	addi %r3, %r24, -3
	rldicl %r3, %r3, 1, 63
	xor %r3, %r3, %r4
	and %r0, %r0, %r3
	rldicr %r3, %r4, 33, 30
	subf %r3, %r3, %r24
	rldicl %r3, %r3, 1, 63
	and %r0, %r0, %r3
	li %r3, 0
	subf %r26, %r0, %r3
	rldicr %r24, %r24, 31, 32
	cmpldi %cr0, %r26, 0
	beq %cr0, 21f
	addi %r20, %r1, 96
	ld %r20, 0(%r20)
	addi %r21, %r1, 104
	ld %r21, 0(%r21)
	addi %r22, %r1, 112
	ld %r22, 0(%r22)
	addi %r23, %r1, 128
	ld %r23, 0(%r23)
	addi %r26, %r1, 144
	ld %r26, 0(%r26)
	addi %r9, %r14, 0
	addi %r10, %r15, 0
	add %r11, %r9, %r10
	addi %r11, %r11, -1
	lbz %r0, 0(%r11)
	li %r12, 1
	and %r0, %r0, %r12
	xor %r0, %r0, %r12
	lbz %r11, 0(%r9)
	cmpldi %cr0, %r11, 0
	beq %cr0, 23f
	b 24f
23:
	li %r0, 1
24:
	addi %r12, %r10, -64
	cmpldi %cr0, %r12, 0
	beq %cr0, 25f
	b 26f
25:
	rldicl %r11, %r11, 57, 7
	li %r12, 1
	xor %r11, %r11, %r12
	or %r0, %r0, %r11
26:
	cmpldi %cr0, %r0, 0
	beq %cr0, 27f
	li %r3, 0
	b 28f
27:
	addi %r29, %r15, 3
	rldicl %r29, %r29, 62, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r8, 24
	mulld %r8, %r8, %r30
	rldicl %r8, %r8, 62, 2
	addi %r5, %r31, 160
	li %r0, 0
29:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 29b
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r0, %r24, 33, 31
	stw %r0, 0(%r5)
	rldicl %r0, %r0, 32, 32
	stw %r0, 4(%r5)
	addi %r6, %r14, 0
	addi %r8, %r15, 0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
210:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 210b
	addi %r6, %r16, 0
	addi %r8, %r17, 0
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
211:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 211b
	addi %r6, %r18, 0
	addi %r8, %r19, 0
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
212:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 212b
	addi %r6, %r20, 0
	addi %r8, %r21, 0
	li %r5, 5
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
213:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 213b
	addi %r6, %r22, 0
	addi %r8, %r19, 0
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
214:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 214b
	addi %r6, %r23, 0
	addi %r8, %r21, 0
	li %r5, 7
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
215:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 215b
	addi %r6, %r26, 0
	addi %r8, %r19, 0
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
216:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 216b
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	stw %r0, 0(%r5)
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	li %r0, 7
	and %r0, %r19, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r19
	or %r0, %r0, %r3
	xor %r3, %r19, %r21
	or %r0, %r0, %r3
	rldicl %r3, %r19, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 217f
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 0
	li %r0, 0
219:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 219b
	li %r10, 4
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	addi %r4, %r19, 3
	rldicl %r4, %r4, 62, 2
	addi %r12, %r29, 0
220:
	lwz %r11, 0(%r10)
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 5
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
221:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 221b
	addi %r10, %r10, 4
	addi %r12, %r12, -1
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 220b
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 222f
	addi %r8, %r29, 0
224:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 224b
	b 223f
222:
	rldicl %r8, %r29, 63, 1
225:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 225b
223:
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r0, %r29, 2, 61
	add %r5, %r5, %r0
	li %r3, 0
	stw %r3, 0(%r5)
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r0
	stw %r3, 0(%r5)
	li %r10, 14
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	stw %r12, 0(%r5)
	addi %r12, %r19, 3
	rldicl %r12, %r12, 62, 2
	addi %r12, %r12, 1
	li %r10, 2
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
226:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 226b
	addi %r4, %r29, 0
227:
	lwz %r11, 0(%r10)
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 1
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
228:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 228b
	stw %r9, 0(%r5)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r3, 0(%r5)
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	mulld %r11, %r0, %r3
	rlwinm %r11, %r11, 0, 0, 31
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
229:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 229b
	lwz %r0, 0(%r5)
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r6, %r5, 4
	addi %r8, %r12, 0
230:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 230b
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r0, %r12, 2, 61
	add %r5, %r5, %r0
	li %r0, 0
	stw %r0, 0(%r5)
	addi %r10, %r10, 4
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 227b
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
231:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subf %r0, %r3, %r0
	subf %r0, %r9, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 231b
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 19
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 13
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r0, 0
	subf %r9, %r9, %r0
232:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 232b
	b 218f
217:
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 0
	li %r0, 0
233:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 233b
	li %r10, 4
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	addi %r4, %r19, 3
	rldicl %r4, %r4, 62, 2
	addi %r12, %r4, 0
234:
	lwz %r11, 0(%r10)
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 5
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
235:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 235b
	stw %r9, 0(%r5)
	addi %r10, %r10, 4
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 234b
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 236f
	addi %r8, %r29, 0
238:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 238b
	b 237f
236:
	rldicl %r8, %r29, 63, 1
239:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 239b
237:
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 240f
	addi %r8, %r29, 0
242:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 242b
	b 241f
240:
	rldicl %r8, %r29, 63, 1
243:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 243b
241:
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
218:
	li %r6, 12
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 244f
	addi %r8, %r29, 0
246:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 246b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
	b 245f
244:
	rldicl %r8, %r29, 63, 1
247:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 247b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
245:
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 0
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 248f
	addi %r8, %r29, 0
250:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 250b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
	b 249f
248:
	rldicl %r8, %r29, 63, 1
251:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 251b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
249:
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	li %r5, 10
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 252f
	addi %r8, %r29, 0
254:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 254b
	b 253f
252:
	rldicl %r8, %r29, 63, 1
255:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 255b
253:
	li %r5, 10
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	rldicl %r0, %r0, 63, 1
	rldicr %r0, %r0, 1, 62
	stw %r0, 0(%r5)
	li %r5, 11
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 5
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 256f
	addi %r8, %r29, 0
258:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 258b
	b 257f
256:
	rldicl %r8, %r29, 63, 1
259:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 259b
257:
	li %r5, 11
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	rldicl %r0, %r0, 63, 1
	rldicr %r0, %r0, 1, 62
	stw %r0, 0(%r5)
	mflr %r10
	li %r5, 23
	li %r6, 6
	li %r7, 10
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 136(%r31)
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	li %r0, 7
	and %r0, %r19, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r19
	or %r0, %r0, %r3
	xor %r3, %r19, %r21
	or %r0, %r0, %r3
	rldicl %r3, %r19, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 260f
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 3
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 262f
	addi %r8, %r29, 0
264:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 264b
	b 263f
262:
	rldicl %r8, %r29, 63, 1
265:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 265b
263:
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 266f
	addi %r8, %r29, 0
268:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 268b
	b 267f
266:
	rldicl %r8, %r29, 63, 1
269:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 269b
267:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 270f
	addi %r8, %r29, 0
272:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 272b
	b 271f
270:
	rldicl %r8, %r29, 63, 1
273:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 273b
271:
	li %r4, 33
274:
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 128(%r31)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 17
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 128(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 275f
	addi %r8, %r29, 0
277:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 277b
	b 276f
275:
	rldicl %r8, %r29, 63, 1
278:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 278b
276:
	mflr %r10
	li %r5, 20
	li %r6, 0
	li %r7, 19
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 21
	li %r6, 18
	li %r7, 20
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 22
	li %r6, 21
	li %r7, 10
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 132(%r31)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 132(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 279f
	addi %r8, %r29, 0
281:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 281b
	b 280f
279:
	rldicl %r8, %r29, 63, 1
282:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 282b
280:
	mflr %r10
	li %r5, 20
	li %r6, 0
	li %r7, 17
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 21
	li %r6, 17
	li %r7, 20
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 22
	li %r6, 21
	li %r7, 10
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 132(%r31)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 132(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 283f
	addi %r8, %r29, 0
285:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 285b
	b 284f
283:
	rldicl %r8, %r29, 63, 1
286:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 286b
284:
	li %r9, 0
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 287f
	addi %r8, %r29, 0
289:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 289b
	b 288f
287:
	rldicl %r8, %r29, 63, 1
290:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 290b
288:
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 274b
	b 261f
260:
	li %r4, 8
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 0
	li %r0, 0
291:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 291b
	li %r10, 3
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	addi %r4, %r4, 3
	rldicl %r4, %r4, 62, 2
	addi %r12, %r29, 0
292:
	lwz %r11, 0(%r10)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 3
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 6
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
293:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 293b
	addi %r10, %r10, 4
	addi %r12, %r12, -1
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 292b
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 294f
	addi %r8, %r29, 0
296:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 296b
	b 295f
294:
	rldicl %r8, %r29, 63, 1
297:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 297b
295:
	li %r10, 16
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r12, %r11, 2, 61
	add %r12, %r12, %r10
	addi %r12, %r12, -8
	ld %r0, 0(%r12)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r6, 1
	xor %r3, %r3, %r6
	add %r0, %r0, %r3
	std %r0, 0(%r12)
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 18
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
298:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 298b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	addi %r6, %r6, 16
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
299:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 299b
	li %r10, 16
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 15
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2100:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2100b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2101:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2101b
	std %r18, 16(%r9)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 17
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	addi %r8, %r8, 8
	li %r4, 2
2102:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2103:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2103b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2104:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2104b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2102b
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
261:
	li %r6, 18
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 1
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2105f
	addi %r8, %r29, 0
2107:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2107b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
	b 2106f
2105:
	rldicl %r8, %r29, 63, 1
2108:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2108b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
2106:
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	mflr %r10
	li %r5, 23
	li %r6, 7
	li %r7, 11
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 136(%r31)
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	li %r0, 7
	and %r0, %r19, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r19
	or %r0, %r0, %r3
	xor %r3, %r19, %r21
	or %r0, %r0, %r3
	rldicl %r3, %r19, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 2109f
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 3
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2111f
	addi %r8, %r29, 0
2113:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2113b
	b 2112f
2111:
	rldicl %r8, %r29, 63, 1
2114:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2114b
2112:
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 7
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2115f
	addi %r8, %r29, 0
2117:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2117b
	b 2116f
2115:
	rldicl %r8, %r29, 63, 1
2118:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2118b
2116:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2119f
	addi %r8, %r29, 0
2121:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2121b
	b 2120f
2119:
	rldicl %r8, %r29, 63, 1
2122:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2122b
2120:
	li %r4, 33
2123:
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 128(%r31)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 17
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 128(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2124f
	addi %r8, %r29, 0
2126:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2126b
	b 2125f
2124:
	rldicl %r8, %r29, 63, 1
2127:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2127b
2125:
	mflr %r10
	li %r5, 20
	li %r6, 0
	li %r7, 19
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 21
	li %r6, 18
	li %r7, 20
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 22
	li %r6, 21
	li %r7, 11
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 132(%r31)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 132(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2128f
	addi %r8, %r29, 0
2130:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2130b
	b 2129f
2128:
	rldicl %r8, %r29, 63, 1
2131:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2131b
2129:
	mflr %r10
	li %r5, 20
	li %r6, 0
	li %r7, 17
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 21
	li %r6, 17
	li %r7, 20
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 22
	li %r6, 21
	li %r7, 11
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 132(%r31)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 132(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2132f
	addi %r8, %r29, 0
2134:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2134b
	b 2133f
2132:
	rldicl %r8, %r29, 63, 1
2135:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2135b
2133:
	li %r9, 0
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2136f
	addi %r8, %r29, 0
2138:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2138b
	b 2137f
2136:
	rldicl %r8, %r29, 63, 1
2139:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2139b
2137:
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2123b
	b 2110f
2109:
	li %r4, 8
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 0
	li %r0, 0
2140:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2140b
	li %r10, 3
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	addi %r4, %r4, 3
	rldicl %r4, %r4, 62, 2
	addi %r12, %r29, 0
2141:
	lwz %r11, 0(%r10)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 3
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 7
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
2142:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2142b
	addi %r10, %r10, 4
	addi %r12, %r12, -1
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2141b
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 11
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2143f
	addi %r8, %r29, 0
2145:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2145b
	b 2144f
2143:
	rldicl %r8, %r29, 63, 1
2146:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2146b
2144:
	li %r10, 16
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r12, %r11, 2, 61
	add %r12, %r12, %r10
	addi %r12, %r12, -8
	ld %r0, 0(%r12)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r6, 1
	xor %r3, %r3, %r6
	add %r0, %r0, %r3
	std %r0, 0(%r12)
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 18
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2147:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2147b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	addi %r6, %r6, 16
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
2148:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2148b
	li %r10, 16
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 15
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2149:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2149b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2150:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2150b
	std %r18, 16(%r9)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 17
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	addi %r8, %r8, 8
	li %r4, 2
2151:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2152:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2152b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2153:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2153b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2151b
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
2110:
	li %r6, 18
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 1
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2154f
	addi %r8, %r29, 0
2156:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2156b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
	b 2155f
2154:
	rldicl %r8, %r29, 63, 1
2157:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2157b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
2155:
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	mflr %r10
	li %r5, 23
	li %r6, 8
	li %r7, 4
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 136(%r31)
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	li %r0, 7
	and %r0, %r19, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r19
	or %r0, %r0, %r3
	xor %r3, %r19, %r21
	or %r0, %r0, %r3
	rldicl %r3, %r19, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 2158f
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r0, %r29, 2, 61
	add %r5, %r5, %r0
	li %r3, 0
	stw %r3, 0(%r5)
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r0
	stw %r3, 0(%r5)
	li %r10, 14
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	stw %r12, 0(%r5)
	addi %r12, %r19, 3
	rldicl %r12, %r12, 62, 2
	addi %r12, %r12, 1
	li %r10, 5
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
2160:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2160b
	addi %r4, %r21, 3
	rldicl %r4, %r4, 62, 2
2161:
	lwz %r11, 0(%r10)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 18
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 8
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
2162:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2162b
	stw %r9, 0(%r5)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r3, 0(%r5)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	mulld %r11, %r0, %r3
	rlwinm %r11, %r11, 0, 0, 31
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 18
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
2163:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2163b
	lwz %r0, 0(%r5)
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r6, %r5, 4
	addi %r8, %r12, 0
2164:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2164b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r0, %r12, 2, 61
	add %r5, %r5, %r0
	li %r0, 0
	stw %r0, 0(%r5)
	addi %r10, %r10, 4
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2161b
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 18
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
2165:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subf %r0, %r3, %r0
	subf %r0, %r9, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2165b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 19
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 18
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r0, 0
	subf %r9, %r9, %r0
2166:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2166b
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r0, %r29, 2, 61
	add %r5, %r5, %r0
	li %r3, 0
	stw %r3, 0(%r5)
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r0
	stw %r3, 0(%r5)
	li %r10, 14
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	ld %r0, 0(%r10)
	ld %r12, 0(%r10)
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	mulld %r3, %r0, %r12
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r12, %r12, %r3
	li %r3, 0
	subf %r12, %r12, %r3
	rldicr %r12, %r12, 32, 31
	rldicl %r12, %r12, 32, 32
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	stw %r12, 0(%r5)
	addi %r12, %r19, 3
	rldicl %r12, %r12, 62, 2
	addi %r12, %r12, 1
	li %r10, 1
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
2167:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2167b
	addi %r4, %r21, 3
	rldicl %r4, %r4, 62, 2
2168:
	lwz %r11, 0(%r10)
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 16
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 1
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
2169:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2169b
	stw %r9, 0(%r5)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r3, 0(%r5)
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	mulld %r11, %r0, %r3
	rlwinm %r11, %r11, 0, 0, 31
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 16
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
2170:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2170b
	lwz %r0, 0(%r5)
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r6, %r5, 4
	addi %r8, %r12, 0
2171:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2171b
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r0, %r12, 2, 61
	add %r5, %r5, %r0
	li %r0, 0
	stw %r0, 0(%r5)
	addi %r10, %r10, 4
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2168b
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 16
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
2172:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subf %r0, %r3, %r0
	subf %r0, %r9, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2172b
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 19
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 16
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r0, 0
	subf %r9, %r9, %r0
2173:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2173b
	b 2159f
2158:
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 0
	li %r0, 0
2174:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2174b
	li %r10, 5
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	addi %r4, %r19, 3
	rldicl %r4, %r4, 62, 2
	addi %r12, %r4, 0
2175:
	lwz %r11, 0(%r10)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 5
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 8
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	addi %r8, %r12, 0
	li %r9, 0
2176:
	lwz %r0, 0(%r7)
	mulld %r0, %r11, %r0
	lwz %r3, 0(%r6)
	add %r0, %r0, %r3
	add %r0, %r0, %r9
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 32, 32
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2176b
	stw %r9, 0(%r5)
	addi %r10, %r10, 4
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2175b
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2177f
	addi %r8, %r29, 0
2179:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2179b
	b 2178f
2177:
	rldicl %r8, %r29, 63, 1
2180:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2180b
2178:
	li %r10, 16
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r12, %r11, 2, 61
	add %r12, %r12, %r10
	addi %r12, %r12, -8
	ld %r0, 0(%r12)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r6, 1
	xor %r3, %r3, %r6
	add %r0, %r0, %r3
	std %r0, 0(%r12)
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 18
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2181:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2181b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r0, %r29, 1, 62
	add %r6, %r6, %r0
	addi %r6, %r6, 8
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
2182:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2182b
	li %r10, 16
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 15
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2183:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2183b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2184:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2184b
	std %r18, 16(%r9)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 17
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicr %r0, %r11, 2, 61
	add %r8, %r8, %r0
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
2185:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2186:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2186b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2187:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2187b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2185b
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2188f
	addi %r8, %r29, 0
2190:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2190b
	b 2189f
2188:
	rldicl %r8, %r29, 63, 1
2191:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2191b
2189:
2159:
	li %r6, 18
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 16
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2192f
	addi %r8, %r29, 0
2194:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2194b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
	b 2193f
2192:
	rldicl %r8, %r29, 63, 1
2195:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2195b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
2193:
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	mflr %r10
	li %r5, 23
	li %r6, 9
	li %r7, 2
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 136(%r31)
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	li %r0, 7
	and %r0, %r19, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r19
	or %r0, %r0, %r3
	xor %r3, %r19, %r21
	or %r0, %r0, %r3
	rldicl %r3, %r19, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 2196f
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 9
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2198f
	addi %r8, %r29, 0
2200:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2200b
	b 2199f
2198:
	rldicl %r8, %r29, 63, 1
2201:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2201b
2199:
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2202f
	addi %r8, %r29, 0
2204:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2204b
	b 2203f
2202:
	rldicl %r8, %r29, 63, 1
2205:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2205b
2203:
	addi %r12, %r19, 0
	addi %r12, %r12, 7
	rldicl %r12, %r12, 61, 3
	rldicr %r12, %r12, 1, 62
	subf %r0, %r12, %r29
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	beq %cr0, 2206f
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
2208:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2208b
	rldicr %r4, %r29, 5, 58
2209:
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2210f
	addi %r8, %r29, 0
2212:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2212b
	b 2211f
2210:
	rldicl %r8, %r29, 63, 1
2213:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2213b
2211:
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2214f
	addi %r8, %r29, 1
2216:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2216b
	b 2215f
2214:
	rldicl %r8, %r29, 63, 1
2217:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2217b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
2215:
	li %r5, 15
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2218f
	addi %r8, %r29, 1
	li %r9, 0
2220:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subf %r0, %r3, %r0
	subf %r0, %r9, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2220b
	b 2219f
2218:
	rldicl %r8, %r29, 63, 1
	subfc %r0, %r8, %r8
2221:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2221b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
2219:
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2222f
	addi %r8, %r29, 1
2224:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2224b
	b 2223f
2222:
	rldicl %r8, %r29, 63, 1
2225:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2225b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
2223:
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2209b
	b 2207f
2206:
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
2226:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2226b
	rldicr %r4, %r29, 5, 58
2227:
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2228f
	addi %r8, %r29, 0
2230:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2230b
	b 2229f
2228:
	rldicl %r8, %r29, 63, 1
2231:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2231b
2229:
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r8, %r12, 63, 1
2232:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2232b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	li %r5, 15
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicl %r8, %r12, 63, 1
	subfc %r0, %r8, %r8
2233:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2233b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicl %r8, %r12, 63, 1
2234:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2234b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2227b
2207:
	b 2197f
2196:
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2235f
	addi %r8, %r29, 0
2237:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2237b
	b 2236f
2235:
	rldicl %r8, %r29, 63, 1
2238:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2238b
2236:
	li %r10, 14
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r12, %r11, 2, 61
	add %r12, %r12, %r10
	addi %r12, %r12, -8
	ld %r0, 0(%r12)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r6, 1
	xor %r3, %r3, %r6
	add %r0, %r0, %r3
	std %r0, 0(%r12)
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 13
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2239:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2239b
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 9
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r0, %r29, 1, 62
	add %r6, %r6, %r0
	addi %r6, %r6, 8
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
2240:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2240b
	li %r10, 14
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 15
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2241:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2241b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2242:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2242b
	std %r18, 16(%r9)
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 9
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicr %r0, %r11, 2, 61
	add %r8, %r8, %r0
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
2243:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2244:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2244b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2245:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2245b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2243b
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
2197:
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 6
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2246f
	addi %r8, %r29, 0
2248:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2248b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
	b 2247f
2246:
	rldicl %r8, %r29, 63, 1
2249:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2249b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
2247:
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	li %r0, 7
	and %r0, %r19, %r0
	rldicr %r3, %r29, 1, 62
	xor %r3, %r3, %r19
	or %r0, %r0, %r3
	xor %r3, %r19, %r21
	or %r0, %r0, %r3
	rldicl %r3, %r19, 59, 5
	li %r12, 0
	subf %r3, %r3, %r12
	rldicl %r3, %r3, 1, 63
	li %r12, 1
	xor %r3, %r3, %r12
	or %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 2250f
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 9
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2252f
	addi %r8, %r29, 0
2254:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2254b
	b 2253f
2252:
	rldicl %r8, %r29, 63, 1
2255:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2255b
2253:
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 11
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2256f
	addi %r8, %r29, 0
2258:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2258b
	b 2257f
2256:
	rldicl %r8, %r29, 63, 1
2259:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2259b
2257:
	addi %r12, %r21, 0
	addi %r12, %r12, 7
	rldicl %r12, %r12, 61, 3
	rldicr %r12, %r12, 1, 62
	subf %r0, %r12, %r29
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	beq %cr0, 2260f
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
2262:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2262b
	rldicr %r4, %r29, 5, 58
2263:
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2264f
	addi %r8, %r29, 0
2266:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2266b
	b 2265f
2264:
	rldicl %r8, %r29, 63, 1
2267:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2267b
2265:
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2268f
	addi %r8, %r29, 1
2270:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2270b
	b 2269f
2268:
	rldicl %r8, %r29, 63, 1
2271:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2271b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
2269:
	li %r5, 15
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2272f
	addi %r8, %r29, 1
	li %r9, 0
2274:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subf %r0, %r3, %r0
	subf %r0, %r9, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2274b
	b 2273f
2272:
	rldicl %r8, %r29, 63, 1
	subfc %r0, %r8, %r8
2275:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2275b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
2273:
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2276f
	addi %r8, %r29, 1
2278:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2278b
	b 2277f
2276:
	rldicl %r8, %r29, 63, 1
2279:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2279b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
2277:
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2263b
	b 2261f
2260:
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
2280:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2280b
	rldicr %r4, %r29, 5, 58
2281:
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2282f
	addi %r8, %r29, 0
2284:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2284b
	b 2283f
2282:
	rldicl %r8, %r29, 63, 1
2285:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2285b
2283:
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r8, %r12, 63, 1
2286:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2286b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	li %r5, 15
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicl %r8, %r12, 63, 1
	subfc %r0, %r8, %r8
2287:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2287b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicl %r8, %r12, 63, 1
2288:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2288b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2281b
2261:
	b 2251f
2250:
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 11
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2289f
	addi %r8, %r29, 0
2291:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2291b
	b 2290f
2289:
	rldicl %r8, %r29, 63, 1
2292:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2292b
2290:
	li %r10, 14
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r12, %r11, 2, 61
	add %r12, %r12, %r10
	addi %r12, %r12, -8
	ld %r0, 0(%r12)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r6, 1
	xor %r3, %r3, %r6
	add %r0, %r0, %r3
	std %r0, 0(%r12)
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 13
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2293:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2293b
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 9
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r0, %r29, 1, 62
	add %r6, %r6, %r0
	addi %r6, %r6, 8
	rldicl %r8, %r29, 63, 1
	addi %r8, %r8, -2
2294:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2294b
	li %r10, 14
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 15
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicl %r11, %r29, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2295:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2295b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2296:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2296b
	std %r18, 16(%r9)
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 9
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicr %r0, %r11, 2, 61
	add %r8, %r8, %r0
	rldicl %r4, %r11, 63, 1
	addi %r4, %r4, 1
2297:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2298:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2298b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2299:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2299b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2297b
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
2251:
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 7
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2300f
	addi %r8, %r29, 0
2302:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2302b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
	b 2301f
2300:
	rldicl %r8, %r29, 63, 1
2303:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2303b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 136(%r31)
2301:
	lwz %r0, 140(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	lwz %r3, 140(%r31)
28:
	b 22f
21:
	li %r3, 0
22:
	ld %r14, 0(%r31)
	ld %r15, 8(%r31)
	ld %r16, 16(%r31)
	ld %r17, 24(%r31)
	ld %r18, 32(%r31)
	ld %r19, 40(%r31)
	ld %r20, 48(%r31)
	ld %r21, 56(%r31)
	ld %r22, 64(%r31)
	ld %r23, 72(%r31)
	ld %r24, 80(%r31)
	ld %r26, 88(%r31)
	ld %r29, 96(%r31)
	ld %r30, 104(%r31)
	ld %r31, 112(%r31)
	li %r0, 0
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	blr

vg_rsa_recover_primes_det:
	addi %r11, %r1, 112
	ld %r11, 0(%r11)
	addi %r12, %r8, 7
	rldicl %r12, %r12, 61, 3
	rldicr %r12, %r12, 1, 62
	addi %r12, %r12, 2
	addi %r0, %r12, 2
	rldicr %r0, %r0, 2, 61
	li %r12, 44
	mulld %r12, %r12, %r0
	add %r12, %r12, %r11
	addi %r12, %r12, 160
	std %r14, 0(%r12)
	std %r15, 8(%r12)
	std %r16, 16(%r12)
	std %r17, 24(%r12)
	std %r18, 32(%r12)
	std %r19, 40(%r12)
	std %r20, 48(%r12)
	std %r21, 56(%r12)
	std %r22, 64(%r12)
	std %r23, 72(%r12)
	std %r24, 80(%r12)
	std %r25, 88(%r12)
	std %r26, 96(%r12)
	std %r27, 104(%r12)
	std %r28, 112(%r12)
	std %r29, 120(%r12)
	std %r30, 128(%r12)
	std %r31, 136(%r12)
	addi %r31, %r11, 0
	addi %r29, %r8, 7
	rldicl %r29, %r29, 61, 3
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	addi %r21, %r3, 0
	addi %r23, %r5, 0
	addi %r24, %r7, 0
	addi %r25, %r8, 0
	addi %r26, %r9, 0
	addi %r27, %r10, 0
	addi %r28, %r1, 96
	ld %r28, 0(%r28)
	addi %r22, %r1, 104
	ld %r22, 0(%r22)
	addi %r9, %r24, 0
	addi %r10, %r25, 0
	add %r11, %r9, %r10
	addi %r11, %r11, -1
	lbz %r0, 0(%r11)
	li %r12, 1
	and %r0, %r0, %r12
	xor %r0, %r0, %r12
	lbz %r11, 0(%r9)
	cmpldi %cr0, %r11, 0
	beq %cr0, 20f
	b 21f
20:
	li %r0, 1
21:
	addi %r12, %r10, -64
	cmpldi %cr0, %r12, 0
	beq %cr0, 22f
	b 23f
22:
	rldicl %r11, %r11, 57, 7
	li %r12, 1
	xor %r11, %r11, %r12
	or %r0, %r0, %r11
23:
	cmpldi %cr0, %r0, 0
	beq %cr0, 24f
	addi %r5, %r21, 0
	addi %r8, %r25, 0
	li %r0, 0
26:
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 26b
	addi %r5, %r23, 0
	addi %r8, %r25, 0
	li %r0, 0
27:
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 27b
	li %r3, 0
	b 25f
24:
	li %r8, 44
	mulld %r8, %r8, %r30
	rldicl %r8, %r8, 62, 2
	addi %r5, %r31, 160
	li %r0, 0
28:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 28b
	addi %r6, %r24, 0
	addi %r8, %r25, 0
	li %r5, 32
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
29:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 29b
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	addi %r6, %r26, 0
	addi %r8, %r27, 0
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
210:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 210b
	addi %r6, %r28, 0
	addi %r8, %r22, 0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
211:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 211b
	add %r26, %r27, %r22
	rldicr %r26, %r26, 3, 60
	addi %r4, %r27, 7
	rldicl %r4, %r4, 61, 3
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r8, %r29, 63, 1
	li %r0, 0
212:
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 212b
	li %r10, 1
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
213:
	ld %r11, 0(%r10)
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	rldicl %r8, %r29, 63, 1
	rldicl %r3, %r6, 61, 3
	subf %r8, %r3, %r8
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
214:
	ld %r0, 0(%r7)
	mulld %r3, %r11, %r0
	mulhdu %r0, %r11, %r0
	ld %r12, 0(%r6)
	addc %r3, %r3, %r12
	addze %r0, %r0
	addc %r3, %r3, %r9
	addze %r9, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 214b
	addi %r10, %r10, 8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 213b
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 215f
	addi %r8, %r29, 0
217:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 217b
	b 216f
215:
	rldicl %r8, %r29, 63, 1
218:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 218b
216:
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	stw %r0, 0(%r5)
	mflr %r10
	li %r5, 10
	li %r6, 3
	li %r7, 9
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 0(%r31)
	mflr %r10
	li %r5, 11
	li %r6, 10
	li %r7, 9
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 4(%r31)
	li %r5, 15
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 219f
	addi %r8, %r29, 0
221:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 221b
	b 220f
219:
	rldicl %r8, %r29, 63, 1
222:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 222b
220:
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 223f
	addi %r8, %r29, 0
225:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 225b
	b 224f
223:
	rldicl %r8, %r29, 63, 1
226:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 226b
224:
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 227f
	addi %r8, %r29, 0
229:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 229b
	b 228f
227:
	rldicl %r8, %r29, 63, 1
230:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 230b
228:
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 231f
	addi %r8, %r29, 0
233:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 233b
	b 232f
231:
	rldicl %r8, %r29, 63, 1
234:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 234b
232:
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 235f
	addi %r8, %r29, 0
237:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 237b
	b 236f
235:
	rldicl %r8, %r29, 63, 1
238:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 238b
236:
	addi %r29, %r29, -2
	rldicl %r29, %r29, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 26
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 20
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 239f
	addi %r8, %r29, 0
241:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 241b
	b 240f
239:
	rldicl %r8, %r29, 63, 1
242:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 242b
240:
	li %r5, 42
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 30
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 243f
	addi %r8, %r29, 0
245:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 245b
	b 244f
243:
	rldicl %r8, %r29, 63, 1
246:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 246b
244:
	li %r5, 42
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	stw %r0, 0(%r5)
	mflr %r10
	li %r5, 40
	li %r6, 32
	li %r7, 42
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r5, 28
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 40
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 247f
	addi %r8, %r29, 0
249:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 249b
	b 248f
247:
	rldicl %r8, %r29, 63, 1
250:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 250b
248:
	rldicr %r27, %r29, 5, 58
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 14
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, 0
	li %r9, 0
	addi %r9, %r9, -1
	li %r10, 0
	li %r11, 0
251:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	or %r0, %r0, %r3
	and %r3, %r0, %r9
	or %r11, %r11, %r3
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	addi %r3, %r3, -1
	and %r9, %r9, %r3
	li %r3, 1
	and %r3, %r9, %r3
	add %r10, %r10, %r3
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 251b
	stw %r10, 60(%r31)
	li %r10, 0
	rldicr %r3, %r11, 32, 31
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 5, 58
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 32, 32
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 48, 15
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 4, 59
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 48, 16
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 56, 7
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 3, 60
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 56, 8
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 60, 3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 2, 61
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 60, 4
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 62, 1
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 1, 62
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 62, 2
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 63, 0
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 0, 63
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 63, 1
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	stw %r10, 64(%r31)
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 13
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, 0
	li %r9, 0
	addi %r9, %r9, -1
	li %r10, 0
	li %r11, 0
252:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	or %r0, %r0, %r3
	and %r3, %r0, %r9
	or %r11, %r11, %r3
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	addi %r3, %r3, -1
	and %r9, %r9, %r3
	li %r3, 1
	and %r3, %r9, %r3
	add %r10, %r10, %r3
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 252b
	stw %r10, 68(%r31)
	li %r10, 0
	rldicr %r3, %r11, 32, 31
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 5, 58
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 32, 32
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 48, 15
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 4, 59
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 48, 16
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 56, 7
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 3, 60
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 56, 8
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 60, 3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 2, 61
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 60, 4
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 62, 1
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 1, 62
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 62, 2
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	rldicr %r3, %r11, 63, 0
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 0, 63
	add %r10, %r10, %r0
	li %r0, 0
	subf %r9, %r3, %r0
	rldicl %r0, %r11, 63, 1
	xor %r0, %r0, %r11
	and %r0, %r0, %r9
	xor %r11, %r11, %r0
	stw %r10, 72(%r31)
	li %r11, 1
253:
	lwz %r10, 60(%r31)
	and %r3, %r10, %r11
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	addi %r12, %r3, -1
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r11, 3, 60
	add %r6, %r5, %r0
	subf %r8, %r11, %r7
254:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 254b
	addi %r8, %r11, 0
255:
	ld %r0, 0(%r5)
	and %r0, %r0, %r12
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 255b
	rldicl %r7, %r29, 63, 1
	rldicr %r11, %r11, 1, 62
	subf %r0, %r7, %r11
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	bne %cr0, 253b
	lwz %r10, 64(%r31)
	li %r3, 32
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
256:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 32, 31
	rldicl %r6, %r0, 32, 32
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 256b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 32, 32
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 64(%r31)
	li %r3, 16
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
257:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 48, 15
	rldicl %r6, %r0, 48, 16
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 257b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 48, 16
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 64(%r31)
	li %r3, 8
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
258:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 56, 7
	rldicl %r6, %r0, 56, 8
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 258b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 56, 8
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 64(%r31)
	li %r3, 4
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
259:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 60, 3
	rldicl %r6, %r0, 60, 4
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 259b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 60, 4
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 64(%r31)
	li %r3, 2
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
260:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 62, 1
	rldicl %r6, %r0, 62, 2
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 260b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 62, 2
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 64(%r31)
	li %r3, 1
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
261:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r6, %r0, 63, 1
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 261b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 63, 1
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	li %r11, 1
262:
	lwz %r10, 68(%r31)
	and %r3, %r10, %r11
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	addi %r12, %r3, -1
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r11, 3, 60
	add %r6, %r5, %r0
	subf %r8, %r11, %r7
263:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 263b
	addi %r8, %r11, 0
264:
	ld %r0, 0(%r5)
	and %r0, %r0, %r12
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 264b
	rldicl %r7, %r29, 63, 1
	rldicr %r11, %r11, 1, 62
	subf %r0, %r7, %r11
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	bne %cr0, 262b
	lwz %r10, 72(%r31)
	li %r3, 32
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
265:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 32, 31
	rldicl %r6, %r0, 32, 32
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 265b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 32, 32
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 16
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
266:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 48, 15
	rldicl %r6, %r0, 48, 16
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 266b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 48, 16
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 8
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
267:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 56, 7
	rldicl %r6, %r0, 56, 8
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 267b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 56, 8
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 4
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
268:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 60, 3
	rldicl %r6, %r0, 60, 4
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 268b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 60, 4
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 2
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
269:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 62, 1
	rldicl %r6, %r0, 62, 2
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 269b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 62, 2
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 1
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 13
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
270:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r6, %r0, 63, 1
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 270b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 63, 1
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	li %r11, 1
271:
	lwz %r10, 68(%r31)
	and %r3, %r10, %r11
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	addi %r12, %r3, -1
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	rldicr %r0, %r11, 3, 60
	subf %r6, %r0, %r5
	subf %r8, %r11, %r7
272:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 272b
	addi %r8, %r11, 0
273:
	ld %r0, 0(%r5)
	and %r0, %r0, %r12
	std %r0, 0(%r5)
	addi %r5, %r5, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 273b
	rldicl %r7, %r29, 63, 1
	rldicr %r11, %r11, 1, 62
	subf %r0, %r7, %r11
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	bne %cr0, 271b
	lwz %r10, 72(%r31)
	li %r3, 32
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
274:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 32, 32
	rldicr %r10, %r0, 32, 31
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 274b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 32, 31
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 16
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
275:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 16, 48
	rldicr %r10, %r0, 16, 47
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 275b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 16, 47
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 8
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
276:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 8, 56
	rldicr %r10, %r0, 8, 55
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 276b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 8, 55
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 4
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
277:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 4, 60
	rldicr %r10, %r0, 4, 59
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 277b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 4, 59
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 2
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
278:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 2, 62
	rldicr %r10, %r0, 2, 61
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 278b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 2, 61
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 72(%r31)
	li %r3, 1
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 12
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
279:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 1, 63
	rldicr %r10, %r0, 1, 62
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 279b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	li %r27, 0
	addi %r29, %r29, -2
	rldicl %r29, %r29, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 26
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 280f
	addi %r8, %r29, 0
282:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 282b
	b 281f
280:
	rldicl %r8, %r29, 63, 1
283:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 283b
281:
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 28
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 284f
	addi %r8, %r29, 0
286:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 286b
	b 285f
284:
	rldicl %r8, %r29, 63, 1
287:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 287b
285:
	addi %r11, %r29, 0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 8
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	addi %r10, %r11, 0
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
288:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 288b
	li %r6, 2
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	rldicr %r8, %r8, 3, 60
	add %r6, %r6, %r8
	li %r0, 0
	std %r0, 0(%r6)
	li %r4, 2
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	ld %r5, 0(%r4)
	addi %r6, %r5, 0
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	mulld %r3, %r5, %r6
	li %r4, 2
	subf %r3, %r3, %r4
	mulld %r6, %r6, %r3
	li %r3, 0
	subf %r12, %r6, %r3
	li %r4, 14
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	std %r12, 40(%r4)
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 2
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
289:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 289b
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r11, 0(%r5)
	li %r0, 1
	and %r11, %r11, %r0
	xor %r11, %r11, %r0
	li %r5, 5
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 0
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	li %r9, 0
290:
	ld %r0, 0(%r7)
	mulld %r3, %r11, %r0
	mulhdu %r0, %r11, %r0
	ld %r12, 0(%r6)
	addc %r3, %r3, %r12
	addze %r0, %r0
	addc %r3, %r3, %r9
	addze %r9, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 290b
	std %r9, 0(%r5)
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	li %r0, 0
291:
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 291b
	li %r5, 7
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	li %r0, 0
292:
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 292b
	li %r5, 7
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	std %r0, 0(%r5)
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	add %r3, %r8, %r8
	add %r3, %r3, %r8
	addi %r3, %r3, 2
	rldicr %r3, %r3, 15, 48
	add %r10, %r10, %r3
293:
	mflr %r0
	li %r4, 14
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	std %r0, 8(%r4)
	bl {vg_rsa_divsteps59}
	li %r4, 14
	mulld %r4, %r4, %r30
	add %r4, %r4, %r31
	addi %r4, %r4, 160
	ld %r0, 8(%r4)
	mtlr %r0
	std %r3, 0(%r4)
	std %r6, 8(%r4)
	std %r7, 16(%r4)
	std %r8, 24(%r4)
	std %r9, 32(%r4)
	li %r3, 11
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	std %r14, 0(%r3)
	std %r15, 8(%r3)
	std %r16, 16(%r3)
	std %r17, 24(%r3)
	std %r18, 32(%r3)
	std %r19, 40(%r3)
	li %r3, 12
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	std %r20, 0(%r3)
	std %r21, 8(%r3)
	std %r22, 16(%r3)
	std %r23, 24(%r3)
	std %r24, 32(%r3)
	std %r25, 40(%r3)
	li %r3, 13
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	std %r26, 0(%r3)
	std %r27, 8(%r3)
	std %r28, 16(%r3)
	li %r14, 14
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	ld %r14, 8(%r14)
	li %r15, 14
	mulld %r15, %r15, %r30
	add %r15, %r15, %r31
	addi %r15, %r15, 160
	ld %r15, 16(%r15)
	li %r16, 14
	mulld %r16, %r16, %r30
	add %r16, %r16, %r31
	addi %r16, %r16, 160
	ld %r16, 24(%r16)
	li %r17, 14
	mulld %r17, %r17, %r30
	add %r17, %r17, %r31
	addi %r17, %r17, 160
	ld %r17, 32(%r17)
	li %r0, 0
	rldicl %r18, %r14, 1, 63
	subf %r18, %r18, %r0
	rldicl %r19, %r15, 1, 63
	subf %r19, %r19, %r0
	rldicl %r20, %r16, 1, 63
	subf %r20, %r20, %r0
	rldicl %r21, %r17, 1, 63
	subf %r21, %r21, %r0
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 5
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r22, 0
	li %r23, 0
	li %r24, 0
	li %r25, 0
	ld %r26, 0(%r5)
	ld %r27, 0(%r6)
	mulld %r3, %r14, %r26
	addc %r22, %r22, %r3
	mulhdu %r3, %r14, %r26
	adde %r23, %r23, %r3
	and %r3, %r18, %r26
	subf %r23, %r3, %r23
	mulld %r3, %r15, %r27
	addc %r22, %r22, %r3
	mulhdu %r3, %r15, %r27
	adde %r23, %r23, %r3
	and %r3, %r19, %r27
	subf %r23, %r3, %r23
	mulld %r3, %r16, %r26
	addc %r24, %r24, %r3
	mulhdu %r3, %r16, %r26
	adde %r25, %r25, %r3
	and %r3, %r20, %r26
	subf %r25, %r3, %r25
	mulld %r3, %r17, %r27
	addc %r24, %r24, %r3
	mulhdu %r3, %r17, %r27
	adde %r25, %r25, %r3
	and %r3, %r21, %r27
	subf %r25, %r3, %r25
	rldicl %r28, %r22, 5, 59
	rldicl %r12, %r24, 5, 59
	addi %r22, %r23, 0
	rldicl %r0, %r23, 1, 63
	li %r23, 0
	subf %r23, %r0, %r23
	addi %r24, %r25, 0
	rldicl %r0, %r25, 1, 63
	li %r25, 0
	subf %r25, %r0, %r25
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
294:
	ld %r26, 8(%r5)
	ld %r27, 8(%r6)
	mulld %r3, %r14, %r26
	addc %r22, %r22, %r3
	mulhdu %r3, %r14, %r26
	adde %r23, %r23, %r3
	and %r3, %r18, %r26
	subf %r23, %r3, %r23
	mulld %r3, %r15, %r27
	addc %r22, %r22, %r3
	mulhdu %r3, %r15, %r27
	adde %r23, %r23, %r3
	and %r3, %r19, %r27
	subf %r23, %r3, %r23
	mulld %r3, %r16, %r26
	addc %r24, %r24, %r3
	mulhdu %r3, %r16, %r26
	adde %r25, %r25, %r3
	and %r3, %r20, %r26
	subf %r25, %r3, %r25
	mulld %r3, %r17, %r27
	addc %r24, %r24, %r3
	mulhdu %r3, %r17, %r27
	adde %r25, %r25, %r3
	and %r3, %r21, %r27
	subf %r25, %r3, %r25
	rldicr %r3, %r22, 5, 58
	add %r3, %r3, %r28
	std %r3, 0(%r5)
	rldicl %r28, %r22, 5, 59
	rldicr %r3, %r24, 5, 58
	add %r3, %r3, %r12
	std %r3, 0(%r6)
	rldicl %r12, %r24, 5, 59
	addi %r22, %r23, 0
	rldicl %r0, %r23, 1, 63
	li %r23, 0
	subf %r23, %r0, %r23
	addi %r24, %r25, 0
	rldicl %r0, %r25, 1, 63
	li %r25, 0
	subf %r25, %r0, %r25
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 294b
	rldicl %r0, %r28, 60, 4
	rldicr %r0, %r0, 5, 58
	subf %r0, %r0, %r28
	std %r0, 0(%r5)
	rldicl %r0, %r12, 60, 4
	rldicr %r0, %r0, 5, 58
	subf %r0, %r0, %r12
	std %r0, 0(%r6)
	li %r3, 11
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	ld %r14, 0(%r3)
	ld %r15, 8(%r3)
	ld %r16, 16(%r3)
	ld %r17, 24(%r3)
	ld %r18, 32(%r3)
	ld %r19, 40(%r3)
	li %r3, 12
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	ld %r20, 0(%r3)
	ld %r21, 8(%r3)
	ld %r22, 16(%r3)
	ld %r23, 24(%r3)
	ld %r24, 32(%r3)
	ld %r25, 40(%r3)
	li %r3, 13
	mulld %r3, %r3, %r30
	add %r3, %r3, %r31
	addi %r3, %r3, 160
	ld %r26, 0(%r3)
	ld %r27, 8(%r3)
	ld %r28, 16(%r3)
	addi %r10, %r10, -32768
	rldicl %r3, %r10, 49, 15
	cmpldi %cr0, %r3, 0
	bne %cr0, 293b
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 2
	li %r0, 0
295:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 295b
	li %r5, 11
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 4
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
	subfc %r0, %r8, %r8
296:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 296b
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	rldicr %r8, %r8, 3, 60
	add %r6, %r6, %r8
	ld %r9, 0(%r6)
	rldicl %r9, %r9, 1, 63
	li %r0, 0
	subf %r9, %r9, %r0
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 4
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 11
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	rldicr %r8, %r10, 49, 14
	rldicl %r8, %r8, 15, 49
	addi %r8, %r8, 1
	rldicl %r8, %r8, 63, 1
	addi %r8, %r8, 1
297:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 297b
	li %r6, 8
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 42
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 298f
	addi %r8, %r29, 0
2100:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2100b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 52(%r31)
	b 299f
298:
	rldicl %r8, %r29, 63, 1
2101:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2101b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 52(%r31)
299:
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 42
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 52(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2102f
	addi %r8, %r29, 0
2104:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2104b
	b 2103f
2102:
	rldicl %r8, %r29, 63, 1
2105:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2105b
2103:
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2106f
	addi %r8, %r29, 0
2108:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2108b
	b 2107f
2106:
	rldicl %r8, %r29, 63, 1
2109:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2109b
2107:
	rldicl %r4, %r29, 63, 1
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r8, %r29, 63, 1
	li %r0, 0
2110:
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2110b
	li %r10, 8
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
2111:
	ld %r11, 0(%r10)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 8
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	rldicl %r8, %r29, 63, 1
	rldicl %r3, %r6, 61, 3
	subf %r8, %r3, %r8
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 12
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
2112:
	ld %r0, 0(%r7)
	mulld %r3, %r11, %r0
	mulhdu %r0, %r11, %r0
	ld %r12, 0(%r6)
	addc %r3, %r3, %r12
	addze %r0, %r0
	addc %r3, %r3, %r9
	addze %r9, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2112b
	addi %r10, %r10, 8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2111b
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2113f
	addi %r8, %r29, 0
2115:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2115b
	b 2114f
2113:
	rldicl %r8, %r29, 63, 1
2116:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2116b
2114:
	addi %r29, %r29, -2
	rldicl %r29, %r29, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 38
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 32
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2117f
	addi %r8, %r29, 0
2119:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2119b
	b 2118f
2117:
	rldicl %r8, %r29, 63, 1
2120:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2120b
2118:
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 18
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2121:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2121b
	li %r10, 19
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 21
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2122:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2122b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2123:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2123b
	std %r18, 16(%r9)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 17
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicl %r4, %r29, 63, 1
	rldicr %r0, %r4, 3, 60
	add %r8, %r8, %r0
	addi %r8, %r8, -8
2124:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2125:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2125b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2126:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2126b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	add %r0, %r18, %r12
	std %r0, 0(%r8)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2124b
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
	mflr %r10
	li %r5, 20
	li %r6, 17
	li %r7, 19
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 28(%r31)
	addi %r29, %r29, -2
	rldicl %r29, %r29, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 30
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2127f
	addi %r8, %r29, 0
2129:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2129b
	b 2128f
2127:
	rldicl %r8, %r29, 63, 1
2130:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2130b
2128:
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	stw %r0, 0(%r5)
	mflr %r10
	li %r5, 23
	li %r6, 30
	li %r7, 22
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 24
	li %r6, 34
	li %r7, 23
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 25
	li %r6, 32
	li %r7, 36
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r5, 24
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r4, %r29, 63, 1
	addi %r4, %r4, -1
	rldicr %r0, %r4, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r8, %r4, 0
	li %r9, 0
	addi %r9, %r9, -1
	li %r10, 0
2131:
	ld %r0, 0(%r5)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	addi %r3, %r3, -1
	and %r9, %r9, %r3
	li %r3, 1
	and %r3, %r9, %r3
	add %r10, %r10, %r3
	addi %r5, %r5, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2131b
	stw %r10, 56(%r31)
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2132f
	addi %r8, %r29, 0
2134:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2134b
	b 2133f
2132:
	rldicl %r8, %r29, 63, 1
2135:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2135b
2133:
	li %r5, 5
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2136f
	addi %r8, %r29, 0
2138:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2138b
	b 2137f
2136:
	rldicl %r8, %r29, 63, 1
2139:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2139b
2137:
	addi %r29, %r29, -2
	rldicl %r29, %r29, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 24
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2140f
	addi %r8, %r29, 0
2142:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2142b
	b 2141f
2140:
	rldicl %r8, %r29, 63, 1
2143:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2143b
2141:
	li %r5, 10
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 25
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2144f
	addi %r8, %r29, 0
2146:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2146b
	b 2145f
2144:
	rldicl %r8, %r29, 63, 1
2147:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2147b
2145:
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r11, 1
2148:
	lwz %r10, 56(%r31)
	and %r3, %r10, %r11
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	addi %r12, %r3, -1
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	rldicr %r0, %r11, 3, 60
	subf %r6, %r0, %r5
	subf %r8, %r11, %r7
2149:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2149b
	addi %r8, %r11, 0
2150:
	ld %r0, 0(%r5)
	and %r0, %r0, %r12
	std %r0, 0(%r5)
	addi %r5, %r5, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2150b
	rldicl %r7, %r29, 63, 1
	rldicr %r11, %r11, 1, 62
	subf %r0, %r7, %r11
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	bne %cr0, 2148b
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r11, %r29, -6
	rldicr %r11, %r11, 1, 62
	add %r5, %r5, %r11
	addi %r5, %r5, -8
	ld %r0, 0(%r5)
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r9, 1
	xor %r3, %r3, %r9
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	li %r11, 1
2151:
	lwz %r10, 56(%r31)
	and %r3, %r10, %r11
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	addi %r12, %r3, -1
	li %r5, 5
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	rldicr %r0, %r11, 3, 60
	subf %r6, %r0, %r5
	subf %r8, %r11, %r7
2152:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2152b
	addi %r8, %r11, 0
2153:
	ld %r0, 0(%r5)
	and %r0, %r0, %r12
	std %r0, 0(%r5)
	addi %r5, %r5, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2153b
	rldicl %r7, %r29, 63, 1
	rldicr %r11, %r11, 1, 62
	subf %r0, %r7, %r11
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	bne %cr0, 2151b
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	std %r18, 32(%r5)
	std %r20, 40(%r5)
	std %r22, 48(%r5)
	li %r14, 6
	mulld %r14, %r14, %r30
	add %r14, %r14, %r31
	addi %r14, %r14, 160
	addi %r11, %r29, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2154:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2154b
	li %r10, 4
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
	li %r9, 7
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r10
	addi %r14, %r14, -16
	ld %r15, 8(%r14)
	ld %r16, 0(%r14)
	li %r6, 1
	li %r20, 0
	li %r22, 1
	li %r17, 63
2155:
	rldicl %r3, %r15, 1, 63
	xor %r3, %r3, %r22
	subf %r3, %r3, %r20
	and %r0, %r15, %r3
	add %r15, %r15, %r0
	and %r0, %r6, %r3
	add %r6, %r6, %r0
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2155b
	mulhdu %r0, %r16, %r6
	add %r15, %r15, %r0
	mulld %r16, %r16, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r16, %r16, %r3
	std %r6, 0(%r9)
	std %r15, 8(%r9)
	std %r16, 24(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2156:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2156b
	std %r18, 16(%r9)
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r8, 5
	mulld %r8, %r8, %r30
	add %r8, %r8, %r31
	addi %r8, %r8, 160
	rldicl %r4, %r29, 63, 1
	rldicr %r0, %r4, 3, 60
	add %r8, %r8, %r0
	addi %r8, %r8, -8
2157:
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	addi %r14, %r14, -24
	ld %r0, 16(%r14)
	ld %r3, 8(%r14)
	ld %r12, 0(%r14)
	ld %r6, 0(%r9)
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	mulld %r15, %r0, %r6
	mulhdu %r16, %r3, %r6
	add %r15, %r15, %r16
	mulld %r16, %r3, %r6
	mulhdu %r0, %r12, %r6
	add %r16, %r16, %r0
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	li %r3, 0
	li %r22, 1
	ld %r16, 0(%r8)
	addi %r6, %r20, -1
2158:
	ld %r0, 0(%r15)
	mulld %r12, %r0, %r18
	mulhdu %r0, %r0, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r7, 0(%r14)
	addc %r0, %r22, %r6
	subfe %r12, %r12, %r16
	addze %r22, %r20
	std %r12, 0(%r14)
	addi %r16, %r7, 0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2158b
	addc %r0, %r22, %r6
	subfe %r12, %r3, %r16
	std %r12, 0(%r14)
	rldicr %r14, %r11, 2, 61
	add %r14, %r14, %r5
	ld %r0, 0(%r14)
	rldicl %r0, %r0, 1, 63
	subf %r12, %r0, %r20
	addi %r14, %r5, 0
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
	addc %r0, %r20, %r20
2159:
	ld %r0, 0(%r15)
	and %r0, %r0, %r12
	ld %r3, 0(%r14)
	adde %r3, %r3, %r0
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2159b
	ld %r3, 0(%r14)
	adde %r3, %r3, %r20
	std %r3, 0(%r14)
	add %r0, %r18, %r12
	std %r0, 0(%r8)
	addi %r8, %r8, -8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2157b
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r14, 0(%r5)
	ld %r15, 8(%r5)
	ld %r16, 16(%r5)
	ld %r17, 24(%r5)
	ld %r18, 32(%r5)
	ld %r20, 40(%r5)
	ld %r22, 48(%r5)
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2160f
	addi %r8, %r29, 0
2162:
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 4
	addi %r7, %r7, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2162b
	li %r0, 0
	subf %r0, %r9, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 32(%r31)
	b 2161f
2160:
	rldicl %r8, %r29, 63, 1
2163:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	xor %r0, %r0, %r3
	or %r9, %r9, %r0
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2163b
	li %r0, 0
	subf %r0, %r9, %r0
	or %r0, %r0, %r9
	rldicl %r0, %r0, 1, 63
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 32(%r31)
2161:
	addi %r29, %r29, -2
	rldicl %r29, %r29, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 25
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2164f
	addi %r8, %r29, 0
2166:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2166b
	b 2165f
2164:
	rldicl %r8, %r29, 63, 1
2167:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2167b
2165:
	mflr %r10
	li %r5, 25
	li %r6, 25
	li %r7, 23
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 14
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2168f
	addi %r8, %r29, 0
2170:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2170b
	b 2169f
2168:
	rldicl %r8, %r29, 63, 1
2171:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2171b
2169:
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2172f
	addi %r8, %r29, 0
2174:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2174b
	b 2173f
2172:
	rldicl %r8, %r29, 63, 1
2175:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2175b
2173:
	addi %r29, %r29, -2
	rldicl %r29, %r29, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 28
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 25
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2176f
	addi %r8, %r29, 0
2178:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2178b
	b 2177f
2176:
	rldicl %r8, %r29, 63, 1
2179:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2179b
2177:
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 25
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2180f
	addi %r8, %r29, 0
2182:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2182b
	b 2181f
2180:
	rldicl %r8, %r29, 63, 1
2183:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2183b
2181:
	rldicl %r4, %r29, 63, 1
	rldicr %r29, %r29, 1, 62
	addi %r29, %r29, 2
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r8, %r29, 63, 1
	li %r0, 0
2184:
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2184b
	li %r10, 8
	mulld %r10, %r10, %r30
	add %r10, %r10, %r31
	addi %r10, %r10, 160
2185:
	ld %r11, 0(%r10)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 8
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	subf %r6, %r6, %r10
	rldicl %r8, %r29, 63, 1
	rldicl %r3, %r6, 61, 3
	subf %r8, %r3, %r8
	add %r5, %r5, %r6
	addi %r6, %r5, 0
	li %r7, 14
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r9, 0
2186:
	ld %r0, 0(%r7)
	mulld %r3, %r11, %r0
	mulhdu %r0, %r11, %r0
	ld %r12, 0(%r6)
	addc %r3, %r3, %r12
	addze %r0, %r0
	addc %r3, %r3, %r9
	addze %r9, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2186b
	addi %r10, %r10, 8
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2185b
	li %r9, 0
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2187f
	addi %r8, %r29, 0
2189:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2189b
	b 2188f
2187:
	rldicl %r8, %r29, 63, 1
2190:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2190b
2188:
	li %r9, 0
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2191f
	addi %r8, %r29, 0
2193:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2193b
	b 2192f
2191:
	rldicl %r8, %r29, 63, 1
2194:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2194b
2192:
	mflr %r10
	li %r5, 18
	li %r6, 17
	li %r7, 19
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 36(%r31)
	mflr %r10
	li %r5, 20
	li %r6, 18
	li %r7, 9
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 40(%r31)
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 15
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2195f
	addi %r8, %r29, 0
2197:
	lwz %r0, 0(%r6)
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r6, %r6, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2197b
	b 2196f
2195:
	rldicl %r8, %r29, 63, 1
2198:
	ld %r0, 0(%r6)
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2198b
2196:
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	addi %r8, %r11, 0
	li %r9, 0
2199:
	ld %r0, 0(%r5)
	or %r9, %r9, %r0
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2199b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r3, 0
	subf %r3, %r9, %r3
	or %r3, %r3, %r9
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	stw %r3, 92(%r31)
	ld %r0, 0(%r5)
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	rldicr %r0, %r11, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r8, %r11, 0
	li %r9, 0
	addi %r9, %r9, -1
	li %r10, 0
	li %r11, 0
2200:
	ld %r0, 0(%r5)
	and %r3, %r0, %r9
	or %r11, %r11, %r3
	li %r3, 0
	subf %r3, %r0, %r3
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	addi %r3, %r3, -1
	and %r9, %r9, %r3
	li %r3, 1
	and %r3, %r9, %r3
	add %r10, %r10, %r3
	addi %r5, %r5, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2200b
	li %r12, 0
	rldicl %r3, %r11, 32, 32
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 5, 58
	add %r12, %r12, %r0
	li %r0, 0
	subf %r6, %r3, %r0
	rldicr %r0, %r11, 32, 31
	xor %r0, %r0, %r11
	and %r0, %r0, %r6
	xor %r11, %r11, %r0
	rldicl %r3, %r11, 16, 48
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 4, 59
	add %r12, %r12, %r0
	li %r0, 0
	subf %r6, %r3, %r0
	rldicr %r0, %r11, 16, 47
	xor %r0, %r0, %r11
	and %r0, %r0, %r6
	xor %r11, %r11, %r0
	rldicl %r3, %r11, 8, 56
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 3, 60
	add %r12, %r12, %r0
	li %r0, 0
	subf %r6, %r3, %r0
	rldicr %r0, %r11, 8, 55
	xor %r0, %r0, %r11
	and %r0, %r0, %r6
	xor %r11, %r11, %r0
	rldicl %r3, %r11, 4, 60
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 2, 61
	add %r12, %r12, %r0
	li %r0, 0
	subf %r6, %r3, %r0
	rldicr %r0, %r11, 4, 59
	xor %r0, %r0, %r11
	and %r0, %r0, %r6
	xor %r11, %r11, %r0
	rldicl %r3, %r11, 2, 62
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 1, 62
	add %r12, %r12, %r0
	li %r0, 0
	subf %r6, %r3, %r0
	rldicr %r0, %r11, 2, 61
	xor %r0, %r0, %r11
	and %r0, %r0, %r6
	xor %r11, %r11, %r0
	rldicl %r3, %r11, 1, 63
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	rldicr %r0, %r3, 0, 63
	add %r12, %r12, %r0
	li %r0, 0
	subf %r6, %r3, %r0
	rldicr %r0, %r11, 1, 62
	xor %r0, %r0, %r11
	and %r0, %r0, %r6
	xor %r11, %r11, %r0
	stw %r10, 76(%r31)
	rldicl %r0, %r12, 63, 1
	rldicr %r3, %r0, 1, 62
	stw %r3, 80(%r31)
	rldicr %r4, %r10, 6, 57
	add %r4, %r4, %r12
	rldicl %r4, %r4, 63, 1
	addi %r4, %r4, 1
	rldicl %r3, %r4, 58, 6
	stw %r3, 84(%r31)
	li %r3, 63
	and %r3, %r4, %r3
	stw %r3, 88(%r31)
	li %r11, 1
2201:
	lwz %r10, 76(%r31)
	and %r3, %r10, %r11
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	addi %r12, %r3, -1
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	rldicr %r0, %r11, 3, 60
	subf %r6, %r0, %r5
	subf %r8, %r11, %r7
2202:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2202b
	addi %r8, %r11, 0
2203:
	ld %r0, 0(%r5)
	and %r0, %r0, %r12
	std %r0, 0(%r5)
	addi %r5, %r5, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2203b
	rldicl %r7, %r29, 63, 1
	rldicr %r11, %r11, 1, 62
	subf %r0, %r7, %r11
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	bne %cr0, 2201b
	lwz %r10, 80(%r31)
	li %r3, 32
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
2204:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 32, 32
	rldicr %r10, %r0, 32, 31
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2204b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 32, 31
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 80(%r31)
	li %r3, 16
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
2205:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 16, 48
	rldicr %r10, %r0, 16, 47
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2205b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 16, 47
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 80(%r31)
	li %r3, 8
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
2206:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 8, 56
	rldicr %r10, %r0, 8, 55
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2206b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 8, 55
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 80(%r31)
	li %r3, 4
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
2207:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 4, 60
	rldicr %r10, %r0, 4, 59
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2207b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 4, 59
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 80(%r31)
	li %r3, 2
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
2208:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 2, 62
	rldicr %r10, %r0, 2, 61
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2208b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 2, 61
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 80(%r31)
	li %r3, 1
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r7, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -8
	addi %r6, %r5, -8
	addi %r8, %r7, -1
2209:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	rldicl %r3, %r3, 1, 63
	rldicr %r10, %r0, 1, 62
	add %r3, %r3, %r10
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, -8
	addi %r6, %r6, -8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2209b
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	rldicr %r0, %r11, 3, 60
	add %r5, %r5, %r0
	addi %r5, %r5, -16
	ld %r14, 8(%r5)
	ld %r15, 0(%r5)
	li %r16, 0
	li %r17, 0
	li %r18, 0
	li %r20, 0
	li %r8, 64
2210:
	rldicl %r0, %r17, 2, 62
	rldicr %r16, %r16, 2, 61
	add %r16, %r0, %r16
	rldicl %r0, %r14, 2, 62
	rldicr %r17, %r17, 2, 61
	add %r17, %r0, %r17
	rldicl %r0, %r15, 2, 62
	rldicr %r14, %r14, 2, 61
	add %r14, %r0, %r14
	rldicr %r15, %r15, 2, 61
	rldicl %r3, %r18, 2, 62
	rldicr %r12, %r18, 2, 61
	addi %r12, %r12, 1
	subfc %r10, %r12, %r17
	subfe %r9, %r3, %r16
	addze %r0, %r20
	subf %r6, %r0, %r20
	xor %r10, %r10, %r17
	and %r10, %r10, %r6
	xor %r17, %r17, %r10
	xor %r9, %r9, %r16
	and %r9, %r9, %r6
	xor %r16, %r16, %r9
	add %r18, %r18, %r18
	add %r18, %r18, %r0
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2210b
	std %r17, 0(%r5)
	std %r16, 8(%r5)
	li %r6, 2
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	rldicr %r0, %r11, 2, 61
	add %r6, %r6, %r0
	addi %r6, %r6, -8
	add %r0, %r18, %r18
	std %r0, 0(%r6)
	rldicl %r0, %r18, 1, 63
	std %r0, 8(%r6)
	li %r9, 3
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	li %r0, 1
	std %r0, 0(%r9)
	std %r18, 8(%r9)
	ld %r7, 8(%r9)
	li %r20, 0
	addi %r16, %r20, -1
	subf %r15, %r7, %r16
	li %r18, 0
	li %r17, 64
2211:
	rldicl %r3, %r15, 1, 63
	add %r15, %r15, %r15
	rldicl %r0, %r16, 1, 63
	add %r15, %r15, %r0
	add %r16, %r16, %r16
	subfc %r0, %r7, %r15
	addze %r12, %r20
	or %r3, %r3, %r12
	subf %r12, %r3, %r20
	and %r0, %r7, %r12
	subf %r15, %r0, %r15
	add %r18, %r18, %r18
	add %r18, %r18, %r3
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2211b
	std %r18, 16(%r9)
	li %r19, 18
	mulld %r19, %r19, %r30
	add %r19, %r19, %r31
	addi %r19, %r19, 160
	li %r24, 2
	mulld %r24, %r24, %r30
	add %r24, %r24, %r31
	addi %r24, %r24, 160
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	rldicl %r28, %r11, 63, 1
	addi %r28, %r28, -1
	li %r26, 1
2212:
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	subf %r5, %r26, %r11
	subf %r5, %r26, %r5
	rldicr %r5, %r5, 3, 60
	add %r5, %r5, %r19
	addi %r5, %r5, -16
	rldicl %r6, %r11, 63, 1
	subf %r6, %r26, %r6
	rldicr %r6, %r6, 3, 60
	add %r6, %r6, %r24
	addi %r6, %r6, -8
	li %r9, 3
	mulld %r9, %r9, %r30
	add %r9, %r9, %r31
	addi %r9, %r9, 160
	rldicr %r0, %r11, 2, 61
	add %r3, %r0, %r24
	addi %r3, %r3, -16
	ld %r10, 0(%r3)
	ld %r12, 8(%r3)
	rldicl %r10, %r10, 63, 1
	rldicr %r12, %r12, 63, 0
	add %r10, %r10, %r12
	std %r10, 24(%r9)
	rldicr %r3, %r26, 3, 60
	add %r3, %r3, %r5
	addi %r3, %r3, -8
	ld %r17, 0(%r3)
	ld %r10, 8(%r3)
	ld %r12, 16(%r3)
	ld %r0, 24(%r3)
	rldicr %r0, %r0, 63, 0
	rldicl %r15, %r12, 63, 1
	add %r15, %r15, %r0
	rldicr %r12, %r12, 63, 0
	rldicl %r16, %r10, 63, 1
	add %r16, %r16, %r12
	rldicr %r10, %r10, 63, 0
	rldicl %r17, %r17, 63, 1
	add %r17, %r17, %r10
	std %r17, 40(%r9)
	std %r16, 48(%r9)
	std %r15, 56(%r9)
	addi %r14, %r9, 40
	li %r6, 1
	ld %r7, 8(%r9)
	ld %r18, 16(%r9)
	subf %r22, %r15, %r7
	li %r20, 0
	mulld %r0, %r18, %r15
	mulhdu %r3, %r18, %r15
	addc %r0, %r0, %r16
	adde %r3, %r3, %r15
	addi %r3, %r3, 1
	mulld %r12, %r3, %r7
	subf %r12, %r12, %r16
	subfc %r17, %r12, %r0
	subfe %r17, %r20, %r20
	add %r3, %r3, %r17
	and %r17, %r17, %r7
	add %r12, %r12, %r17
	subfc %r17, %r7, %r12
	addze %r18, %r3
	subf %r12, %r22, %r20
	or %r12, %r12, %r22
	rldicl %r12, %r12, 1, 63
	addi %r12, %r12, -1
	or %r18, %r18, %r12
	ld %r0, 0(%r14)
	mulld %r0, %r0, %r6
	addi %r3, %r14, -8
	ld %r3, 0(%r3)
	mulhdu %r3, %r3, %r6
	add %r0, %r0, %r3
	ld %r22, 24(%r9)
	mulld %r12, %r18, %r22
	mulhdu %r3, %r18, %r22
	mulld %r17, %r18, %r7
	mulhdu %r6, %r18, %r7
	addc %r17, %r17, %r3
	addze %r6, %r6
	subfc %r0, %r12, %r0
	subfe %r16, %r17, %r16
	subfe %r15, %r6, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	subf %r3, %r3, %r20
	and %r12, %r22, %r3
	and %r17, %r7, %r3
	addc %r0, %r0, %r12
	adde %r16, %r16, %r17
	addze %r15, %r15
	rldicl %r3, %r15, 1, 63
	subf %r18, %r3, %r18
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	subf %r5, %r26, %r11
	subf %r5, %r26, %r5
	rldicr %r5, %r5, 3, 60
	add %r5, %r5, %r19
	addi %r5, %r5, -16
	rldicl %r6, %r11, 63, 1
	subf %r6, %r26, %r6
	rldicr %r6, %r6, 3, 60
	add %r6, %r6, %r24
	addi %r6, %r6, -8
	std %r18, 0(%r6)
	li %r20, 0
	addi %r17, %r20, -1
	li %r3, 0
	li %r22, 1
	addi %r8, %r26, 2
2213:
	ld %r7, 0(%r6)
	mulld %r12, %r7, %r18
	mulhdu %r0, %r7, %r18
	addc %r12, %r12, %r3
	addze %r3, %r0
	ld %r0, 0(%r5)
	addc %r10, %r22, %r17
	subfe %r0, %r12, %r0
	addze %r22, %r20
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2213b
	ld %r0, 0(%r5)
	addc %r10, %r22, %r17
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	subf %r5, %r26, %r11
	subf %r5, %r26, %r5
	rldicr %r5, %r5, 3, 60
	add %r5, %r5, %r19
	addi %r5, %r5, -16
	rldicl %r6, %r11, 63, 1
	subf %r6, %r26, %r6
	rldicr %r6, %r6, 3, 60
	add %r6, %r6, %r24
	addi %r6, %r6, -8
	li %r20, 0
	rldicr %r3, %r26, 3, 60
	add %r3, %r3, %r5
	ld %r0, 16(%r3)
	rldicl %r0, %r0, 1, 63
	subf %r9, %r0, %r20
	add %r10, %r18, %r18
	addi %r10, %r10, -1
	addi %r14, %r18, -1
	rldicl %r14, %r14, 1, 63
	ld %r3, 0(%r5)
	and %r10, %r10, %r9
	addc %r3, %r3, %r10
	std %r3, 0(%r5)
	ld %r7, 8(%r6)
	or %r7, %r7, %r14
	and %r7, %r7, %r9
	ld %r3, 8(%r5)
	adde %r3, %r3, %r7
	std %r3, 8(%r5)
	addi %r5, %r5, 16
	addi %r6, %r6, 16
	add %r18, %r18, %r9
	addi %r8, %r26, 0
2214:
	ld %r7, 0(%r6)
	and %r7, %r7, %r9
	ld %r3, 0(%r5)
	adde %r3, %r3, %r7
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2214b
	ld %r3, 0(%r5)
	addze %r3, %r3
	std %r3, 0(%r5)
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	subf %r5, %r26, %r11
	subf %r5, %r26, %r5
	rldicr %r5, %r5, 3, 60
	add %r5, %r5, %r19
	addi %r5, %r5, -16
	rldicl %r6, %r11, 63, 1
	subf %r6, %r26, %r6
	rldicr %r6, %r6, 3, 60
	add %r6, %r6, %r24
	addi %r6, %r6, -8
	li %r20, 0
	rldicr %r3, %r26, 3, 60
	add %r3, %r3, %r5
	ld %r0, 16(%r3)
	rldicl %r0, %r0, 1, 63
	subf %r9, %r0, %r20
	add %r10, %r18, %r18
	addi %r10, %r10, -1
	addi %r14, %r18, -1
	rldicl %r14, %r14, 1, 63
	ld %r3, 0(%r5)
	and %r10, %r10, %r9
	addc %r3, %r3, %r10
	std %r3, 0(%r5)
	ld %r7, 8(%r6)
	or %r7, %r7, %r14
	and %r7, %r7, %r9
	ld %r3, 8(%r5)
	adde %r3, %r3, %r7
	std %r3, 8(%r5)
	addi %r5, %r5, 16
	addi %r6, %r6, 16
	add %r18, %r18, %r9
	addi %r8, %r26, 0
2215:
	ld %r7, 0(%r6)
	and %r7, %r7, %r9
	ld %r3, 0(%r5)
	adde %r3, %r3, %r7
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2215b
	ld %r3, 0(%r5)
	addze %r3, %r3
	std %r3, 0(%r5)
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	subf %r5, %r26, %r11
	subf %r5, %r26, %r5
	rldicr %r5, %r5, 3, 60
	add %r5, %r5, %r19
	addi %r5, %r5, -16
	rldicl %r6, %r11, 63, 1
	subf %r6, %r26, %r6
	rldicr %r6, %r6, 3, 60
	add %r6, %r6, %r24
	addi %r6, %r6, -8
	add %r0, %r18, %r18
	std %r0, 0(%r6)
	rldicl %r3, %r18, 1, 63
	ld %r0, 8(%r6)
	add %r0, %r0, %r3
	std %r0, 8(%r6)
	addi %r26, %r26, 1
	addi %r28, %r28, -1
	cmpldi %cr0, %r28, 0
	bne %cr0, 2212b
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r11, %r29, -6
	rldicl %r11, %r11, 63, 1
	addi %r8, %r11, 0
	li %r9, 0
2216:
	ld %r0, 0(%r5)
	or %r9, %r9, %r0
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2216b
	li %r3, 0
	subf %r3, %r9, %r3
	or %r3, %r3, %r9
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	stw %r3, 48(%r31)
	li %r11, 1
2217:
	lwz %r10, 84(%r31)
	and %r3, %r10, %r11
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	addi %r12, %r3, -1
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	rldicr %r0, %r11, 3, 60
	add %r6, %r5, %r0
	subf %r8, %r11, %r7
2218:
	ld %r0, 0(%r5)
	ld %r3, 0(%r6)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2218b
	addi %r8, %r11, 0
2219:
	ld %r0, 0(%r5)
	and %r0, %r0, %r12
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2219b
	rldicl %r7, %r29, 63, 1
	rldicr %r11, %r11, 1, 62
	subf %r0, %r7, %r11
	rldicl %r0, %r0, 1, 63
	cmpldi %cr0, %r0, 0
	bne %cr0, 2217b
	lwz %r10, 88(%r31)
	li %r3, 32
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
2220:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 32, 31
	rldicl %r6, %r0, 32, 32
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2220b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 32, 32
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 88(%r31)
	li %r3, 16
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
2221:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 48, 15
	rldicl %r6, %r0, 48, 16
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2221b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 48, 16
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 88(%r31)
	li %r3, 8
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
2222:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 56, 7
	rldicl %r6, %r0, 56, 8
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2222b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 56, 8
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 88(%r31)
	li %r3, 4
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
2223:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 60, 3
	rldicl %r6, %r0, 60, 4
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2223b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 60, 4
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 88(%r31)
	li %r3, 2
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
2224:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 62, 1
	rldicl %r6, %r0, 62, 2
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2224b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 62, 2
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	lwz %r10, 88(%r31)
	li %r3, 1
	and %r3, %r10, %r3
	li %r0, 0
	subf %r0, %r3, %r0
	or %r3, %r3, %r0
	rldicl %r3, %r3, 1, 63
	li %r0, 0
	subf %r9, %r3, %r0
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicl %r7, %r29, 63, 1
	addi %r8, %r7, -1
2225:
	ld %r0, 0(%r5)
	ld %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r6, %r0, 63, 1
	add %r3, %r6, %r3
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2225b
	ld %r0, 0(%r5)
	rldicl %r3, %r0, 63, 1
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	std %r3, 0(%r5)
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r3, 92(%r31)
	ld %r0, 0(%r5)
	subf %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r29, %r29, -2
	rldicl %r29, %r29, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	mflr %r10
	li %r5, 9
	li %r6, 30
	li %r7, 4
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 5
	li %r6, 25
	li %r7, 9
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	li %r5, 5
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2226f
	addi %r8, %r29, 0
2228:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2228b
	b 2227f
2226:
	rldicl %r8, %r29, 63, 1
2229:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2229b
2227:
	mflr %r10
	li %r5, 6
	li %r6, 25
	li %r7, 4
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	li %r5, 6
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2230f
	addi %r8, %r29, 0
2232:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2232b
	b 2231f
2230:
	rldicl %r8, %r29, 63, 1
2233:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2233b
2231:
	li %r6, 1
	lwz %r0, 0(%r31)
	xor %r0, %r0, %r6
	lwz %r3, 4(%r31)
	xor %r3, %r3, %r6
	and %r0, %r0, %r3
	lwz %r3, 28(%r31)
	and %r0, %r0, %r3
	lwz %r3, 32(%r31)
	and %r0, %r0, %r3
	lwz %r3, 36(%r31)
	xor %r3, %r3, %r6
	and %r0, %r0, %r3
	lwz %r3, 40(%r31)
	xor %r3, %r3, %r6
	and %r0, %r0, %r3
	lwz %r3, 48(%r31)
	and %r0, %r0, %r3
	stw %r0, 152(%r31)
	addi %r5, %r21, 0
	addi %r8, %r25, 0
	lwz %r9, 152(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 5
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2234:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2234b
	addi %r5, %r23, 0
	addi %r8, %r25, 0
	lwz %r9, 152(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 6
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2235:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2235b
	lwz %r3, 152(%r31)
25:
	li %r11, 44
	mulld %r11, %r11, %r30
	add %r11, %r11, %r31
	addi %r11, %r11, 160
	ld %r14, 0(%r11)
	ld %r15, 8(%r11)
	ld %r16, 16(%r11)
	ld %r17, 24(%r11)
	ld %r18, 32(%r11)
	ld %r19, 40(%r11)
	ld %r20, 48(%r11)
	ld %r21, 56(%r11)
	ld %r22, 64(%r11)
	ld %r23, 72(%r11)
	ld %r24, 80(%r11)
	ld %r25, 88(%r11)
	ld %r26, 96(%r11)
	ld %r27, 104(%r11)
	ld %r28, 112(%r11)
	ld %r29, 120(%r11)
	ld %r30, 128(%r11)
	ld %r31, 136(%r11)
	li %r0, 0
	rldicr %r3, %r3, 32, 31
	rldicl %r3, %r3, 32, 32
	li %r4, 0
	li %r5, 0
	li %r6, 0
	li %r7, 0
	li %r8, 0
	li %r9, 0
	li %r10, 0
	li %r11, 0
	li %r12, 0
	addc %r0, %r0, %r0
	blr
