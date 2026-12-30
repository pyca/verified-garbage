// The functions of `src/internal/vg_ffdh_generate_key_cached.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_generate_key_cached:
	addi %r11, %r1, 104
	ld %r11, 0(%r11)
	addi %r12, %r1, 120
	ld %r12, 0(%r12)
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
	ld %r0, 0(%r12)
	ld %r6, 8(%r12)
	ld %r11, 16(%r12)
	std %r12, 0(%r23)
	std %r0, 8(%r23)
	std %r6, 16(%r23)
	std %r11, 24(%r23)
	std %r3, 64(%r23)
	std %r4, 72(%r23)
	std %r5, 80(%r23)
	std %r10, 88(%r23)
	addi %r3, %r7, 0
	addi %r4, %r8, 0
	addi %r5, %r9, 0
	addi %r21, %r3, 0
	addi %r27, %r4, 0
	addi %r28, %r5, 0
	addi %r11, %r5, 7
	rldicl %r11, %r11, 61, 3
	rldicr %r29, %r11, 3, 60
	addi %r29, %r29, 16
	addi %r10, %r23, 256
	rldicr %r11, %r11, 1, 62
	addi %r31, %r23, 0
	addi %r12, %r21, 0
	addi %r6, %r28, 0
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r15, %r12, %r6
	addi %r15, %r15, -1
	lbz %r0, 0(%r15)
	li %r18, 1
	and %r0, %r0, %r18
	xor %r0, %r0, %r18
	lbz %r15, 0(%r12)
	cmpldi %cr0, %r15, 0
	beq %cr0, 20f
	b 21f
20:
	li %r0, 1
21:
	addi %r16, %r6, -64
	cmpldi %cr0, %r16, 0
	beq %cr0, 22f
	b 23f
22:
	rldicl %r15, %r15, 57, 7
	xor %r15, %r15, %r18
	or %r0, %r0, %r15
23:
	cmpldi %cr0, %r0, 0
	beq %cr0, 24f
	li %r3, 0
	b 25f
24:
	ld %r17, 16(%r23)
	rldicr %r17, %r17, 3, 60
	ld %r18, 8(%r23)
	subf %r17, %r18, %r17
	li %r14, 255
	cmpldi %cr0, %r17, 0
	beq %cr0, 26f
27:
	rldicl %r14, %r14, 63, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 27b
26:
	ld %r22, 16(%r23)
	subf %r22, %r22, %r28
	ld %r24, 88(%r23)
	ld %r25, 64(%r23)
	addi %r6, %r28, 0
	li %r4, 0
28:
	lbz %r16, 0(%r24)
	li %r0, 0
	subf %r17, %r22, %r4
	rldicl %r17, %r17, 1, 63
	subf %r17, %r17, %r0
	xor %r18, %r4, %r22
	addi %r18, %r18, -1
	rldicl %r18, %r18, 1, 63
	subf %r18, %r18, %r0
	li %r19, 255
	xor %r20, %r19, %r14
	and %r20, %r20, %r18
	xor %r20, %r20, %r19
	or %r20, %r20, %r17
	xor %r20, %r20, %r17
	and %r16, %r16, %r20
	stb %r16, 0(%r25)
	addi %r24, %r24, 1
	addi %r25, %r25, 1
	addi %r4, %r4, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 28b
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	ld %r12, 64(%r23)
	ld %r6, 72(%r23)
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r23, 256
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
29:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 29b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	addi %r8, %r10, 0
	li %r9, 6
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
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
210:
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
	bne %cr0, 210b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r23, 256
	li %r14, 5
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
211:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 211b
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	rldicr %r0, %r28, 1, 62
	add %r0, %r0, %r28
	subf %r0, %r0, %r27
	cmpldi %cr0, %r0, 0
	beq %cr0, 212f
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	b 213f
212:
	rldicr %r12, %r28, 1, 62
	add %r12, %r12, %r21
	addi %r6, %r28, 0
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
213:
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r20, 0
214:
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
	bne %cr0, 214b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r26, %r20, 0
	addi %r10, %r23, 256
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 5
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
215:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 215b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r26, %r26, %r19
	xor %r26, %r26, %r19
	cmpldi %cr0, %r26, 0
	beq %cr0, 216f
	ld %r30, 0(%r23)
	ld %r27, 64(%r23)
	ld %r21, 24(%r23)
	li %r3, 1
	rldicl %r9, %r11, 63, 1
	mulld %r9, %r9, %r3
	rldicr %r9, %r9, 3, 60
	add %r8, %r30, %r9
	addi %r8, %r8, 24
	addi %r15, %r8, 0
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
218:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 218b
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
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
219:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 219b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 1
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r24, %r21, 0
220:
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 6
	li %r7, 6
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r16, 0
	addi %r19, %r24, -1
	li %r0, 0
	mulld %r18, %r21, %r0
	add %r19, %r19, %r18
	rldicr %r18, %r28, 3, 60
	subf %r18, %r18, %r19
	rldicl %r18, %r18, 1, 63
	cmpldi %cr0, %r18, 0
	beq %cr0, 221f
	rldicl %r18, %r19, 61, 3
	subf %r18, %r18, %r28
	addi %r18, %r18, -1
	add %r17, %r27, %r18
	lbz %r20, 0(%r17)
	li %r0, 7
	and %r18, %r19, %r0
	cmpldi %cr0, %r18, 0
	beq %cr0, 223f
224:
	rldicl %r20, %r20, 63, 1
	addi %r18, %r18, -1
	cmpldi %cr0, %r18, 0
	bne %cr0, 224b
223:
	li %r0, 1
	and %r20, %r20, %r0
	b 222f
221:
	li %r20, 0
222:
	or %r16, %r16, %r20
	addi %r19, %r24, -1
	li %r0, 1
	mulld %r18, %r21, %r0
	add %r19, %r19, %r18
	rldicr %r18, %r28, 3, 60
	subf %r18, %r18, %r19
	rldicl %r18, %r18, 1, 63
	cmpldi %cr0, %r18, 0
	beq %cr0, 225f
	rldicl %r18, %r19, 61, 3
	subf %r18, %r18, %r28
	addi %r18, %r18, -1
	add %r17, %r27, %r18
	lbz %r20, 0(%r17)
	li %r0, 7
	and %r18, %r19, %r0
	cmpldi %cr0, %r18, 0
	beq %cr0, 227f
228:
	rldicl %r20, %r20, 63, 1
	addi %r18, %r18, -1
	cmpldi %cr0, %r18, 0
	bne %cr0, 228b
227:
	li %r0, 1
	and %r20, %r20, %r0
	b 226f
225:
	li %r20, 0
226:
	rldicr %r20, %r20, 1, 62
	or %r16, %r16, %r20
	addi %r19, %r24, -1
	li %r0, 2
	mulld %r18, %r21, %r0
	add %r19, %r19, %r18
	rldicr %r18, %r28, 3, 60
	subf %r18, %r18, %r19
	rldicl %r18, %r18, 1, 63
	cmpldi %cr0, %r18, 0
	beq %cr0, 229f
	rldicl %r18, %r19, 61, 3
	subf %r18, %r18, %r28
	addi %r18, %r18, -1
	add %r17, %r27, %r18
	lbz %r20, 0(%r17)
	li %r0, 7
	and %r18, %r19, %r0
	cmpldi %cr0, %r18, 0
	beq %cr0, 231f
232:
	rldicl %r20, %r20, 63, 1
	addi %r18, %r18, -1
	cmpldi %cr0, %r18, 0
	bne %cr0, 232b
231:
	li %r0, 1
	and %r20, %r20, %r0
	b 230f
229:
	li %r20, 0
230:
	rldicr %r20, %r20, 2, 61
	or %r16, %r16, %r20
	addi %r19, %r24, -1
	li %r0, 3
	mulld %r18, %r21, %r0
	add %r19, %r19, %r18
	rldicr %r18, %r28, 3, 60
	subf %r18, %r18, %r19
	rldicl %r18, %r18, 1, 63
	cmpldi %cr0, %r18, 0
	beq %cr0, 233f
	rldicl %r18, %r19, 61, 3
	subf %r18, %r18, %r28
	addi %r18, %r18, -1
	add %r17, %r27, %r18
	lbz %r20, 0(%r17)
	li %r0, 7
	and %r18, %r19, %r0
	cmpldi %cr0, %r18, 0
	beq %cr0, 235f
236:
	rldicl %r20, %r20, 63, 1
	addi %r18, %r18, -1
	cmpldi %cr0, %r18, 0
	bne %cr0, 236b
235:
	li %r0, 1
	and %r20, %r20, %r0
	b 234f
233:
	li %r20, 0
234:
	rldicr %r20, %r20, 3, 60
	or %r16, %r16, %r20
	addi %r19, %r24, -1
	li %r0, 4
	mulld %r18, %r21, %r0
	add %r19, %r19, %r18
	rldicr %r18, %r28, 3, 60
	subf %r18, %r18, %r19
	rldicl %r18, %r18, 1, 63
	cmpldi %cr0, %r18, 0
	beq %cr0, 237f
	rldicl %r18, %r19, 61, 3
	subf %r18, %r18, %r28
	addi %r18, %r18, -1
	add %r17, %r27, %r18
	lbz %r20, 0(%r17)
	li %r0, 7
	and %r18, %r19, %r0
	cmpldi %cr0, %r18, 0
	beq %cr0, 239f
240:
	rldicl %r20, %r20, 63, 1
	addi %r18, %r18, -1
	cmpldi %cr0, %r18, 0
	bne %cr0, 240b
239:
	li %r0, 1
	and %r20, %r20, %r0
	b 238f
237:
	li %r20, 0
238:
	rldicr %r20, %r20, 4, 59
	or %r16, %r16, %r20
	addi %r26, %r16, 0
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
241:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 241b
	li %r25, 0
242:
	addi %r3, %r25, 2
	rldicl %r9, %r11, 63, 1
	mulld %r9, %r9, %r3
	rldicr %r9, %r9, 3, 60
	add %r8, %r30, %r9
	addi %r8, %r8, 24
	addi %r15, %r8, 0
	li %r14, 3
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
243:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 243b
	xor %r4, %r25, %r26
	addi %r4, %r4, -1
	rldicl %r4, %r4, 1, 63
	li %r0, 0
	subf %r20, %r4, %r0
	li %r8, 3
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 4
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	li %r5, 5
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
244:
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
	bne %cr0, 244b
	addi %r25, %r25, 1
	addi %r3, %r25, 2
	rldicl %r9, %r11, 63, 1
	mulld %r9, %r9, %r3
	rldicr %r9, %r9, 3, 60
	add %r8, %r30, %r9
	addi %r8, %r8, 24
	addi %r15, %r8, 0
	li %r14, 3
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
245:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 245b
	xor %r4, %r25, %r26
	addi %r4, %r4, -1
	rldicl %r4, %r4, 1, 63
	li %r0, 0
	subf %r20, %r4, %r0
	li %r8, 3
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 5
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	li %r5, 4
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
246:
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
	bne %cr0, 246b
	addi %r25, %r25, 1
	addi %r3, %r25, -32
	cmpldi %cr0, %r3, 0
	bne %cr0, 242b
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 6
	li %r7, 4
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r24, %r24, -1
	cmpldi %cr0, %r24, 0
	bne %cr0, 220b
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 6
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r31, %r23, 0
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
247:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 247b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	addi %r8, %r10, 0
	li %r9, 6
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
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
248:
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
	bne %cr0, 248b
	lwz %r0, 0(%r14)
	subf %r0, %r20, %r0
	rldicl %r0, %r0, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	addi %r10, %r23, 256
	li %r14, 5
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
249:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 249b
	li %r26, 0
	addi %r26, %r26, -1
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 5
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
250:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 250b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r26, %r26, %r19
	xor %r26, %r26, %r19
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
251:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 251b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r26, %r26, %r19
	xor %r26, %r26, %r19
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 6
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
252:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 252b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r26, %r26, %r19
	xor %r26, %r26, %r19
	ld %r27, 80(%r23)
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r28
	addi %r15, %r15, -1
	addi %r16, %r27, 0
	addi %r17, %r28, 0
253:
	lbz %r0, 0(%r15)
	and %r0, %r0, %r26
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 253b
	li %r3, 1
	and %r3, %r3, %r26
	li %r0, 3
	rldicr %r3, %r3, 1, 62
	subf %r3, %r3, %r0
	b 217f
216:
	ld %r27, 80(%r23)
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r28
	addi %r15, %r15, -1
	addi %r16, %r27, 0
	addi %r17, %r28, 0
254:
	lbz %r0, 0(%r15)
	and %r0, %r0, %r26
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 254b
	li %r3, 1
	and %r3, %r3, %r26
	li %r3, 2
217:
	addi %r12, %r3, -1
	li %r0, 0
	subf %r17, %r12, %r0
	or %r17, %r17, %r12
	rldicl %r17, %r17, 1, 63
	addi %r17, %r17, -1
	ld %r25, 64(%r23)
	addi %r6, %r28, 0
255:
	lbz %r16, 0(%r25)
	and %r16, %r16, %r17
	stb %r16, 0(%r25)
	addi %r25, %r25, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 255b
25:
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
	blr
