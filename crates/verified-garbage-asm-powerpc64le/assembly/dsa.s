// The functions of `src/dsa.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_derive_key:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -112(%r1)
	addi %r12, %r1, 0
	ld %r11, 240(%r12)
	std %r11, 96(%r12)
	addi %r11, %r10, 0
	std %r14, 104(%r11)
	std %r15, 112(%r11)
	std %r16, 120(%r11)
	std %r17, 128(%r11)
	std %r18, 136(%r11)
	std %r19, 144(%r11)
	std %r20, 152(%r11)
	std %r22, 160(%r11)
	std %r23, 168(%r11)
	std %r24, 176(%r11)
	std %r25, 184(%r11)
	std %r26, 192(%r11)
	std %r27, 200(%r11)
	std %r28, 208(%r11)
	std %r29, 216(%r11)
	std %r30, 224(%r11)
	std %r31, 232(%r11)
	std %r2, 240(%r11)
	std %r21, 248(%r11)
	addi %r21, %r11, 0
	addi %r27, %r5, 0
	addi %r28, %r8, 0
	addi %r26, %r3, 0
	rldicr %r0, %r9, 16, 47
	add %r2, %r7, %r0
	addi %r12, %r27, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
20:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	cmpldi %cr0, %r16, 0
	beq %cr0, 21f
	add %r14, %r12, %r6
	subf %r14, %r16, %r14
	lbz %r0, 0(%r14)
	rldicl %r0, %r0, 57, 7
	li %r3, 1
	xor %r0, %r0, %r3
	b 22f
21:
	li %r0, 1
22:
	cmpldi %cr0, %r0, 0
	beq %cr0, 23f
	addi %r16, %r26, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r0, %r0, %r17
	add %r17, %r17, %r0
	add %r17, %r17, %r0
	li %r0, 0
25:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 25b
	li %r3, 0
	b 24f
23:
	addi %r24, %r16, 0
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
26:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 26b
	cmpldi %cr0, %r16, 0
	beq %cr0, 27f
	add %r14, %r12, %r6
	subf %r14, %r16, %r14
	lbz %r0, 0(%r14)
	rldicl %r0, %r0, 57, 7
	li %r3, 1
	xor %r0, %r0, %r3
	b 28f
27:
	li %r0, 1
28:
	cmpldi %cr0, %r0, 0
	beq %cr0, 29f
	addi %r16, %r26, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r0, %r0, %r17
	add %r17, %r17, %r0
	add %r17, %r17, %r0
	li %r0, 0
211:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 211b
	li %r3, 0
	b 210f
29:
	addi %r25, %r16, 0
	rldicr %r0, %r16, 32, 31
	add %r2, %r2, %r0
	li %r0, 1
	addi %r3, %r24, -128
	addi %r4, %r25, -20
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 212f
	b 213f
212:
	li %r0, 0
213:
	addi %r3, %r24, -256
	addi %r4, %r25, -20
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 214f
	b 215f
214:
	li %r0, 0
215:
	addi %r3, %r24, -256
	addi %r4, %r25, -28
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 216f
	b 217f
216:
	li %r0, 0
217:
	addi %r3, %r24, -256
	addi %r4, %r25, -32
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 218f
	b 219f
218:
	li %r0, 0
219:
	addi %r3, %r24, -384
	addi %r4, %r25, -32
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 220f
	b 221f
220:
	li %r0, 0
221:
	cmpldi %cr0, %r0, 0
	beq %cr0, 222f
	addi %r16, %r26, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r0, %r0, %r17
	add %r17, %r17, %r0
	add %r17, %r17, %r0
	li %r0, 0
224:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 224b
	li %r3, 0
	b 223f
222:
	addi %r12, %r27, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	add %r14, %r12, %r6
	addi %r14, %r14, -1
	lbz %r0, 0(%r14)
	li %r3, 1
	and %r0, %r0, %r3
	xor %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 225f
	addi %r16, %r26, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r0, %r0, %r17
	add %r17, %r17, %r0
	add %r17, %r17, %r0
	li %r0, 0
227:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 227b
	li %r3, 0
	b 226f
225:
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	add %r14, %r12, %r6
	addi %r14, %r14, -1
	lbz %r0, 0(%r14)
	li %r3, 1
	and %r0, %r0, %r3
	xor %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 228f
	addi %r16, %r26, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r0, %r0, %r17
	add %r17, %r17, %r0
	add %r17, %r17, %r0
	li %r0, 0
230:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 230b
	li %r3, 0
	b 229f
228:
	rldicr %r23, %r2, 48, 15
	rldicl %r23, %r23, 16, 48
	li %r11, 28
	mulld %r23, %r23, %r11
	addi %r23, %r23, 704
	add %r23, %r23, %r21
	addi %r31, %r23, 0
	addi %r10, %r23, 256
	li %r11, 8
	li %r29, 48
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	addi %r30, %r27, 0
	rldicr %r31, %r2, 48, 15
	rldicl %r31, %r31, 16, 48
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
	li %r0, 0
231:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 231b
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
232:
	lbz %r24, 0(%r30)
	rldicr %r24, %r24, 56, 7
	addi %r30, %r30, 1
	li %r25, 8
233:
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	addi %r17, %r11, 0
	rldicl %r20, %r24, 1, 63
	rldicr %r24, %r24, 1, 62
234:
	lwz %r0, 0(%r15)
	add %r0, %r0, %r0
	add %r0, %r0, %r20
	stw %r0, 0(%r14)
	rldicl %r20, %r0, 32, 32
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 234b
	stw %r20, 0(%r14)
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	addi %r17, %r11, 0
235:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	stw %r3, 0(%r16)
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 235b
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 233b
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 232b
	addi %r31, %r23, 0
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
236:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 236b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
237:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 237b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r3, %r3, %r0
	li %r4, 1
	and %r3, %r3, %r4
	xor %r0, %r3, %r4
	cmpldi %cr0, %r0, 0
	beq %cr0, 238f
	addi %r16, %r26, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r0, %r0, %r17
	add %r17, %r17, %r0
	add %r17, %r17, %r0
	li %r0, 0
240:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 240b
	li %r3, 0
	b 239f
238:
	mflr %r25
	bl {vg_dsa_setup_p}
	mtlr %r25
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	addi %r3, %r12, 0
	mflr %r25
	bl {vg_dsa_check_elem}
	mtlr %r25
	cmpldi %cr0, %r0, 0
	beq %cr0, 241f
	addi %r16, %r26, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r0, %r0, %r17
	add %r17, %r17, %r0
	add %r17, %r17, %r0
	li %r0, 0
243:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 243b
	li %r3, 0
	b 242f
241:
	addi %r24, %r28, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r20, 0
	addi %r20, %r20, -1
	li %r8, 24
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 24
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r5, %r10, 0
	add %r5, %r5, %r29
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
	addi %r30, %r24, 0
	rldicr %r31, %r2, 32, 31
	rldicl %r31, %r31, 16, 48
	mflr %r25
	bl {vg_bignum_pow_win}
	mtlr %r25
	addi %r31, %r23, 0
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
245:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 245b
	li %r22, 0
	addi %r22, %r22, -1
	li %r20, 0
	addi %r20, %r20, -1
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
246:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 246b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	and %r22, %r22, %r20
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
	li %r20, 0
	addi %r20, %r20, -1
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
248:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 248b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	and %r22, %r22, %r20
	rldicr %r12, %r2, 48, 15
	rldicl %r12, %r12, 16, 48
	li %r0, 28
	mulld %r12, %r12, %r0
	addi %r12, %r12, 704
	add %r12, %r12, %r21
	addi %r12, %r12, 1600
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
249:
	lbz %r0, 0(%r15)
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 249b
	rldicr %r23, %r2, 48, 15
	rldicl %r23, %r23, 16, 48
	li %r11, 28
	mulld %r23, %r23, %r11
	addi %r23, %r23, 704
	add %r23, %r23, %r21
	addi %r31, %r23, 0
	addi %r10, %r23, 256
	li %r11, 8
	li %r29, 48
	addi %r12, %r28, 0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
250:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 250b
	li %r8, 5
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	li %r14, 5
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
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	and %r22, %r22, %r20
	addi %r20, %r22, 0
	addi %r16, %r26, 0
	addi %r14, %r27, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r17, %r17, %r17
	add %r17, %r17, %r0
252:
	lbz %r0, 0(%r14)
	and %r0, %r0, %r20
	stb %r0, 0(%r16)
	addi %r14, %r14, 1
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 252b
	rldicr %r12, %r2, 48, 15
	rldicl %r12, %r12, 16, 48
	li %r0, 28
	mulld %r12, %r12, %r0
	addi %r12, %r12, 704
	add %r12, %r12, %r21
	addi %r12, %r12, 1600
	addi %r14, %r12, 0
	rldicr %r17, %r2, 48, 15
	rldicl %r17, %r17, 16, 48
253:
	lbz %r0, 0(%r14)
	and %r0, %r0, %r20
	stb %r0, 0(%r16)
	addi %r14, %r14, 1
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 253b
	addi %r14, %r28, 0
	rldicr %r17, %r2, 32, 31
	rldicl %r17, %r17, 16, 48
254:
	lbz %r0, 0(%r14)
	and %r0, %r0, %r20
	stb %r0, 0(%r16)
	addi %r14, %r14, 1
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 254b
	li %r0, 1
	and %r3, %r20, %r0
242:
239:
229:
226:
223:
210:
24:
	ld %r14, 104(%r21)
	ld %r15, 112(%r21)
	ld %r16, 120(%r21)
	ld %r17, 128(%r21)
	ld %r18, 136(%r21)
	ld %r19, 144(%r21)
	ld %r20, 152(%r21)
	ld %r22, 160(%r21)
	ld %r23, 168(%r21)
	ld %r24, 176(%r21)
	ld %r25, 184(%r21)
	ld %r26, 192(%r21)
	ld %r27, 200(%r21)
	ld %r28, 208(%r21)
	ld %r29, 216(%r21)
	ld %r30, 224(%r21)
	ld %r31, 232(%r21)
	ld %r2, 240(%r21)
	ld %r21, 248(%r21)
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
	addi %r1, %r1, 112
	addi %r1, %r1, 32
	blr

vg_dsa_sign_random_prevalidated:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -144(%r1)
	addi %r12, %r1, 0
	ld %r11, 272(%r12)
	std %r11, 96(%r12)
	ld %r11, 280(%r12)
	std %r11, 104(%r12)
	ld %r11, 288(%r12)
	std %r11, 112(%r12)
	ld %r11, 296(%r12)
	std %r11, 120(%r12)
	ld %r11, 304(%r12)
	std %r11, 128(%r12)
	stdu %r1, -304(%r1)
	addi %r12, %r1, 0
	std %r14, 152(%r12)
	std %r15, 160(%r12)
	std %r16, 168(%r12)
	std %r17, 176(%r12)
	std %r18, 184(%r12)
	std %r19, 192(%r12)
	std %r20, 200(%r12)
	std %r21, 208(%r12)
	std %r22, 216(%r12)
	std %r23, 224(%r12)
	std %r24, 232(%r12)
	std %r25, 240(%r12)
	std %r26, 248(%r12)
	std %r27, 256(%r12)
	std %r28, 264(%r12)
	std %r29, 272(%r12)
	std %r30, 280(%r12)
	std %r31, 288(%r12)
	mflr %r0
	std %r0, 296(%r12)
	addi %r18, %r3, 0
	addi %r30, %r5, 0
	addi %r19, %r6, 0
	addi %r20, %r8, 0
	addi %r21, %r9, 0
	addi %r22, %r10, 0
	ld %r23, 408(%r12)
	ld %r24, 416(%r12)
	ld %r3, 400(%r12)
	ld %r4, 424(%r12)
	ld %r5, 432(%r12)
	std %r3, 96(%r12)
	std %r4, 104(%r12)
	std %r5, 112(%r12)
	li %r25, 0
	li %r26, 8
	addi %r12, %r1, 0
	li %r0, 0
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	add %r12, %r19, %r20
	addi %r6, %r21, 0
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
20:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	addi %r28, %r16, 0
	add %r27, %r12, %r6
	subf %r27, %r16, %r27
	lbz %r3, 0(%r27)
	rldicl %r4, %r3, 63, 1
	or %r29, %r3, %r4
	rldicl %r4, %r29, 62, 2
	or %r29, %r29, %r4
	rldicl %r4, %r29, 60, 4
	or %r29, %r29, %r4
	rldicl %r4, %r16, 63, 1
	rldicl %r5, %r3, 63, 1
	or %r4, %r4, %r5
	li %r5, 0
	subf %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	subf %r5, %r16, %r5
	rldicl %r5, %r5, 1, 63
	and %r0, %r4, %r5
	cmpldi %cr0, %r0, 0
	beq %cr0, 21f
23:
	li %r17, 128
	li %r31, 4
24:
	subf %r3, %r25, %r24
	subf %r4, %r28, %r3
	rldicl %r4, %r4, 1, 63
	rldicl %r3, %r3, 1, 63
	li %r5, 1
	xor %r3, %r3, %r5
	and %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	bne %cr0, 25f
	add %r3, %r23, %r25
	addi %r4, %r1, 120
	add %r4, %r4, %r21
	subf %r4, %r28, %r4
	addi %r5, %r28, 0
	addi %r6, %r29, 0
27:
	lbz %r0, 0(%r3)
	and %r0, %r0, %r6
	stb %r0, 0(%r4)
	li %r6, 255
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 27b
	add %r25, %r25, %r28
	addi %r3, %r1, 120
	add %r3, %r3, %r21
	add %r4, %r27, %r28
	addi %r5, %r28, 0
	li %r6, 0
	li %r7, 0
28:
	addi %r3, %r3, -1
	addi %r4, %r4, -1
	lbz %r0, 0(%r3)
	or %r7, %r7, %r0
	lbz %r8, 0(%r4)
	add %r8, %r8, %r6
	subf %r0, %r8, %r0
	rldicl %r6, %r0, 1, 63
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 28b
	li %r0, 0
	subf %r0, %r7, %r0
	rldicl %r0, %r0, 1, 63
	and %r6, %r6, %r0
	cmpldi %cr0, %r6, 0
	bne %cr0, 29f
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	beq %cr0, 211f
	b 212f
211:
	li %r31, 0
212:
	b 210f
29:
	li %r31, 1
210:
	b 26f
25:
	li %r31, 2
26:
	addi %r3, %r31, -4
	cmpldi %cr0, %r3, 0
	beq %cr0, 24b
	addi %r3, %r31, -1
	cmpldi %cr0, %r3, 0
	beq %cr0, 213f
	b 214f
213:
	addi %r3, %r18, 0
	add %r4, %r21, %r21
	addi %r5, %r19, 0
	add %r6, %r20, %r20
	add %r6, %r6, %r20
	add %r6, %r6, %r4
	addi %r7, %r20, 0
	addi %r8, %r1, 120
	addi %r9, %r21, 0
	addi %r10, %r22, 0
	bl {vg_dsa_sign_prevalidated}
	cmplwi %cr0, %r3, 0
	beq %cr0, 215f
	li %r31, 1
	b 216f
215:
	addi %r26, %r26, -1
	cmpldi %cr0, %r26, 0
	bne %cr0, 217f
	li %r31, 0
	b 218f
217:
	li %r31, 4
218:
216:
214:
	addi %r3, %r31, -4
	cmpldi %cr0, %r3, 0
	beq %cr0, 23b
	b 22f
21:
	li %r31, 0
22:
	addi %r3, %r31, -1
	cmpldi %cr0, %r3, 0
	beq %cr0, 219f
	addi %r16, %r18, 0
	add %r17, %r21, %r21
	li %r0, 0
220:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 220b
219:
	addi %r12, %r1, 0
	li %r0, 0
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r25, 0(%r30)
	addi %r3, %r31, 0
	addi %r12, %r1, 0
	ld %r0, 296(%r12)
	mtlr %r0
	ld %r14, 152(%r12)
	ld %r15, 160(%r12)
	ld %r16, 168(%r12)
	ld %r17, 176(%r12)
	ld %r18, 184(%r12)
	ld %r19, 192(%r12)
	ld %r20, 200(%r12)
	ld %r21, 208(%r12)
	ld %r22, 216(%r12)
	ld %r23, 224(%r12)
	ld %r24, 232(%r12)
	ld %r25, 240(%r12)
	ld %r26, 248(%r12)
	ld %r27, 256(%r12)
	ld %r28, 264(%r12)
	ld %r29, 272(%r12)
	ld %r30, 280(%r12)
	ld %r31, 288(%r12)
	addi %r1, %r1, 304
	li %r0, 0
	stdu %r1, -304(%r1)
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
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	addi %r1, %r1, 304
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
	addi %r1, %r1, 144
	addi %r1, %r1, 32
	blr

vg_dsa_generate_key:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -128(%r1)
	addi %r12, %r1, 0
	ld %r11, 256(%r12)
	std %r11, 96(%r12)
	ld %r11, 264(%r12)
	std %r11, 104(%r12)
	ld %r11, 272(%r12)
	std %r11, 112(%r12)
	stdu %r1, -304(%r1)
	addi %r12, %r1, 0
	std %r14, 152(%r12)
	std %r15, 160(%r12)
	std %r16, 168(%r12)
	std %r17, 176(%r12)
	std %r18, 184(%r12)
	std %r19, 192(%r12)
	std %r20, 200(%r12)
	std %r21, 208(%r12)
	std %r22, 216(%r12)
	std %r23, 224(%r12)
	std %r24, 232(%r12)
	std %r25, 240(%r12)
	std %r26, 248(%r12)
	std %r27, 256(%r12)
	std %r28, 264(%r12)
	std %r29, 272(%r12)
	std %r30, 280(%r12)
	std %r31, 288(%r12)
	mflr %r0
	std %r0, 296(%r12)
	addi %r18, %r3, 0
	addi %r30, %r5, 0
	addi %r19, %r6, 0
	addi %r20, %r8, 0
	addi %r21, %r9, 0
	addi %r23, %r10, 0
	ld %r24, 400(%r12)
	ld %r22, 408(%r12)
	ld %r26, 416(%r12)
	std %r26, 96(%r12)
	li %r25, 0
	addi %r12, %r1, 0
	li %r0, 0
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	addi %r3, %r19, 0
	add %r4, %r20, %r20
	add %r4, %r4, %r21
	addi %r5, %r20, 0
	addi %r6, %r21, 0
	addi %r7, %r22, 0
	addi %r8, %r26, 0
	bl {vg_dsa_check_parameters}
	cmplwi %cr0, %r3, 0
	beq %cr0, 20f
	add %r12, %r19, %r20
	addi %r6, %r21, 0
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
22:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 22b
	addi %r28, %r16, 0
	add %r27, %r12, %r6
	subf %r27, %r16, %r27
	lbz %r3, 0(%r27)
	rldicl %r4, %r3, 63, 1
	or %r29, %r3, %r4
	rldicl %r4, %r29, 62, 2
	or %r29, %r29, %r4
	rldicl %r4, %r29, 60, 4
	or %r29, %r29, %r4
	rldicl %r4, %r16, 63, 1
	rldicl %r5, %r3, 63, 1
	or %r4, %r4, %r5
	li %r5, 0
	subf %r4, %r4, %r5
	rldicl %r4, %r4, 1, 63
	subf %r5, %r16, %r5
	rldicl %r5, %r5, 1, 63
	and %r0, %r4, %r5
	cmpldi %cr0, %r0, 0
	beq %cr0, 23f
	li %r17, 128
	li %r31, 4
25:
	subf %r3, %r25, %r24
	subf %r4, %r28, %r3
	rldicl %r4, %r4, 1, 63
	rldicl %r3, %r3, 1, 63
	li %r5, 1
	xor %r3, %r3, %r5
	and %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	bne %cr0, 26f
	add %r3, %r23, %r25
	addi %r4, %r1, 120
	add %r4, %r4, %r21
	subf %r4, %r28, %r4
	addi %r5, %r28, 0
	addi %r6, %r29, 0
28:
	lbz %r0, 0(%r3)
	and %r0, %r0, %r6
	stb %r0, 0(%r4)
	li %r6, 255
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 28b
	add %r25, %r25, %r28
	addi %r3, %r1, 120
	add %r3, %r3, %r21
	add %r4, %r27, %r28
	addi %r5, %r28, 0
	li %r6, 0
	li %r7, 0
29:
	addi %r3, %r3, -1
	addi %r4, %r4, -1
	lbz %r0, 0(%r3)
	or %r7, %r7, %r0
	lbz %r8, 0(%r4)
	add %r8, %r8, %r6
	subf %r0, %r8, %r0
	rldicl %r6, %r0, 1, 63
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 29b
	li %r0, 0
	subf %r0, %r7, %r0
	rldicl %r0, %r0, 1, 63
	and %r6, %r6, %r0
	cmpldi %cr0, %r6, 0
	bne %cr0, 210f
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	beq %cr0, 212f
	b 213f
212:
	li %r31, 0
213:
	b 211f
210:
	li %r31, 1
211:
	b 27f
26:
	li %r31, 2
27:
	addi %r3, %r31, -4
	cmpldi %cr0, %r3, 0
	beq %cr0, 25b
	addi %r3, %r31, -1
	cmpldi %cr0, %r3, 0
	beq %cr0, 214f
	b 215f
214:
	addi %r3, %r18, 0
	add %r4, %r20, %r20
	add %r4, %r4, %r20
	add %r4, %r4, %r21
	add %r4, %r4, %r21
	addi %r5, %r19, 0
	add %r6, %r20, %r20
	add %r6, %r6, %r21
	addi %r7, %r20, 0
	addi %r8, %r1, 120
	addi %r9, %r21, 0
	addi %r10, %r22, 0
	bl {vg_dsa_derive_key_checked}
	cmplwi %cr0, %r3, 0
	beq %cr0, 216f
	li %r31, 1
	b 217f
216:
	li %r31, 0
217:
215:
	b 24f
23:
	li %r31, 0
24:
	b 21f
20:
	li %r31, 0
21:
	addi %r3, %r31, -1
	cmpldi %cr0, %r3, 0
	beq %cr0, 218f
	addi %r16, %r18, 0
	add %r17, %r20, %r20
	add %r17, %r17, %r20
	add %r17, %r17, %r21
	add %r17, %r17, %r21
	li %r0, 0
219:
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 219b
218:
	addi %r12, %r1, 0
	li %r0, 0
	std %r0, 120(%r12)
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r25, 0(%r30)
	addi %r3, %r31, 0
	addi %r12, %r1, 0
	ld %r0, 296(%r12)
	mtlr %r0
	ld %r14, 152(%r12)
	ld %r15, 160(%r12)
	ld %r16, 168(%r12)
	ld %r17, 176(%r12)
	ld %r18, 184(%r12)
	ld %r19, 192(%r12)
	ld %r20, 200(%r12)
	ld %r21, 208(%r12)
	ld %r22, 216(%r12)
	ld %r23, 224(%r12)
	ld %r24, 232(%r12)
	ld %r25, 240(%r12)
	ld %r26, 248(%r12)
	ld %r27, 256(%r12)
	ld %r28, 264(%r12)
	ld %r29, 272(%r12)
	ld %r30, 280(%r12)
	ld %r31, 288(%r12)
	addi %r1, %r1, 304
	li %r0, 0
	stdu %r1, -304(%r1)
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
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	std %r0, 144(%r12)
	std %r0, 152(%r12)
	std %r0, 160(%r12)
	std %r0, 168(%r12)
	std %r0, 176(%r12)
	std %r0, 184(%r12)
	std %r0, 192(%r12)
	std %r0, 200(%r12)
	std %r0, 208(%r12)
	std %r0, 216(%r12)
	std %r0, 224(%r12)
	std %r0, 232(%r12)
	std %r0, 240(%r12)
	std %r0, 248(%r12)
	std %r0, 256(%r12)
	std %r0, 264(%r12)
	addi %r1, %r1, 304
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
	addi %r1, %r1, 128
	addi %r1, %r1, 32
	blr

vg_dsa_validate_public_key:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	addi %r11, %r7, 0
	std %r14, 104(%r11)
	std %r15, 112(%r11)
	std %r16, 120(%r11)
	std %r17, 128(%r11)
	std %r18, 136(%r11)
	std %r19, 144(%r11)
	std %r20, 152(%r11)
	std %r22, 160(%r11)
	std %r23, 168(%r11)
	std %r24, 176(%r11)
	std %r25, 184(%r11)
	std %r26, 192(%r11)
	std %r27, 200(%r11)
	std %r28, 208(%r11)
	std %r29, 216(%r11)
	std %r30, 224(%r11)
	std %r31, 232(%r11)
	std %r2, 240(%r11)
	std %r21, 248(%r11)
	addi %r21, %r11, 0
	addi %r27, %r3, 0
	li %r28, 0
	li %r26, 0
	rldicr %r0, %r6, 16, 47
	add %r2, %r5, %r0
	addi %r12, %r27, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
20:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	cmpldi %cr0, %r16, 0
	beq %cr0, 21f
	add %r14, %r12, %r6
	subf %r14, %r16, %r14
	lbz %r0, 0(%r14)
	rldicl %r0, %r0, 57, 7
	li %r3, 1
	xor %r0, %r0, %r3
	b 22f
21:
	li %r0, 1
22:
	cmpldi %cr0, %r0, 0
	beq %cr0, 23f
	li %r3, 0
	b 24f
23:
	addi %r24, %r16, 0
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
25:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 25b
	cmpldi %cr0, %r16, 0
	beq %cr0, 26f
	add %r14, %r12, %r6
	subf %r14, %r16, %r14
	lbz %r0, 0(%r14)
	rldicl %r0, %r0, 57, 7
	li %r3, 1
	xor %r0, %r0, %r3
	b 27f
26:
	li %r0, 1
27:
	cmpldi %cr0, %r0, 0
	beq %cr0, 28f
	li %r3, 0
	b 29f
28:
	addi %r25, %r16, 0
	rldicr %r0, %r16, 32, 31
	add %r2, %r2, %r0
	li %r0, 1
	addi %r3, %r24, -128
	addi %r4, %r25, -20
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 210f
	b 211f
210:
	li %r0, 0
211:
	addi %r3, %r24, -256
	addi %r4, %r25, -20
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 212f
	b 213f
212:
	li %r0, 0
213:
	addi %r3, %r24, -256
	addi %r4, %r25, -28
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 214f
	b 215f
214:
	li %r0, 0
215:
	addi %r3, %r24, -256
	addi %r4, %r25, -32
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 216f
	b 217f
216:
	li %r0, 0
217:
	addi %r3, %r24, -384
	addi %r4, %r25, -32
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 218f
	b 219f
218:
	li %r0, 0
219:
	cmpldi %cr0, %r0, 0
	beq %cr0, 220f
	li %r3, 0
	b 221f
220:
	addi %r12, %r27, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	add %r14, %r12, %r6
	addi %r14, %r14, -1
	lbz %r0, 0(%r14)
	li %r3, 1
	and %r0, %r0, %r3
	xor %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 222f
	li %r3, 0
	b 223f
222:
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	add %r14, %r12, %r6
	addi %r14, %r14, -1
	lbz %r0, 0(%r14)
	li %r3, 1
	and %r0, %r0, %r3
	xor %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 224f
	li %r3, 0
	b 225f
224:
	rldicr %r23, %r2, 48, 15
	rldicl %r23, %r23, 16, 48
	li %r11, 28
	mulld %r23, %r23, %r11
	addi %r23, %r23, 704
	add %r23, %r23, %r21
	addi %r31, %r23, 0
	addi %r10, %r23, 256
	li %r11, 8
	li %r29, 48
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	addi %r30, %r27, 0
	rldicr %r31, %r2, 48, 15
	rldicl %r31, %r31, 16, 48
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
	li %r0, 0
226:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 226b
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
227:
	lbz %r24, 0(%r30)
	rldicr %r24, %r24, 56, 7
	addi %r30, %r30, 1
	li %r25, 8
228:
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	addi %r17, %r11, 0
	rldicl %r20, %r24, 1, 63
	rldicr %r24, %r24, 1, 62
229:
	lwz %r0, 0(%r15)
	add %r0, %r0, %r0
	add %r0, %r0, %r20
	stw %r0, 0(%r14)
	rldicl %r20, %r0, 32, 32
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 229b
	stw %r20, 0(%r14)
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	addi %r17, %r11, 0
230:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	stw %r3, 0(%r16)
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 230b
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 228b
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 227b
	addi %r31, %r23, 0
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
231:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 231b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
232:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 232b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r3, %r3, %r0
	li %r4, 1
	and %r3, %r3, %r4
	xor %r0, %r3, %r4
	cmpldi %cr0, %r0, 0
	beq %cr0, 233f
	li %r3, 0
	b 234f
233:
	mflr %r25
	bl {vg_dsa_setup_p}
	mtlr %r25
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	addi %r3, %r12, 0
	mflr %r25
	bl {vg_dsa_check_elem}
	mtlr %r25
	cmpldi %cr0, %r0, 0
	beq %cr0, 235f
	li %r3, 0
	b 236f
235:
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	add %r12, %r12, %r6
	addi %r3, %r12, 0
	mflr %r25
	bl {vg_dsa_check_elem}
	mtlr %r25
	cmpldi %cr0, %r0, 0
	beq %cr0, 237f
	li %r3, 0
	b 238f
237:
	li %r3, 1
238:
236:
234:
225:
223:
221:
29:
24:
	ld %r14, 104(%r21)
	ld %r15, 112(%r21)
	ld %r16, 120(%r21)
	ld %r17, 128(%r21)
	ld %r18, 136(%r21)
	ld %r19, 144(%r21)
	ld %r20, 152(%r21)
	ld %r22, 160(%r21)
	ld %r23, 168(%r21)
	ld %r24, 176(%r21)
	ld %r25, 184(%r21)
	ld %r26, 192(%r21)
	ld %r27, 200(%r21)
	ld %r28, 208(%r21)
	ld %r29, 216(%r21)
	ld %r30, 224(%r21)
	ld %r31, 232(%r21)
	ld %r2, 240(%r21)
	ld %r21, 248(%r21)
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
	addi %r1, %r1, 32
	blr

vg_dsa_validate_private_key:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	addi %r11, %r7, 0
	std %r14, 104(%r11)
	std %r15, 112(%r11)
	std %r16, 120(%r11)
	std %r17, 128(%r11)
	std %r18, 136(%r11)
	std %r19, 144(%r11)
	std %r20, 152(%r11)
	std %r22, 160(%r11)
	std %r23, 168(%r11)
	std %r24, 176(%r11)
	std %r25, 184(%r11)
	std %r26, 192(%r11)
	std %r27, 200(%r11)
	std %r28, 208(%r11)
	std %r29, 216(%r11)
	std %r30, 224(%r11)
	std %r31, 232(%r11)
	std %r2, 240(%r11)
	std %r21, 248(%r11)
	addi %r21, %r11, 0
	addi %r27, %r3, 0
	li %r28, 0
	li %r26, 0
	rldicr %r0, %r6, 16, 47
	add %r2, %r5, %r0
	addi %r12, %r27, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
20:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	cmpldi %cr0, %r16, 0
	beq %cr0, 21f
	add %r14, %r12, %r6
	subf %r14, %r16, %r14
	lbz %r0, 0(%r14)
	rldicl %r0, %r0, 57, 7
	li %r3, 1
	xor %r0, %r0, %r3
	b 22f
21:
	li %r0, 1
22:
	cmpldi %cr0, %r0, 0
	beq %cr0, 23f
	li %r3, 0
	b 24f
23:
	addi %r24, %r16, 0
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
25:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 25b
	cmpldi %cr0, %r16, 0
	beq %cr0, 26f
	add %r14, %r12, %r6
	subf %r14, %r16, %r14
	lbz %r0, 0(%r14)
	rldicl %r0, %r0, 57, 7
	li %r3, 1
	xor %r0, %r0, %r3
	b 27f
26:
	li %r0, 1
27:
	cmpldi %cr0, %r0, 0
	beq %cr0, 28f
	li %r3, 0
	b 29f
28:
	addi %r25, %r16, 0
	rldicr %r0, %r16, 32, 31
	add %r2, %r2, %r0
	li %r0, 1
	addi %r3, %r24, -128
	addi %r4, %r25, -20
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 210f
	b 211f
210:
	li %r0, 0
211:
	addi %r3, %r24, -256
	addi %r4, %r25, -20
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 212f
	b 213f
212:
	li %r0, 0
213:
	addi %r3, %r24, -256
	addi %r4, %r25, -28
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 214f
	b 215f
214:
	li %r0, 0
215:
	addi %r3, %r24, -256
	addi %r4, %r25, -32
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 216f
	b 217f
216:
	li %r0, 0
217:
	addi %r3, %r24, -384
	addi %r4, %r25, -32
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 218f
	b 219f
218:
	li %r0, 0
219:
	cmpldi %cr0, %r0, 0
	beq %cr0, 220f
	li %r3, 0
	b 221f
220:
	addi %r12, %r27, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	add %r14, %r12, %r6
	addi %r14, %r14, -1
	lbz %r0, 0(%r14)
	li %r3, 1
	and %r0, %r0, %r3
	xor %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 222f
	li %r3, 0
	b 223f
222:
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	add %r14, %r12, %r6
	addi %r14, %r14, -1
	lbz %r0, 0(%r14)
	li %r3, 1
	and %r0, %r0, %r3
	xor %r0, %r0, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 224f
	li %r3, 0
	b 225f
224:
	rldicr %r23, %r2, 48, 15
	rldicl %r23, %r23, 16, 48
	li %r11, 28
	mulld %r23, %r23, %r11
	addi %r23, %r23, 704
	add %r23, %r23, %r21
	addi %r31, %r23, 0
	addi %r10, %r23, 256
	li %r11, 8
	li %r29, 48
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	addi %r30, %r27, 0
	rldicr %r31, %r2, 48, 15
	rldicl %r31, %r31, 16, 48
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	rldicl %r17, %r11, 63, 1
	li %r0, 0
226:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 226b
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
227:
	lbz %r24, 0(%r30)
	rldicr %r24, %r24, 56, 7
	addi %r30, %r30, 1
	li %r25, 8
228:
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	addi %r17, %r11, 0
	rldicl %r20, %r24, 1, 63
	rldicr %r24, %r24, 1, 62
229:
	lwz %r0, 0(%r15)
	add %r0, %r0, %r0
	add %r0, %r0, %r20
	stw %r0, 0(%r14)
	rldicl %r20, %r0, 32, 32
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 229b
	stw %r20, 0(%r14)
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	addi %r17, %r11, 0
230:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	stw %r3, 0(%r16)
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 230b
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 228b
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 227b
	addi %r31, %r23, 0
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
231:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 231b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	addi %r14, %r10, 0
	add %r14, %r14, %r29
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
232:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 232b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r3, %r3, %r0
	li %r4, 1
	and %r3, %r3, %r4
	xor %r0, %r3, %r4
	cmpldi %cr0, %r0, 0
	beq %cr0, 233f
	li %r3, 0
	b 234f
233:
	mflr %r25
	bl {vg_dsa_setup_p}
	mtlr %r25
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	addi %r3, %r12, 0
	mflr %r25
	bl {vg_dsa_check_elem}
	mtlr %r25
	cmpldi %cr0, %r0, 0
	beq %cr0, 235f
	li %r3, 0
	b 236f
235:
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	add %r12, %r12, %r6
	addi %r3, %r12, 0
	mflr %r25
	bl {vg_dsa_check_elem}
	mtlr %r25
	cmpldi %cr0, %r0, 0
	beq %cr0, 237f
	li %r3, 0
	b 238f
237:
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	add %r12, %r12, %r6
	add %r12, %r12, %r6
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r24, %r12, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r20, 0
	addi %r20, %r20, -1
	li %r8, 24
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 24
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
239:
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
	bne %cr0, 239b
	addi %r30, %r24, 0
	rldicr %r31, %r2, 32, 31
	rldicl %r31, %r31, 16, 48
	mflr %r25
	bl {vg_bignum_pow_win}
	mtlr %r25
	addi %r31, %r23, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	add %r12, %r12, %r6
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 5
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
240:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 240b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r3, %r3, %r0
	std %r3, 0(%r21)
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	add %r12, %r12, %r6
	add %r12, %r12, %r6
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	ld %r22, 0(%r21)
	addi %r28, %r12, 0
	rldicr %r23, %r2, 48, 15
	rldicl %r23, %r23, 16, 48
	li %r11, 28
	mulld %r23, %r23, %r11
	addi %r23, %r23, 704
	add %r23, %r23, %r21
	addi %r31, %r23, 0
	addi %r10, %r23, 256
	li %r11, 8
	li %r29, 48
	addi %r12, %r28, 0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 7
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
	li %r8, 5
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	li %r14, 5
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
242:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 242b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	and %r22, %r22, %r20
	addi %r20, %r22, 0
	li %r0, 1
	and %r3, %r20, %r0
238:
236:
234:
225:
223:
221:
29:
24:
	ld %r14, 104(%r21)
	ld %r15, 112(%r21)
	ld %r16, 120(%r21)
	ld %r17, 128(%r21)
	ld %r18, 136(%r21)
	ld %r19, 144(%r21)
	ld %r20, 152(%r21)
	ld %r22, 160(%r21)
	ld %r23, 168(%r21)
	ld %r24, 176(%r21)
	ld %r25, 184(%r21)
	ld %r26, 192(%r21)
	ld %r27, 200(%r21)
	ld %r28, 208(%r21)
	ld %r29, 216(%r21)
	ld %r30, 224(%r21)
	ld %r31, 232(%r21)
	ld %r2, 240(%r21)
	ld %r21, 248(%r21)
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
	addi %r1, %r1, 32
	blr

vg_dsa_verify_prevalidated:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -112(%r1)
	addi %r12, %r1, 0
	ld %r11, 240(%r12)
	std %r11, 96(%r12)
	ld %r11, 248(%r12)
	std %r11, 104(%r12)
	addi %r11, %r1, 96
	ld %r11, 0(%r11)
	std %r14, 104(%r11)
	std %r15, 112(%r11)
	std %r16, 120(%r11)
	std %r17, 128(%r11)
	std %r18, 136(%r11)
	std %r19, 144(%r11)
	std %r20, 152(%r11)
	std %r22, 160(%r11)
	std %r23, 168(%r11)
	std %r24, 176(%r11)
	std %r25, 184(%r11)
	std %r26, 192(%r11)
	std %r27, 200(%r11)
	std %r28, 208(%r11)
	std %r29, 216(%r11)
	std %r30, 224(%r11)
	std %r31, 232(%r11)
	std %r2, 240(%r11)
	std %r21, 248(%r11)
	addi %r21, %r11, 0
	addi %r27, %r3, 0
	addi %r28, %r7, 0
	addi %r26, %r9, 0
	rldicl %r4, %r10, 58, 6
	li %r0, 0
	subf %r4, %r4, %r0
	rldicl %r4, %r4, 1, 63
	subf %r4, %r4, %r0
	li %r0, 64
	xor %r0, %r10, %r0
	and %r0, %r0, %r4
	xor %r4, %r10, %r0
	rldicr %r4, %r4, 48, 15
	rldicr %r0, %r6, 16, 47
	add %r2, %r5, %r0
	add %r2, %r2, %r4
	addi %r12, %r27, 0
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
20:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 20b
	cmpldi %cr0, %r16, 0
	beq %cr0, 21f
	add %r14, %r12, %r6
	subf %r14, %r16, %r14
	lbz %r0, 0(%r14)
	rldicl %r0, %r0, 57, 7
	li %r3, 1
	xor %r0, %r0, %r3
	b 22f
21:
	li %r0, 1
22:
	cmpldi %cr0, %r0, 0
	beq %cr0, 23f
	li %r3, 0
	b 24f
23:
	addi %r24, %r16, 0
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r14, %r12, 0
	addi %r17, %r6, 0
	li %r15, 0
	li %r16, 0
25:
	lbz %r0, 0(%r14)
	or %r15, %r15, %r0
	li %r3, 0
	subf %r3, %r15, %r3
	rldicl %r3, %r3, 1, 63
	add %r16, %r16, %r3
	addi %r14, %r14, 1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 25b
	cmpldi %cr0, %r16, 0
	beq %cr0, 26f
	add %r14, %r12, %r6
	subf %r14, %r16, %r14
	lbz %r0, 0(%r14)
	rldicl %r0, %r0, 57, 7
	li %r3, 1
	xor %r0, %r0, %r3
	b 27f
26:
	li %r0, 1
27:
	cmpldi %cr0, %r0, 0
	beq %cr0, 28f
	li %r3, 0
	b 29f
28:
	addi %r25, %r16, 0
	rldicr %r0, %r16, 32, 31
	add %r2, %r2, %r0
	li %r0, 1
	addi %r3, %r24, -128
	addi %r4, %r25, -20
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 210f
	b 211f
210:
	li %r0, 0
211:
	addi %r3, %r24, -256
	addi %r4, %r25, -20
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 212f
	b 213f
212:
	li %r0, 0
213:
	addi %r3, %r24, -256
	addi %r4, %r25, -28
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 214f
	b 215f
214:
	li %r0, 0
215:
	addi %r3, %r24, -256
	addi %r4, %r25, -32
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 216f
	b 217f
216:
	li %r0, 0
217:
	addi %r3, %r24, -384
	addi %r4, %r25, -32
	or %r3, %r3, %r4
	cmpldi %cr0, %r3, 0
	beq %cr0, 218f
	b 219f
218:
	li %r0, 0
219:
	cmpldi %cr0, %r0, 0
	beq %cr0, 220f
	li %r3, 0
	b 221f
220:
	rldicr %r23, %r2, 48, 15
	rldicl %r23, %r23, 16, 48
	li %r11, 28
	mulld %r23, %r23, %r11
	addi %r23, %r23, 704
	add %r23, %r23, %r21
	addi %r31, %r23, 0
	addi %r10, %r23, 256
	li %r11, 8
	li %r29, 48
	rldicr %r0, %r2, 48, 15
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	mflr %r25
	bl {vg_dsa_setup_p}
	mtlr %r25
	rldicr %r23, %r2, 48, 15
	rldicl %r23, %r23, 16, 48
	li %r11, 28
	mulld %r23, %r23, %r11
	addi %r23, %r23, 704
	add %r23, %r23, %r21
	addi %r31, %r23, 0
	addi %r10, %r23, 256
	li %r11, 8
	li %r29, 48
	addi %r12, %r28, 0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	addi %r12, %r28, 0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	add %r12, %r12, %r6
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
222:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 222b
	li %r22, 0
	addi %r22, %r22, -1
	li %r8, 5
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	li %r14, 5
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
223:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 223b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	and %r22, %r22, %r20
	li %r8, 6
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	li %r14, 6
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
224:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 224b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	and %r22, %r22, %r20
	std %r22, 0(%r21)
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
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r14, %r5, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
225:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 225b
	li %r0, 1
	stw %r0, 0(%r5)
	rldicr %r4, %r11, 5, 58
	rldicl %r3, %r11, 63, 1
	add %r4, %r4, %r3
226:
	li %r20, 0
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	rldicl %r17, %r11, 63, 1
227:
	ld %r0, 0(%r15)
	rldicr %r3, %r0, 1, 62
	add %r3, %r3, %r20
	rldicl %r20, %r0, 1, 63
	std %r3, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 227b
	std %r20, 0(%r14)
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r10, 0
	rldicl %r17, %r11, 63, 1
	subfc %r0, %r0, %r0
228:
	ld %r0, 0(%r14)
	ld %r3, 0(%r16)
	subfe %r0, %r3, %r0
	std %r0, 0(%r15)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r16, %r16, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 228b
	ld %r0, 0(%r14)
	li %r3, 0
	subfe %r0, %r3, %r0
	subfe %r20, %r20, %r20
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
229:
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
	bne %cr0, 229b
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 226b
	li %r24, 6
230:
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 1
	li %r6, 1
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r24, %r24, -1
	cmpldi %cr0, %r24, 0
	bne %cr0, 230b
	li %r20, 0
	addi %r20, %r20, -1
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	addi %r9, %r10, 0
	add %r9, %r9, %r29
	li %r5, 8
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
231:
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
	bne %cr0, 231b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
232:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 232b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	addi %r8, %r10, 0
	li %r9, 4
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
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	addi %r10, %r31, 256
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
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
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	addi %r10, %r31, 256
	rldicr %r12, %r2, 48, 15
	rldicl %r12, %r12, 16, 48
	li %r0, 28
	mulld %r12, %r12, %r0
	addi %r12, %r12, 704
	add %r12, %r12, %r21
	addi %r12, %r12, 1600
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	li %r15, 6
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
233:
	lbz %r0, 0(%r15)
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 233b
	addi %r12, %r28, 0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	add %r12, %r12, %r6
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r20, 0
	addi %r20, %r20, -1
	li %r8, 8
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 8
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
234:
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
	bne %cr0, 234b
	rldicr %r12, %r2, 48, 15
	rldicl %r12, %r12, 16, 48
	li %r0, 28
	mulld %r12, %r12, %r0
	addi %r12, %r12, 704
	add %r12, %r12, %r21
	addi %r12, %r12, 1600
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r30, %r12, 0
	addi %r31, %r6, 0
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
235:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 235b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 1
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 4
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
236:
	lbz %r24, 0(%r30)
	rldicr %r24, %r24, 56, 7
	addi %r30, %r30, 1
	li %r25, 8
237:
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 5
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 1
	li %r6, 4
	li %r7, 6
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicl %r0, %r24, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	rldicr %r24, %r24, 1, 62
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	li %r9, 4
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	li %r5, 5
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	addi %r17, %r11, 0
238:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	stw %r3, 0(%r16)
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 238b
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 237b
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 236b
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 5
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r31, %r23, 0
	rldicr %r6, %r2, 16, 47
	rldicl %r6, %r6, 16, 48
	rldicl %r0, %r2, 16, 48
	subf %r3, %r0, %r6
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	beq %cr0, 239f
	b 240f
239:
	or %r6, %r0, %r0
240:
	addi %r12, %r26, 0
	cmpldi %cr0, %r6, 0
	beq %cr0, 241f
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	b 242f
241:
	li %r14, 6
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
243:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 243b
242:
	addi %r12, %r28, 0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r20, 0
	addi %r20, %r20, -1
	li %r8, 8
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 8
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r5, %r10, 0
	add %r5, %r5, %r29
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
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 6
	li %r7, 4
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 6
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 5
	li %r7, 4
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 5
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicr %r12, %r2, 48, 15
	rldicl %r12, %r12, 16, 48
	li %r0, 28
	mulld %r12, %r12, %r0
	addi %r12, %r12, 704
	add %r12, %r12, %r21
	addi %r12, %r12, 1600
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	li %r15, 6
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
245:
	lbz %r0, 0(%r15)
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 245b
	rldicr %r12, %r2, 48, 15
	rldicl %r12, %r12, 16, 48
	li %r0, 28
	mulld %r12, %r12, %r0
	addi %r12, %r12, 704
	add %r12, %r12, %r21
	addi %r12, %r12, 1600
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	add %r12, %r12, %r6
	li %r15, 5
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
246:
	lbz %r0, 0(%r15)
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 246b
	addi %r23, %r21, 0
	addi %r31, %r21, 0
	addi %r10, %r21, 256
	rldicr %r11, %r2, 48, 15
	rldicl %r11, %r11, 16, 48
	rldicl %r11, %r11, 61, 3
	rldicr %r29, %r11, 3, 60
	addi %r29, %r29, 16
	rldicr %r11, %r11, 1, 62
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	rldicr %r0, %r2, 32, 31
	rldicl %r0, %r0, 16, 48
	add %r12, %r27, %r6
	add %r12, %r12, %r0
	add %r12, %r12, %r6
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r20, 0
	addi %r20, %r20, -1
	li %r8, 24
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 24
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
247:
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
	bne %cr0, 247b
	rldicr %r12, %r2, 48, 15
	rldicl %r12, %r12, 16, 48
	li %r0, 28
	mulld %r12, %r12, %r0
	addi %r12, %r12, 704
	add %r12, %r12, %r21
	addi %r12, %r12, 1600
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r30, %r12, 0
	add %r25, %r12, %r6
	addi %r31, %r6, 0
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
248:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 248b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 8
	li %r6, 1
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 9
	li %r6, 4
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 12
	li %r6, 5
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 10
	li %r6, 9
	li %r7, 9
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 11
	li %r6, 10
	li %r7, 9
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 13
	li %r6, 12
	li %r7, 9
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 14
	li %r6, 12
	li %r7, 10
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 15
	li %r6, 12
	li %r7, 11
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 16
	li %r6, 12
	li %r7, 12
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 17
	li %r6, 16
	li %r7, 9
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 18
	li %r6, 16
	li %r7, 10
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 19
	li %r6, 16
	li %r7, 11
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 20
	li %r6, 16
	li %r7, 12
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 21
	li %r6, 20
	li %r7, 9
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 22
	li %r6, 20
	li %r7, 10
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 23
	li %r6, 20
	li %r7, 11
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r20, 0
	addi %r20, %r20, -1
	li %r8, 8
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 8
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	li %r5, 6
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
249:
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
	bne %cr0, 249b
250:
	lbz %r24, 0(%r30)
	rldicr %r24, %r24, 56, 7
	lbz %r0, 0(%r25)
	rldicr %r0, %r0, 48, 15
	add %r24, %r24, %r0
	addi %r30, %r30, 1
	addi %r25, %r25, 1
	li %r23, 4
251:
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 6
	li %r7, 6
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 6
	li %r7, 6
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicl %r18, %r24, 2, 62
	rldicr %r3, %r24, 8, 55
	rldicl %r3, %r3, 2, 62
	rldicr %r3, %r3, 2, 61
	add %r18, %r18, %r3
	rldicl %r4, %r11, 61, 3
	rldicl %r0, %r11, 63, 1
	li %r9, 3
	and %r9, %r0, %r9
	li %r5, 5
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	cmpldi %cr0, %r4, 0
	beq %cr0, 252f
253:
	li %r14, 0
	addi %r14, %r14, -1
	li %r15, 0
	addi %r15, %r15, -1
	li %r16, 0
	addi %r16, %r16, -1
	li %r17, 0
	addi %r17, %r17, -1
	li %r19, 0
	add %r8, %r5, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	ld %r0, 8(%r8)
	or %r0, %r0, %r20
	and %r15, %r15, %r0
	ld %r0, 16(%r8)
	or %r0, %r0, %r20
	and %r16, %r16, %r0
	ld %r0, 24(%r8)
	or %r0, %r0, %r20
	and %r17, %r17, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	std %r14, 0(%r5)
	std %r15, 8(%r5)
	std %r16, 16(%r5)
	std %r17, 24(%r5)
	addi %r5, %r5, 32
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 253b
252:
	cmpldi %cr0, %r9, 0
	beq %cr0, 254f
255:
	li %r14, 0
	addi %r14, %r14, -1
	li %r19, 0
	add %r8, %r5, %r29
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	xor %r3, %r19, %r18
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	addi %r20, %r3, -1
	ld %r0, 0(%r8)
	or %r0, %r0, %r20
	and %r14, %r14, %r0
	add %r8, %r8, %r29
	addi %r19, %r19, 1
	std %r14, 0(%r5)
	addi %r5, %r5, 8
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 255b
254:
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 6
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicr %r24, %r24, 2, 61
	addi %r23, %r23, -1
	cmpldi %cr0, %r23, 0
	bne %cr0, 251b
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 250b
	addi %r23, %r21, 0
	addi %r31, %r23, 0
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 6
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicr %r12, %r2, 48, 15
	rldicl %r12, %r12, 16, 48
	li %r0, 28
	mulld %r12, %r12, %r0
	addi %r12, %r12, 704
	add %r12, %r12, %r21
	addi %r12, %r12, 1600
	rldicr %r6, %r2, 48, 15
	rldicl %r6, %r6, 16, 48
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
256:
	lbz %r0, 0(%r15)
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 256b
	li %r20, 0
	addi %r20, %r20, -1
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 4
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	li %r5, 6
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	rldicl %r17, %r11, 63, 1
257:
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
	bne %cr0, 257b
	rldicr %r23, %r2, 48, 15
	rldicl %r23, %r23, 16, 48
	li %r11, 28
	mulld %r23, %r23, %r11
	addi %r23, %r23, 704
	add %r23, %r23, %r21
	addi %r31, %r23, 0
	addi %r10, %r23, 256
	li %r11, 8
	li %r29, 48
	rldicr %r30, %r2, 48, 15
	rldicl %r30, %r30, 16, 48
	addi %r30, %r30, 16
	li %r0, 6
	mulld %r30, %r30, %r0
	add %r30, %r30, %r21
	addi %r30, %r30, 256
	rldicr %r31, %r2, 48, 15
	rldicl %r31, %r31, 16, 48
	rldicl %r31, %r31, 61, 3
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
	li %r14, 8
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r10, 0
	rldicl %r17, %r11, 63, 1
258:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 258b
	li %r14, 8
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	ld %r3, 0(%r14)
	addi %r3, %r3, -1
	std %r3, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 1
	li %r7, 8
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
259:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 259b
260:
	li %r14, 6
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	addi %r15, %r30, 0
	rldicl %r17, %r11, 63, 1
261:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 261b
	addi %r30, %r15, 0
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 7
	li %r6, 6
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 5
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	add %r14, %r14, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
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
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	addi %r10, %r23, 256
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	addi %r16, %r10, 0
	addi %r17, %r11, 0
	li %r24, 0
262:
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
	bne %cr0, 262b
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 3
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
263:
	ld %r0, 0(%r15)
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 263b
	rldicl %r3, %r11, 63, 1
	subf %r31, %r3, %r31
	addi %r3, %r31, -1
	rldicl %r3, %r3, 1, 63
	li %r0, 1
	xor %r3, %r3, %r0
	cmpldi %cr0, %r3, 0
	bne %cr0, 260b
	addi %r31, %r23, 0
	addi %r12, %r28, 0
	rldicr %r6, %r2, 32, 31
	rldicl %r6, %r6, 16, 48
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 5
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
264:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 264b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r3, %r3, %r0
	ld %r4, 0(%r21)
	and %r3, %r3, %r4
	li %r0, 1
	and %r3, %r3, %r0
221:
29:
24:
	ld %r14, 104(%r21)
	ld %r15, 112(%r21)
	ld %r16, 120(%r21)
	ld %r17, 128(%r21)
	ld %r18, 136(%r21)
	ld %r19, 144(%r21)
	ld %r20, 152(%r21)
	ld %r22, 160(%r21)
	ld %r23, 168(%r21)
	ld %r24, 176(%r21)
	ld %r25, 184(%r21)
	ld %r26, 192(%r21)
	ld %r27, 200(%r21)
	ld %r28, 208(%r21)
	ld %r29, 216(%r21)
	ld %r30, 224(%r21)
	ld %r31, 232(%r21)
	ld %r2, 240(%r21)
	ld %r21, 248(%r21)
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
	addi %r1, %r1, 112
	addi %r1, %r1, 32
	blr

vg_dsa_parameter_search_init:
	addi %r0, %r4, -128
	cmpldi %cr0, %r0, 0
	beq %cr0, 20f
	addi %r0, %r4, -256
	cmpldi %cr0, %r0, 0
	beq %cr0, 22f
	addi %r0, %r4, -384
	cmpldi %cr0, %r0, 0
	beq %cr0, 24f
	li %r5, 0
	std %r5, 0(%r3)
	std %r5, 8(%r3)
	std %r5, 16(%r3)
	std %r5, 24(%r3)
	li %r3, 0
	b 25f
24:
	li %r5, 4096
	std %r5, 0(%r3)
	std %r4, 8(%r3)
	rldicr %r5, %r4, 15, 48
	add %r5, %r5, %r4
	std %r5, 16(%r3)
	rldicr %r5, %r4, 9, 54
	std %r5, 24(%r3)
	li %r3, 1
25:
	b 23f
22:
	li %r5, 4096
	std %r5, 0(%r3)
	std %r4, 8(%r3)
	rldicr %r5, %r4, 15, 48
	add %r5, %r5, %r4
	std %r5, 16(%r3)
	rldicr %r5, %r4, 9, 54
	std %r5, 24(%r3)
	li %r3, 1
23:
	b 21f
20:
	li %r5, 4096
	std %r5, 0(%r3)
	std %r4, 8(%r3)
	rldicr %r5, %r4, 15, 48
	add %r5, %r5, %r4
	std %r5, 16(%r3)
	rldicr %r5, %r4, 9, 54
	std %r5, 24(%r3)
	li %r3, 1
21:
	blr

vg_dsa_parameter_search:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	ld %r11, 0(%r10)
	ld %r12, 8(%r10)
	li %r4, 0
	std %r0, 120(%r8)
	std %r2, 200(%r8)
	std %r14, 208(%r8)
	std %r15, 216(%r8)
	std %r16, 224(%r8)
	std %r17, 232(%r8)
	std %r18, 240(%r8)
	std %r19, 248(%r8)
	std %r20, 256(%r8)
	std %r21, 264(%r8)
	std %r22, 272(%r8)
	std %r23, 280(%r8)
	std %r24, 288(%r8)
	std %r25, 296(%r8)
	std %r26, 304(%r8)
	std %r27, 312(%r8)
	std %r29, 320(%r8)
	std %r30, 328(%r8)
	std %r31, 336(%r8)
	std %r28, 344(%r8)
	std %r3, 0(%r8)
	std %r5, 144(%r8)
	std %r6, 72(%r8)
	std %r7, 80(%r8)
	std %r10, 152(%r8)
	std %r11, 16(%r8)
	std %r4, 160(%r8)
	std %r4, 64(%r8)
	rldicl %r3, %r12, 62, 2
	li %r4, 28
	mulld %r4, %r4, %r12
	add %r4, %r4, %r8
	addi %r4, %r4, 3776
	li %r5, 43
	mulld %r5, %r5, %r12
	add %r5, %r5, %r8
	addi %r5, %r5, 4096
	li %r6, 469
	mulld %r6, %r6, %r12
	rldicl %r6, %r6, 61, 3
	addi %r6, %r6, 512
	std %r12, 352(%r8)
	std %r3, 360(%r8)
	std %r4, 368(%r8)
	std %r5, 376(%r8)
	std %r6, 384(%r8)
	addi %r28, %r8, 0
	addi %r0, %r12, -128
	cmpldi %cr0, %r0, 0
	beq %cr0, 20f
	li %r0, 0
	std %r0, 512(%r28)
	std %r0, 520(%r28)
	std %r0, 528(%r28)
	std %r0, 536(%r28)
	std %r0, 544(%r28)
	std %r0, 552(%r28)
	std %r0, 560(%r28)
	std %r0, 568(%r28)
	li %r0, 128
	stb %r0, 544(%r28)
	li %r0, 1
	stb %r0, 574(%r28)
	li %r0, 0
	stb %r0, 575(%r28)
22:
	ld %r3, 16(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 23f
	ld %r3, 80(%r28)
	ld %r4, 160(%r28)
	subf %r3, %r4, %r3
	li %r4, 32
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 25f
	ld %r3, 72(%r28)
	ld %r4, 160(%r28)
	add %r3, %r3, %r4
	std %r3, 8(%r28)
	addi %r4, %r4, 32
	std %r4, 24(%r28)
	ld %r3, 8(%r28)
	addi %r4, %r28, 512
	li %r5, 32
27:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 27b
	lis %r0, 27145
	ori %r0, %r0, 58983
	stw %r0, 576(%r28)
	lis %r0, -17561
	ori %r0, %r0, 44677
	stw %r0, 580(%r28)
	lis %r0, 15470
	ori %r0, %r0, 62322
	stw %r0, 584(%r28)
	lis %r0, -23217
	ori %r0, %r0, 62778
	stw %r0, 588(%r28)
	lis %r0, 20750
	ori %r0, %r0, 21119
	stw %r0, 592(%r28)
	lis %r0, -25851
	ori %r0, %r0, 26764
	stw %r0, 596(%r28)
	lis %r0, 8067
	ori %r0, %r0, 55723
	stw %r0, 600(%r28)
	lis %r0, 23520
	ori %r0, %r0, 52505
	stw %r0, 604(%r28)
	addi %r26, %r28, 576
	ld %r27, 376(%r28)
	addi %r4, %r28, 512
	addi %r3, %r26, 0
	li %r5, 1
	addi %r6, %r27, 0
	bl {vg_sha256_compress}
	addi %r28, %r28, 608
	lwz %r8, 0(%r26)
	li %r11, 0
	stwbrx %r8, %r28, %r11
	lwz %r8, 4(%r26)
	li %r11, 4
	stwbrx %r8, %r28, %r11
	lwz %r8, 8(%r26)
	li %r11, 8
	stwbrx %r8, %r28, %r11
	lwz %r8, 12(%r26)
	li %r11, 12
	stwbrx %r8, %r28, %r11
	lwz %r8, 16(%r26)
	li %r11, 16
	stwbrx %r8, %r28, %r11
	lwz %r8, 20(%r26)
	li %r11, 20
	stwbrx %r8, %r28, %r11
	lwz %r8, 24(%r26)
	li %r11, 24
	stwbrx %r8, %r28, %r11
	lwz %r8, 28(%r26)
	li %r11, 28
	stwbrx %r8, %r28, %r11
	addi %r28, %r28, -608
	lbz %r0, 608(%r28)
	ori %r0, %r0, 128
	stb %r0, 608(%r28)
	lbz %r0, 639(%r28)
	ori %r0, %r0, 1
	stb %r0, 639(%r28)
	addi %r3, %r28, 608
	ld %r4, 376(%r28)
	li %r5, 32
28:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 28b
	ld %r3, 376(%r28)
	ld %r4, 384(%r28)
	ld %r9, 24(%r28)
	ld %r5, 72(%r28)
	ld %r6, 80(%r28)
	add %r5, %r5, %r9
	subf %r6, %r9, %r6
	addi %r7, %r28, 112
	cmpldi %cr0, %r6, 0
	beq %cr0, 29f
	b 210f
29:
	ld %r5, 72(%r28)
210:
	bl {vg_dsa_probable_prime_256}
	rlwinm %r3, %r3, 0, 0, 31
	std %r3, 88(%r28)
	cmpldi %cr0, %r3, 0
	beq %cr0, 211f
	ld %r4, 112(%r28)
	ld %r5, 24(%r28)
	add %r5, %r5, %r4
	std %r5, 24(%r28)
211:
	ld %r3, 88(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 212f
	ld %r3, 88(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 214f
	b 215f
214:
	li %r3, 0
	std %r3, 32(%r28)
	li %r3, 1
	std %r3, 40(%r28)
	li %r3, 4
	std %r3, 96(%r28)
216:
	ld %r25, 40(%r28)
	ld %r24, 352(%r28)
	addi %r24, %r24, 640
217:
	ld %r3, 8(%r28)
	addi %r4, %r28, 512
	li %r5, 32
218:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 218b
	addi %r3, %r28, 543
	addi %r4, %r25, 0
	li %r6, 32
219:
	lbz %r5, 0(%r3)
	add %r5, %r5, %r4
	stb %r5, 0(%r3)
	rldicl %r4, %r5, 56, 8
	addi %r3, %r3, -1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 219b
	lis %r0, 27145
	ori %r0, %r0, 58983
	stw %r0, 576(%r28)
	lis %r0, -17561
	ori %r0, %r0, 44677
	stw %r0, 580(%r28)
	lis %r0, 15470
	ori %r0, %r0, 62322
	stw %r0, 584(%r28)
	lis %r0, -23217
	ori %r0, %r0, 62778
	stw %r0, 588(%r28)
	lis %r0, 20750
	ori %r0, %r0, 21119
	stw %r0, 592(%r28)
	lis %r0, -25851
	ori %r0, %r0, 26764
	stw %r0, 596(%r28)
	lis %r0, 8067
	ori %r0, %r0, 55723
	stw %r0, 600(%r28)
	lis %r0, 23520
	ori %r0, %r0, 52505
	stw %r0, 604(%r28)
	addi %r26, %r28, 576
	ld %r27, 376(%r28)
	addi %r4, %r28, 512
	addi %r3, %r26, 0
	li %r5, 1
	addi %r6, %r27, 0
	bl {vg_sha256_compress}
	add %r28, %r28, %r24
	lwz %r8, 0(%r26)
	li %r11, 0
	stwbrx %r8, %r28, %r11
	lwz %r8, 4(%r26)
	li %r11, 4
	stwbrx %r8, %r28, %r11
	lwz %r8, 8(%r26)
	li %r11, 8
	stwbrx %r8, %r28, %r11
	lwz %r8, 12(%r26)
	li %r11, 12
	stwbrx %r8, %r28, %r11
	lwz %r8, 16(%r26)
	li %r11, 16
	stwbrx %r8, %r28, %r11
	lwz %r8, 20(%r26)
	li %r11, 20
	stwbrx %r8, %r28, %r11
	lwz %r8, 24(%r26)
	li %r11, 24
	stwbrx %r8, %r28, %r11
	lwz %r8, 28(%r26)
	li %r11, 28
	stwbrx %r8, %r28, %r11
	subf %r28, %r24, %r28
	addi %r25, %r25, 1
	addi %r24, %r24, -32
	addi %r0, %r24, -640
	cmpldi %cr0, %r0, 0
	bne %cr0, 217b
	std %r25, 40(%r28)
	lbz %r0, 672(%r28)
	ori %r0, %r0, 128
	stb %r0, 672(%r28)
	ld %r31, 368(%r28)
	ld %r29, 360(%r28)
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r8, 15
	mulld %r8, %r8, %r30
	rldicl %r8, %r8, 62, 2
	addi %r5, %r31, 160
	li %r0, 0
220:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 220b
	li %r5, 11
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	stw %r0, 0(%r5)
	addi %r6, %r28, 672
	ld %r8, 352(%r28)
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
221:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 221b
	addi %r6, %r28, 672
	ld %r8, 352(%r28)
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
222:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 222b
	addi %r6, %r28, 608
	li %r8, 32
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
223:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 223b
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
224:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 224b
	rldicr %r4, %r29, 5, 58
225:
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 226f
	addi %r8, %r29, 0
228:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 228b
	b 227f
226:
	rldicl %r8, %r29, 63, 1
229:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 229b
227:
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 230f
	addi %r8, %r29, 1
232:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 232b
	b 231f
230:
	rldicl %r8, %r29, 63, 1
233:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 233b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
231:
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 234f
	addi %r8, %r29, 1
	li %r9, 0
236:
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
	bne %cr0, 236b
	b 235f
234:
	rldicl %r8, %r29, 63, 1
	subfc %r0, %r8, %r8
237:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 237b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
235:
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 3
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 238f
	addi %r8, %r29, 1
240:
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
	bne %cr0, 240b
	b 239f
238:
	rldicl %r8, %r29, 63, 1
241:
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
	bne %cr0, 241b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
239:
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 225b
	mflr %r10
	li %r5, 5
	li %r6, 4
	li %r7, 1
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 136(%r31)
	mflr %r10
	li %r5, 6
	li %r6, 13
	li %r7, 2
	lwz %r9, 136(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 7
	li %r6, 5
	li %r7, 6
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 8
	li %r6, 7
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	mflr %r7
	li %r5, 9
	li %r6, 0
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	rldicl %r0, %r0, 63, 1
	rldicr %r0, %r0, 1, 62
	stw %r0, 0(%r5)
	addi %r5, %r28, 1056
	ld %r8, 352(%r28)
	li %r9, 0
	addi %r9, %r9, -1
	li %r6, 8
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
242:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 242b
	addi %r5, %r28, 1440
	ld %r8, 352(%r28)
	addi %r8, %r8, -31
	li %r9, 0
	addi %r9, %r9, -1
	li %r6, 9
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
243:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 243b
	lbz %r0, 1056(%r28)
	rldicl %r0, %r0, 57, 7
	cmpldi %cr0, %r0, 0
	beq %cr0, 244f
	addi %r3, %r28, 1056
	ld %r4, 376(%r28)
	ld %r5, 352(%r28)
245:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 245b
	ld %r3, 376(%r28)
	ld %r4, 384(%r28)
	ld %r9, 24(%r28)
	ld %r5, 72(%r28)
	ld %r6, 80(%r28)
	add %r5, %r5, %r9
	subf %r6, %r9, %r6
	addi %r7, %r28, 112
	cmpldi %cr0, %r6, 0
	beq %cr0, 246f
	b 247f
246:
	ld %r5, 72(%r28)
247:
	ld %r11, 352(%r28)
	addi %r0, %r11, -256
	cmpldi %cr0, %r0, 0
	beq %cr0, 248f
	bl {vg_dsa_probable_prime_3072}
	b 249f
248:
	bl {vg_dsa_probable_prime_2048}
249:
	rlwinm %r3, %r3, 0, 0, 31
	std %r3, 88(%r28)
	cmpldi %cr0, %r3, 0
	beq %cr0, 250f
	ld %r4, 112(%r28)
	ld %r5, 24(%r28)
	add %r5, %r5, %r4
	std %r5, 24(%r28)
250:
	ld %r3, 88(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 251f
	ld %r3, 88(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 253f
	b 254f
253:
	li %r3, 1
	std %r3, 96(%r28)
254:
	b 252f
251:
	li %r3, 0
	std %r3, 96(%r28)
252:
244:
	ld %r3, 96(%r28)
	addi %r0, %r3, -4
	cmpldi %cr0, %r0, 0
	beq %cr0, 255f
	b 256f
255:
	ld %r3, 32(%r28)
	addi %r3, %r3, 1
	std %r3, 32(%r28)
	ld %r4, 352(%r28)
	rldicr %r4, %r4, 5, 58
	subf %r0, %r4, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 257f
	b 258f
257:
	li %r3, 2
	std %r3, 96(%r28)
258:
256:
	ld %r3, 96(%r28)
	addi %r0, %r3, -4
	cmpldi %cr0, %r0, 0
	beq %cr0, 216b
	ld %r3, 96(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 259f
	ld %r3, 96(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 261f
	b 262f
261:
	ld %r3, 72(%r28)
	ld %r4, 24(%r28)
	add %r3, %r3, %r4
	std %r3, 128(%r28)
	ld %r3, 80(%r28)
	subf %r3, %r4, %r3
	ld %r4, 352(%r28)
	rldicr %r4, %r4, 7, 56
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 263f
	std %r4, 136(%r28)
	b 264f
263:
	std %r3, 136(%r28)
264:
	ld %r3, 128(%r28)
	std %r3, 48(%r28)
	ld %r3, 136(%r28)
	std %r3, 56(%r28)
	li %r3, 4
	std %r3, 104(%r28)
265:
	ld %r3, 56(%r28)
	ld %r4, 352(%r28)
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 266f
	ld %r31, 368(%r28)
	ld %r29, 360(%r28)
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	mflr %r7
	li %r5, 10
	li %r6, 13
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	ld %r6, 48(%r28)
	ld %r8, 352(%r28)
	li %r5, 10
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
268:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 268b
	mflr %r10
	li %r5, 14
	li %r6, 11
	li %r7, 10
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 140(%r31)
	mflr %r10
	li %r5, 14
	li %r6, 10
	li %r7, 7
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 144(%r31)
	lwz %r0, 140(%r31)
	lwz %r3, 144(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	lwz %r0, 140(%r31)
	cmpldi %cr0, %r0, 0
	beq %cr0, 269f
	addi %r21, %r28, 3072
	addi %r23, %r21, 0
	addi %r31, %r21, 0
	addi %r10, %r21, 256
	ld %r11, 360(%r28)
	ld %r29, 352(%r28)
	addi %r29, %r29, 16
	addi %r12, %r28, 1056
	ld %r6, 352(%r28)
	addi %r10, %r10, 0
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r14, %r5, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
270:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 270b
	li %r0, 1
	stw %r0, 0(%r5)
	rldicr %r4, %r11, 6, 57
271:
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	addi %r17, %r11, 0
	li %r20, 0
272:
	lwz %r0, 0(%r15)
	add %r0, %r0, %r0
	add %r0, %r0, %r20
	stw %r0, 0(%r14)
	rldicl %r20, %r0, 32, 32
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 272b
	stw %r20, 0(%r14)
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	addi %r17, %r11, 0
273:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	stw %r3, 0(%r16)
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 273b
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 271b
	ld %r12, 48(%r28)
	ld %r6, 352(%r28)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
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
	addi %r30, %r28, 1440
	addi %r31, %r29, -47
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
274:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 274b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 1
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 4
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
275:
	lbz %r24, 0(%r30)
	rldicr %r24, %r24, 56, 7
	addi %r30, %r30, 1
	li %r25, 8
276:
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 5
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 1
	li %r6, 4
	li %r7, 6
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicl %r0, %r24, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	rldicr %r24, %r24, 1, 62
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	li %r9, 4
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	li %r5, 5
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	addi %r17, %r11, 0
277:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	stw %r3, 0(%r16)
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 277b
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 276b
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 275b
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 5
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r31, %r23, 0
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
278:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 278b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 5
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
279:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 279b
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 5
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
280:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 280b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
281:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 281b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	addi %r3, %r20, 0
	li %r4, 1
	and %r3, %r3, %r4
	xor %r0, %r3, %r4
	cmpldi %cr0, %r0, 0
	beq %cr0, 282f
	b 283f
282:
	addi %r12, %r28, 1824
	addi %r6, %r29, -16
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
284:
	lbz %r0, 0(%r15)
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 284b
	li %r3, 1
	std %r3, 104(%r28)
283:
269:
	ld %r4, 352(%r28)
	ld %r3, 48(%r28)
	add %r3, %r3, %r4
	std %r3, 48(%r28)
	ld %r3, 56(%r28)
	subf %r3, %r4, %r3
	std %r3, 56(%r28)
	b 267f
266:
	li %r3, 2
	std %r3, 104(%r28)
267:
	ld %r3, 104(%r28)
	addi %r0, %r3, -4
	cmpldi %cr0, %r0, 0
	beq %cr0, 265b
	ld %r3, 48(%r28)
	ld %r4, 72(%r28)
	subf %r3, %r4, %r3
	std %r3, 24(%r28)
	ld %r3, 104(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 285f
	ld %r3, 136(%r28)
	ld %r4, 352(%r28)
	rldicr %r4, %r4, 7, 56
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 287f
	b 288f
287:
	li %r3, 2
	std %r3, 64(%r28)
288:
	b 286f
285:
	addi %r3, %r28, 1056
	addi %r4, %r28, 2208
	ld %r5, 352(%r28)
289:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 289b
	addi %r3, %r28, 608
	ld %r4, 352(%r28)
	add %r4, %r4, %r28
	addi %r4, %r4, 2208
	li %r5, 32
290:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 290b
	addi %r3, %r28, 1824
	ld %r4, 352(%r28)
	add %r4, %r4, %r28
	addi %r4, %r4, 2240
	ld %r5, 352(%r28)
291:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 291b
	addi %r3, %r28, 2208
	ld %r4, 352(%r28)
	add %r4, %r4, %r4
	addi %r4, %r4, 32
	ld %r5, 352(%r28)
	li %r6, 32
	ld %r7, 376(%r28)
	ld %r8, 384(%r28)
	bl {vg_dsa_check_parameters}
	rlwinm %r3, %r3, 0, 0, 31
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 292f
	b 293f
292:
	li %r3, 1
	std %r3, 64(%r28)
293:
286:
262:
	b 260f
259:
	li %r3, 2
	std %r3, 64(%r28)
260:
215:
	b 213f
212:
	li %r3, 2
	std %r3, 64(%r28)
213:
	ld %r3, 64(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 294f
	b 295f
294:
	ld %r3, 24(%r28)
	std %r3, 160(%r28)
	ld %r3, 16(%r28)
	addi %r3, %r3, -1
	std %r3, 16(%r28)
295:
	b 26f
25:
	li %r3, 2
	std %r3, 64(%r28)
26:
	b 24f
23:
	li %r3, 3
	std %r3, 64(%r28)
24:
	ld %r3, 64(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 22b
	ld %r3, 64(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 296f
	ld %r3, 64(%r28)
	addi %r0, %r3, -2
	cmpldi %cr0, %r0, 0
	beq %cr0, 298f
	li %r5, 0
	li %r6, 0
	ld %r3, 160(%r28)
	std %r3, 168(%r28)
	li %r3, 3
	std %r3, 192(%r28)
	std %r5, 176(%r28)
	std %r6, 184(%r28)
	b 299f
298:
	ld %r3, 80(%r28)
	ld %r4, 160(%r28)
	subf %r3, %r4, %r3
	ld %r4, 352(%r28)
	rldicr %r5, %r4, 15, 48
	add %r4, %r4, %r5
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2100f
	li %r5, 0
	li %r6, 0
	ld %r3, 160(%r28)
	std %r3, 168(%r28)
	li %r3, 3
	std %r3, 192(%r28)
	std %r5, 176(%r28)
	std %r6, 184(%r28)
	b 2101f
2100:
	ld %r4, 352(%r28)
	rldicr %r4, %r4, 8, 55
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2102f
	b 2103f
2102:
	addi %r3, %r4, 0
2103:
	add %r3, %r3, %r3
	ld %r4, 352(%r28)
	rldicr %r5, %r4, 15, 48
	add %r4, %r4, %r5
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2104f
	addi %r3, %r4, 0
2104:
	addi %r6, %r3, 0
	ld %r5, 16(%r28)
	ld %r3, 160(%r28)
	std %r3, 168(%r28)
	li %r3, 0
	std %r3, 192(%r28)
	std %r5, 176(%r28)
	std %r6, 184(%r28)
2101:
299:
	b 297f
296:
	li %r5, 0
	li %r6, 0
	ld %r3, 24(%r28)
	std %r3, 168(%r28)
	li %r3, 1
	std %r3, 192(%r28)
	std %r5, 176(%r28)
	std %r6, 184(%r28)
297:
	ld %r3, 64(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 2105f
	ld %r3, 0(%r28)
	ld %r5, 352(%r28)
	add %r5, %r5, %r5
	addi %r5, %r5, 32
	li %r0, 0
2107:
	stb %r0, 0(%r3)
	addi %r3, %r3, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2107b
	b 2106f
2105:
	addi %r3, %r28, 2208
	ld %r4, 0(%r28)
	ld %r5, 352(%r28)
	add %r5, %r5, %r5
	addi %r5, %r5, 32
2108:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2108b
2106:
	ld %r3, 152(%r28)
	ld %r4, 176(%r28)
	std %r4, 0(%r3)
	ld %r4, 184(%r28)
	std %r4, 24(%r3)
	ld %r3, 144(%r28)
	ld %r4, 168(%r28)
	std %r4, 0(%r3)
	ld %r3, 192(%r28)
	b 21f
20:
	li %r0, 0
	std %r0, 512(%r28)
	std %r0, 520(%r28)
	std %r0, 528(%r28)
	std %r0, 536(%r28)
	std %r0, 544(%r28)
	std %r0, 552(%r28)
	std %r0, 560(%r28)
	std %r0, 568(%r28)
	li %r0, 128
	stb %r0, 532(%r28)
	li %r0, 0
	stb %r0, 574(%r28)
	li %r0, 160
	stb %r0, 575(%r28)
2109:
	ld %r3, 16(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2110f
	ld %r3, 80(%r28)
	ld %r4, 160(%r28)
	subf %r3, %r4, %r3
	li %r4, 20
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2112f
	ld %r3, 72(%r28)
	ld %r4, 160(%r28)
	add %r3, %r3, %r4
	std %r3, 8(%r28)
	addi %r4, %r4, 20
	std %r4, 24(%r28)
	ld %r3, 8(%r28)
	addi %r4, %r28, 512
	li %r5, 20
2114:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2114b
	lis %r0, 26437
	ori %r0, %r0, 8961
	stw %r0, 576(%r28)
	lis %r0, -4147
	ori %r0, %r0, 43913
	stw %r0, 580(%r28)
	lis %r0, -26438
	ori %r0, %r0, 56574
	stw %r0, 584(%r28)
	lis %r0, 4146
	ori %r0, %r0, 21622
	stw %r0, 588(%r28)
	lis %r0, -15406
	ori %r0, %r0, 57840
	stw %r0, 592(%r28)
	addi %r26, %r28, 576
	ld %r27, 376(%r28)
	addi %r4, %r28, 512
	addi %r3, %r26, 0
	li %r5, 1
	addi %r6, %r27, 0
	bl {vg_sha1_compress}
	addi %r28, %r28, 608
	lwz %r8, 0(%r26)
	li %r11, 0
	stwbrx %r8, %r28, %r11
	lwz %r8, 4(%r26)
	li %r11, 4
	stwbrx %r8, %r28, %r11
	lwz %r8, 8(%r26)
	li %r11, 8
	stwbrx %r8, %r28, %r11
	lwz %r8, 12(%r26)
	li %r11, 12
	stwbrx %r8, %r28, %r11
	lwz %r8, 16(%r26)
	li %r11, 16
	stwbrx %r8, %r28, %r11
	addi %r28, %r28, -608
	lbz %r0, 608(%r28)
	ori %r0, %r0, 128
	stb %r0, 608(%r28)
	lbz %r0, 627(%r28)
	ori %r0, %r0, 1
	stb %r0, 627(%r28)
	addi %r3, %r28, 608
	ld %r4, 376(%r28)
	li %r5, 20
2115:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2115b
	ld %r3, 376(%r28)
	ld %r4, 384(%r28)
	ld %r9, 24(%r28)
	ld %r5, 72(%r28)
	ld %r6, 80(%r28)
	add %r5, %r5, %r9
	subf %r6, %r9, %r6
	addi %r7, %r28, 112
	cmpldi %cr0, %r6, 0
	beq %cr0, 2116f
	b 2117f
2116:
	ld %r5, 72(%r28)
2117:
	bl {vg_dsa_probable_prime_160}
	rlwinm %r3, %r3, 0, 0, 31
	std %r3, 88(%r28)
	cmpldi %cr0, %r3, 0
	beq %cr0, 2118f
	ld %r4, 112(%r28)
	ld %r5, 24(%r28)
	add %r5, %r5, %r4
	std %r5, 24(%r28)
2118:
	ld %r3, 88(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2119f
	ld %r3, 88(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 2121f
	b 2122f
2121:
	li %r3, 0
	std %r3, 32(%r28)
	li %r3, 1
	std %r3, 40(%r28)
	li %r3, 4
	std %r3, 96(%r28)
2123:
	ld %r25, 40(%r28)
	ld %r24, 352(%r28)
	addi %r24, %r24, 652
2124:
	ld %r3, 8(%r28)
	addi %r4, %r28, 512
	li %r5, 20
2125:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2125b
	addi %r3, %r28, 531
	addi %r4, %r25, 0
	li %r6, 20
2126:
	lbz %r5, 0(%r3)
	add %r5, %r5, %r4
	stb %r5, 0(%r3)
	rldicl %r4, %r5, 56, 8
	addi %r3, %r3, -1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2126b
	lis %r0, 26437
	ori %r0, %r0, 8961
	stw %r0, 576(%r28)
	lis %r0, -4147
	ori %r0, %r0, 43913
	stw %r0, 580(%r28)
	lis %r0, -26438
	ori %r0, %r0, 56574
	stw %r0, 584(%r28)
	lis %r0, 4146
	ori %r0, %r0, 21622
	stw %r0, 588(%r28)
	lis %r0, -15406
	ori %r0, %r0, 57840
	stw %r0, 592(%r28)
	addi %r26, %r28, 576
	ld %r27, 376(%r28)
	addi %r4, %r28, 512
	addi %r3, %r26, 0
	li %r5, 1
	addi %r6, %r27, 0
	bl {vg_sha1_compress}
	add %r28, %r28, %r24
	lwz %r8, 0(%r26)
	li %r11, 0
	stwbrx %r8, %r28, %r11
	lwz %r8, 4(%r26)
	li %r11, 4
	stwbrx %r8, %r28, %r11
	lwz %r8, 8(%r26)
	li %r11, 8
	stwbrx %r8, %r28, %r11
	lwz %r8, 12(%r26)
	li %r11, 12
	stwbrx %r8, %r28, %r11
	lwz %r8, 16(%r26)
	li %r11, 16
	stwbrx %r8, %r28, %r11
	subf %r28, %r24, %r28
	addi %r25, %r25, 1
	addi %r24, %r24, -20
	addi %r0, %r24, -640
	cmpldi %cr0, %r0, 0
	bne %cr0, 2124b
	std %r25, 40(%r28)
	lbz %r0, 672(%r28)
	ori %r0, %r0, 128
	stb %r0, 672(%r28)
	ld %r31, 368(%r28)
	ld %r29, 360(%r28)
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r8, 15
	mulld %r8, %r8, %r30
	rldicl %r8, %r8, 62, 2
	addi %r5, %r31, 160
	li %r0, 0
2127:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2127b
	li %r5, 11
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	stw %r0, 0(%r5)
	addi %r6, %r28, 672
	ld %r8, 352(%r28)
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
2128:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2128b
	addi %r6, %r28, 672
	ld %r8, 352(%r28)
	li %r5, 4
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
2129:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2129b
	addi %r6, %r28, 608
	li %r8, 20
	li %r5, 2
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
2130:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2130b
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	addi %r8, %r29, 1
	li %r0, 0
2131:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2131b
	rldicr %r4, %r29, 5, 58
2132:
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r9, 0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2133f
	addi %r8, %r29, 0
2135:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2135b
	b 2134f
2133:
	rldicl %r8, %r29, 63, 1
2136:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2136b
2134:
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2137f
	addi %r8, %r29, 1
2139:
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2139b
	b 2138f
2137:
	rldicl %r8, %r29, 63, 1
2140:
	ld %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	std %r3, 0(%r5)
	rldicl %r9, %r0, 1, 63
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2140b
	lwz %r0, 0(%r5)
	rldicr %r3, %r0, 1, 62
	or %r3, %r3, %r9
	stw %r3, 0(%r5)
	rldicl %r9, %r0, 33, 31
	addi %r5, %r5, 4
2138:
	li %r5, 3
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 2
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2141f
	addi %r8, %r29, 1
	li %r9, 0
2143:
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
	bne %cr0, 2143b
	b 2142f
2141:
	rldicl %r8, %r29, 63, 1
	subfc %r0, %r8, %r8
2144:
	ld %r0, 0(%r6)
	ld %r3, 0(%r7)
	subfe %r0, %r3, %r0
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r6, %r6, 8
	addi %r7, %r7, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2144b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	subfe %r0, %r3, %r0
	stw %r0, 0(%r5)
	rldicl %r9, %r0, 1, 63
2142:
	li %r10, 1
	xor %r10, %r10, %r9
	li %r0, 0
	subf %r9, %r10, %r0
	li %r5, 1
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 3
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2145f
	addi %r8, %r29, 1
2147:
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
	bne %cr0, 2147b
	b 2146f
2145:
	rldicl %r8, %r29, 63, 1
2148:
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
	bne %cr0, 2148b
	lwz %r0, 0(%r6)
	lwz %r3, 0(%r7)
	xor %r3, %r3, %r0
	and %r3, %r3, %r9
	xor %r3, %r3, %r0
	stw %r3, 0(%r5)
2146:
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	or %r0, %r0, %r10
	stw %r0, 0(%r5)
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2132b
	mflr %r10
	li %r5, 5
	li %r6, 4
	li %r7, 1
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r5, 0
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 136(%r31)
	mflr %r10
	li %r5, 6
	li %r6, 13
	li %r7, 2
	lwz %r9, 136(%r31)
	addi %r3, %r11, 0
	bl {vg_rsa_key_sel}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 7
	li %r6, 5
	li %r7, 6
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 8
	li %r6, 7
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r5, 8
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	mflr %r7
	li %r5, 9
	li %r6, 0
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r5, 9
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	rldicl %r0, %r0, 63, 1
	rldicr %r0, %r0, 1, 62
	stw %r0, 0(%r5)
	addi %r5, %r28, 1056
	ld %r8, 352(%r28)
	li %r9, 0
	addi %r9, %r9, -1
	li %r6, 8
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2149:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2149b
	addi %r5, %r28, 1440
	ld %r8, 352(%r28)
	addi %r8, %r8, -19
	li %r9, 0
	addi %r9, %r9, -1
	li %r6, 9
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2150:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2150b
	lbz %r0, 1056(%r28)
	rldicl %r0, %r0, 57, 7
	cmpldi %cr0, %r0, 0
	beq %cr0, 2151f
	addi %r3, %r28, 1056
	ld %r4, 376(%r28)
	ld %r5, 352(%r28)
2152:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2152b
	ld %r3, 376(%r28)
	ld %r4, 384(%r28)
	ld %r9, 24(%r28)
	ld %r5, 72(%r28)
	ld %r6, 80(%r28)
	add %r5, %r5, %r9
	subf %r6, %r9, %r6
	addi %r7, %r28, 112
	cmpldi %cr0, %r6, 0
	beq %cr0, 2153f
	b 2154f
2153:
	ld %r5, 72(%r28)
2154:
	bl {vg_dsa_probable_prime_1024}
	rlwinm %r3, %r3, 0, 0, 31
	std %r3, 88(%r28)
	cmpldi %cr0, %r3, 0
	beq %cr0, 2155f
	ld %r4, 112(%r28)
	ld %r5, 24(%r28)
	add %r5, %r5, %r4
	std %r5, 24(%r28)
2155:
	ld %r3, 88(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2156f
	ld %r3, 88(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 2158f
	b 2159f
2158:
	li %r3, 1
	std %r3, 96(%r28)
2159:
	b 2157f
2156:
	li %r3, 0
	std %r3, 96(%r28)
2157:
2151:
	ld %r3, 96(%r28)
	addi %r0, %r3, -4
	cmpldi %cr0, %r0, 0
	beq %cr0, 2160f
	b 2161f
2160:
	ld %r3, 32(%r28)
	addi %r3, %r3, 1
	std %r3, 32(%r28)
	ld %r4, 352(%r28)
	rldicr %r4, %r4, 5, 58
	subf %r0, %r4, %r3
	cmpldi %cr0, %r0, 0
	beq %cr0, 2162f
	b 2163f
2162:
	li %r3, 2
	std %r3, 96(%r28)
2163:
2161:
	ld %r3, 96(%r28)
	addi %r0, %r3, -4
	cmpldi %cr0, %r0, 0
	beq %cr0, 2123b
	ld %r3, 96(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2164f
	ld %r3, 96(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 2166f
	b 2167f
2166:
	ld %r3, 72(%r28)
	ld %r4, 24(%r28)
	add %r3, %r3, %r4
	std %r3, 128(%r28)
	ld %r3, 80(%r28)
	subf %r3, %r4, %r3
	ld %r4, 352(%r28)
	rldicr %r4, %r4, 7, 56
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2168f
	std %r4, 136(%r28)
	b 2169f
2168:
	std %r3, 136(%r28)
2169:
	ld %r3, 128(%r28)
	std %r3, 48(%r28)
	ld %r3, 136(%r28)
	std %r3, 56(%r28)
	li %r3, 4
	std %r3, 104(%r28)
2170:
	ld %r3, 56(%r28)
	ld %r4, 352(%r28)
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2171f
	ld %r31, 368(%r28)
	ld %r29, 360(%r28)
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	mflr %r7
	li %r5, 10
	li %r6, 13
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	ld %r6, 48(%r28)
	ld %r8, 352(%r28)
	li %r5, 10
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
2173:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2173b
	mflr %r10
	li %r5, 14
	li %r6, 11
	li %r7, 10
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 140(%r31)
	mflr %r10
	li %r5, 14
	li %r6, 10
	li %r7, 7
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 144(%r31)
	lwz %r0, 140(%r31)
	lwz %r3, 144(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	lwz %r0, 140(%r31)
	cmpldi %cr0, %r0, 0
	beq %cr0, 2174f
	addi %r21, %r28, 3072
	addi %r23, %r21, 0
	addi %r31, %r21, 0
	addi %r10, %r21, 256
	ld %r11, 360(%r28)
	ld %r29, 352(%r28)
	addi %r29, %r29, 16
	addi %r12, %r28, 1056
	ld %r6, 352(%r28)
	addi %r10, %r10, 0
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	addi %r5, %r10, 0
	add %r5, %r5, %r29
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	add %r8, %r8, %r29
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	addi %r14, %r5, 0
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2175:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2175b
	li %r0, 1
	stw %r0, 0(%r5)
	rldicr %r4, %r11, 6, 57
2176:
	addi %r14, %r8, 0
	addi %r15, %r5, 0
	addi %r17, %r11, 0
	li %r20, 0
2177:
	lwz %r0, 0(%r15)
	add %r0, %r0, %r0
	add %r0, %r0, %r20
	stw %r0, 0(%r14)
	rldicl %r20, %r0, 32, 32
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2177b
	stw %r20, 0(%r14)
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	addi %r17, %r11, 0
2178:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	stw %r3, 0(%r16)
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2178b
	addi %r4, %r4, -1
	cmpldi %cr0, %r4, 0
	bne %cr0, 2176b
	ld %r12, 48(%r28)
	ld %r6, 352(%r28)
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_load}
	mtlr %r14
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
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
	addi %r30, %r28, 1440
	addi %r31, %r29, -35
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2179:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2179b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 5
	li %r6, 1
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 6
	li %r6, 4
	li %r7, 1
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
2180:
	lbz %r24, 0(%r30)
	rldicr %r24, %r24, 56, 7
	addi %r30, %r30, 1
	li %r25, 8
2181:
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 5
	li %r7, 5
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 1
	li %r6, 4
	li %r7, 6
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	rldicl %r0, %r24, 1, 63
	li %r3, 0
	subf %r20, %r0, %r3
	rldicr %r24, %r24, 1, 62
	addi %r8, %r10, 0
	add %r8, %r8, %r29
	li %r9, 4
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	li %r5, 5
	mulld %r5, %r5, %r29
	add %r5, %r10, %r5
	addi %r14, %r8, 0
	addi %r15, %r9, 0
	addi %r16, %r5, 0
	addi %r17, %r11, 0
2182:
	lwz %r0, 0(%r15)
	lwz %r3, 0(%r14)
	xor %r3, %r3, %r0
	and %r3, %r3, %r20
	xor %r3, %r3, %r0
	stw %r3, 0(%r16)
	addi %r14, %r14, 4
	addi %r15, %r15, 4
	addi %r16, %r16, 4
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2182b
	addi %r25, %r25, -1
	cmpldi %cr0, %r25, 0
	bne %cr0, 2181b
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 2180b
	mflr %r14
	addi %r3, %r12, 0
	li %r5, 4
	li %r6, 5
	li %r7, 7
	addi %r4, %r11, 0
	bl {vg_rsa_mont_kernel}
	mtlr %r14
	addi %r31, %r23, 0
	addi %r10, %r10, 0
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r10, %r10, %r29
	add %r14, %r10, %r29
	addi %r14, %r14, -16
	li %r0, 0
	std %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2183:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2183b
	li %r14, 7
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r0, 1
	stw %r0, 0(%r14)
	addi %r10, %r31, 256
	li %r14, 5
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	rldicl %r17, %r11, 63, 1
	li %r0, 0
2184:
	std %r0, 0(%r14)
	addi %r14, %r14, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2184b
	li %r8, 4
	mulld %r8, %r8, %r29
	add %r8, %r10, %r8
	li %r9, 3
	mulld %r9, %r9, %r29
	add %r9, %r10, %r9
	mflr %r14
	addi %r15, %r11, 0
	addi %r16, %r12, 0
	bl {vg_bignum_sub_mod}
	mtlr %r14
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 5
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
2185:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2185b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	li %r14, 4
	mulld %r14, %r14, %r29
	add %r14, %r10, %r14
	li %r15, 7
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	rldicl %r17, %r11, 63, 1
	li %r3, 0
2186:
	ld %r0, 0(%r14)
	ld %r4, 0(%r15)
	xor %r0, %r0, %r4
	or %r3, %r3, %r0
	addi %r14, %r14, 8
	addi %r15, %r15, 8
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2186b
	li %r0, 0
	subfc %r3, %r3, %r0
	addze %r3, %r0
	subf %r19, %r3, %r0
	or %r20, %r20, %r19
	xor %r20, %r20, %r19
	addi %r3, %r20, 0
	li %r4, 1
	and %r3, %r3, %r4
	xor %r0, %r3, %r4
	cmpldi %cr0, %r0, 0
	beq %cr0, 2187f
	b 2188f
2187:
	addi %r12, %r28, 1824
	addi %r6, %r29, -16
	li %r15, 4
	mulld %r15, %r15, %r29
	add %r15, %r10, %r15
	add %r15, %r15, %r6
	addi %r15, %r15, -1
	addi %r16, %r12, 0
	addi %r17, %r6, 0
2189:
	lbz %r0, 0(%r15)
	stb %r0, 0(%r16)
	addi %r16, %r16, 1
	addi %r15, %r15, -1
	addi %r17, %r17, -1
	cmpldi %cr0, %r17, 0
	bne %cr0, 2189b
	li %r3, 1
	std %r3, 104(%r28)
2188:
2174:
	ld %r4, 352(%r28)
	ld %r3, 48(%r28)
	add %r3, %r3, %r4
	std %r3, 48(%r28)
	ld %r3, 56(%r28)
	subf %r3, %r4, %r3
	std %r3, 56(%r28)
	b 2172f
2171:
	li %r3, 2
	std %r3, 104(%r28)
2172:
	ld %r3, 104(%r28)
	addi %r0, %r3, -4
	cmpldi %cr0, %r0, 0
	beq %cr0, 2170b
	ld %r3, 48(%r28)
	ld %r4, 72(%r28)
	subf %r3, %r4, %r3
	std %r3, 24(%r28)
	ld %r3, 104(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 2190f
	ld %r3, 136(%r28)
	ld %r4, 352(%r28)
	rldicr %r4, %r4, 7, 56
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2192f
	b 2193f
2192:
	li %r3, 2
	std %r3, 64(%r28)
2193:
	b 2191f
2190:
	addi %r3, %r28, 1056
	addi %r4, %r28, 2208
	ld %r5, 352(%r28)
2194:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2194b
	addi %r3, %r28, 608
	ld %r4, 352(%r28)
	add %r4, %r4, %r28
	addi %r4, %r4, 2208
	li %r5, 20
2195:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2195b
	addi %r3, %r28, 1824
	ld %r4, 352(%r28)
	add %r4, %r4, %r28
	addi %r4, %r4, 2228
	ld %r5, 352(%r28)
2196:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2196b
	addi %r3, %r28, 2208
	ld %r4, 352(%r28)
	add %r4, %r4, %r4
	addi %r4, %r4, 20
	ld %r5, 352(%r28)
	li %r6, 20
	ld %r7, 376(%r28)
	ld %r8, 384(%r28)
	bl {vg_dsa_check_parameters}
	rlwinm %r3, %r3, 0, 0, 31
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 2197f
	b 2198f
2197:
	li %r3, 1
	std %r3, 64(%r28)
2198:
2191:
2167:
	b 2165f
2164:
	li %r3, 2
	std %r3, 64(%r28)
2165:
2122:
	b 2120f
2119:
	li %r3, 2
	std %r3, 64(%r28)
2120:
	ld %r3, 64(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2199f
	b 2200f
2199:
	ld %r3, 24(%r28)
	std %r3, 160(%r28)
	ld %r3, 16(%r28)
	addi %r3, %r3, -1
	std %r3, 16(%r28)
2200:
	b 2113f
2112:
	li %r3, 2
	std %r3, 64(%r28)
2113:
	b 2111f
2110:
	li %r3, 3
	std %r3, 64(%r28)
2111:
	ld %r3, 64(%r28)
	addi %r0, %r3, -0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2109b
	ld %r3, 64(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 2201f
	ld %r3, 64(%r28)
	addi %r0, %r3, -2
	cmpldi %cr0, %r0, 0
	beq %cr0, 2203f
	li %r5, 0
	li %r6, 0
	ld %r3, 160(%r28)
	std %r3, 168(%r28)
	li %r3, 3
	std %r3, 192(%r28)
	std %r5, 176(%r28)
	std %r6, 184(%r28)
	b 2204f
2203:
	ld %r3, 80(%r28)
	ld %r4, 160(%r28)
	subf %r3, %r4, %r3
	ld %r4, 352(%r28)
	rldicr %r5, %r4, 15, 48
	add %r4, %r4, %r5
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2205f
	li %r5, 0
	li %r6, 0
	ld %r3, 160(%r28)
	std %r3, 168(%r28)
	li %r3, 3
	std %r3, 192(%r28)
	std %r5, 176(%r28)
	std %r6, 184(%r28)
	b 2206f
2205:
	ld %r4, 352(%r28)
	rldicr %r4, %r4, 8, 55
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2207f
	b 2208f
2207:
	addi %r3, %r4, 0
2208:
	add %r3, %r3, %r3
	ld %r4, 352(%r28)
	rldicr %r5, %r4, 15, 48
	add %r4, %r4, %r5
	subfc %r0, %r4, %r3
	li %r0, 0
	addze %r0, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2209f
	addi %r3, %r4, 0
2209:
	addi %r6, %r3, 0
	ld %r5, 16(%r28)
	ld %r3, 160(%r28)
	std %r3, 168(%r28)
	li %r3, 0
	std %r3, 192(%r28)
	std %r5, 176(%r28)
	std %r6, 184(%r28)
2206:
2204:
	b 2202f
2201:
	li %r5, 0
	li %r6, 0
	ld %r3, 24(%r28)
	std %r3, 168(%r28)
	li %r3, 1
	std %r3, 192(%r28)
	std %r5, 176(%r28)
	std %r6, 184(%r28)
2202:
	ld %r3, 64(%r28)
	addi %r0, %r3, -1
	cmpldi %cr0, %r0, 0
	beq %cr0, 2210f
	ld %r3, 0(%r28)
	ld %r5, 352(%r28)
	add %r5, %r5, %r5
	addi %r5, %r5, 20
	li %r0, 0
2212:
	stb %r0, 0(%r3)
	addi %r3, %r3, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2212b
	b 2211f
2210:
	addi %r3, %r28, 2208
	ld %r4, 0(%r28)
	ld %r5, 352(%r28)
	add %r5, %r5, %r5
	addi %r5, %r5, 20
2213:
	lbz %r6, 0(%r3)
	stb %r6, 0(%r4)
	addi %r3, %r3, 1
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2213b
2211:
	ld %r3, 152(%r28)
	ld %r4, 176(%r28)
	std %r4, 0(%r3)
	ld %r4, 184(%r28)
	std %r4, 24(%r3)
	ld %r3, 144(%r28)
	ld %r4, 168(%r28)
	std %r4, 0(%r3)
	ld %r3, 192(%r28)
21:
	ld %r0, 120(%r28)
	mtlr %r0
	ld %r2, 200(%r28)
	ld %r14, 208(%r28)
	ld %r15, 216(%r28)
	ld %r16, 224(%r28)
	ld %r17, 232(%r28)
	ld %r18, 240(%r28)
	ld %r19, 248(%r28)
	ld %r20, 256(%r28)
	ld %r21, 264(%r28)
	ld %r22, 272(%r28)
	ld %r23, 280(%r28)
	ld %r24, 288(%r28)
	ld %r25, 296(%r28)
	ld %r26, 304(%r28)
	ld %r27, 312(%r28)
	ld %r29, 320(%r28)
	ld %r30, 328(%r28)
	ld %r31, 336(%r28)
	ld %r28, 344(%r28)
	li %r0, 0
	stdu %r1, -176(%r1)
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
	std %r0, 128(%r12)
	std %r0, 136(%r12)
	addi %r1, %r1, 176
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
	vxor %v11, %v11, %v11
	vxor %v12, %v12, %v12
	vxor %v13, %v13, %v13
	vxor %v14, %v14, %v14
	vxor %v15, %v15, %v15
	vxor %v16, %v16, %v16
	vxor %v17, %v17, %v17
	vxor %v18, %v18, %v18
	vxor %v19, %v19, %v19
	xxlxor 0, 0, 0
	xxlxor 1, 1, 1
	xxlxor 2, 2, 2
	xxlxor 3, 3, 3
	xxlxor 4, 4, 4
	xxlxor 5, 5, 5
	xxlxor 6, 6, 6
	xxlxor 7, 7, 7
	xxlxor 8, 8, 8
	xxlxor 9, 9, 9
	xxlxor 10, 10, 10
	xxlxor 11, 11, 11
	xxlxor 12, 12, 12
	xxlxor 13, 13, 13
	addi %r1, %r1, 32
	blr
