// The functions of `src/rsa_pss.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_verify_precomputed:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -160(%r1)
	addi %r12, %r1, 0
	ld %r11, 288(%r12)
	std %r11, 96(%r12)
	ld %r11, 296(%r12)
	std %r11, 104(%r12)
	ld %r11, 304(%r12)
	std %r11, 112(%r12)
	ld %r11, 312(%r12)
	std %r11, 120(%r12)
	ld %r11, 320(%r12)
	std %r11, 128(%r12)
	ld %r11, 328(%r12)
	std %r11, 136(%r12)
	ld %r11, 336(%r12)
	std %r11, 144(%r12)
	ld %r11, 344(%r12)
	std %r11, 152(%r12)
	li %r11, 0
	stdu %r1, -256(%r1)
	addi %r11, %r1, 0
	ld %r11, 400(%r11)
	ld %r11, 48(%r11)
	addi %r12, %r1, 0
	std %r14, 112(%r12)
	std %r15, 120(%r12)
	std %r16, 128(%r12)
	std %r17, 136(%r12)
	std %r18, 144(%r12)
	std %r19, 152(%r12)
	std %r20, 160(%r12)
	std %r21, 168(%r12)
	std %r22, 176(%r12)
	std %r23, 184(%r12)
	std %r24, 192(%r12)
	std %r25, 200(%r12)
	std %r26, 208(%r12)
	std %r27, 216(%r12)
	std %r28, 224(%r12)
	std %r29, 232(%r12)
	mflr %r0
	std %r0, 240(%r12)
	ld %r20, 360(%r12)
	rlwinm %r20, %r20, 0, 0, 31
	ld %r14, 368(%r12)
	ld %r27, 376(%r12)
	ld %r22, 384(%r12)
	ld %r23, 392(%r12)
	or %r15, %r4, %r4
	or %r16, %r7, %r7
	ld %r19, 352(%r12)
	or %r24, %r5, %r5
	or %r25, %r6, %r6
	or %r26, %r9, %r9
	lbz %r9, 0(%r3)
	subf %r21, %r11, %r4
	addi %r21, %r21, -1
	rldicl %r10, %r9, 63, 1
	rldicl %r11, %r10, 63, 1
	or %r10, %r10, %r11
	rldicl %r11, %r10, 62, 2
	or %r10, %r10, %r11
	rldicl %r11, %r10, 60, 4
	or %r10, %r10, %r11
	addi %r11, %r10, -1
	rldicl %r17, %r11, 1, 63
	li %r11, 0
	subf %r11, %r17, %r11
	li %r8, 255
	and %r11, %r11, %r8
	or %r18, %r10, %r11
	subf %r21, %r17, %r21
	cmpldi %cr0, %r9, 0
	beq %cr0, 20f
	addi %r3, %r21, -1
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 22f
	cmpldi %cr0, %r20, 0
	beq %cr0, 24f
	li %r4, 0
	b 25f
24:
	or %r4, %r19, %r19
25:
	addi %r3, %r21, -1
	subf %r3, %r4, %r3
	rldicl %r3, %r3, 1, 63
	rldicl %r5, %r4, 1, 63
	or %r3, %r3, %r5
	cmpldi %cr0, %r3, 0
	bne %cr0, 26f
	addi %r12, %r1, 0
	li %r4, 8192
	add %r4, %r14, %r4
	std %r4, 96(%r12)
	addi %r5, %r27, -1024
	std %r5, 104(%r12)
	addi %r3, %r14, 0
	or %r4, %r15, %r15
	or %r5, %r22, %r22
	or %r6, %r23, %r23
	or %r7, %r24, %r24
	or %r8, %r25, %r25
	or %r9, %r26, %r26
	or %r10, %r15, %r15
	bl {vg_rsa_public_precomputed_checked}
	add %r4, %r14, %r15
	addi %r4, %r4, -1
	lbz %r5, 0(%r4)
	li %r6, 188
	xor %r5, %r5, %r6
	add %r7, %r14, %r17
	lbz %r6, 0(%r7)
	li %r8, 255
	xor %r8, %r8, %r18
	and %r6, %r6, %r8
	or %r5, %r5, %r6
	lbz %r6, 0(%r14)
	li %r8, 0
	subf %r8, %r17, %r8
	and %r6, %r6, %r8
	or %r5, %r5, %r6
	stb %r5, 0(%r4)
	add %r26, %r14, %r17
	or %r27, %r21, %r21
	add %r24, %r26, %r21
	subf %r25, %r17, %r15
	subf %r25, %r21, %r25
	addi %r25, %r25, -1
	li %r28, 0
	li %r29, 0
28:
	addi %r3, %r14, 1024
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 0(%r12)
	mtctr %r12
	bctrl
	addi %r3, %r14, 1024
	li %r4, 0
	or %r5, %r24, %r24
	or %r6, %r25, %r25
	addi %r7, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 8(%r12)
	mtctr %r12
	bctrl
	addi %r5, %r14, 1344
	or %r8, %r28, %r28
	stb %r8, 3(%r5)
	rldicl %r8, %r8, 56, 8
	stb %r8, 2(%r5)
	rldicl %r8, %r8, 56, 8
	stb %r8, 1(%r5)
	rldicl %r8, %r8, 56, 8
	stb %r8, 0(%r5)
	addi %r3, %r14, 1024
	or %r4, %r25, %r25
	li %r6, 4
	addi %r7, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 8(%r12)
	mtctr %r12
	bctrl
	addi %r3, %r14, 1024
	addi %r4, %r25, 4
	addi %r5, %r14, 1280
	addi %r6, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 16(%r12)
	mtctr %r12
	bctrl
	addi %r9, %r1, 0
	ld %r9, 408(%r9)
	ld %r9, 48(%r9)
	addi %r11, %r14, 1280
	add %r12, %r26, %r29
	subf %r8, %r29, %r27
	subf %r10, %r9, %r8
	rldicl %r6, %r10, 1, 63
	li %r7, 0
	subf %r6, %r6, %r7
	and %r10, %r10, %r6
	add %r9, %r9, %r10
29:
	lbz %r10, 0(%r11)
	lbz %r8, 0(%r12)
	xor %r8, %r8, %r10
	stb %r8, 0(%r12)
	addi %r11, %r11, 1
	addi %r12, %r12, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 29b
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 48(%r12)
	addi %r28, %r28, 1
	add %r29, %r29, %r12
	subf %r12, %r27, %r29
	rldicl %r12, %r12, 1, 63
	cmpldi %cr0, %r12, 0
	bne %cr0, 28b
	add %r4, %r14, %r17
	lbz %r5, 0(%r4)
	and %r5, %r5, %r18
	stb %r5, 0(%r4)
	add %r4, %r14, %r17
	or %r5, %r21, %r21
	li %r6, 0
	li %r7, 0
	addi %r7, %r7, -1
	li %r8, 0
	li %r9, 0
210:
	lbz %r10, 0(%r4)
	addi %r11, %r10, -1
	rldicl %r11, %r11, 1, 63
	addi %r12, %r11, -1
	and %r12, %r12, %r7
	and %r3, %r6, %r12
	or %r8, %r8, %r3
	and %r3, %r10, %r12
	or %r9, %r9, %r3
	li %r3, 0
	subf %r3, %r11, %r3
	and %r7, %r7, %r3
	addi %r4, %r4, 1
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 210b
	add %r4, %r14, %r15
	addi %r4, %r4, -1
	lbz %r24, 0(%r4)
	li %r3, 1
	xor %r9, %r9, %r3
	or %r24, %r24, %r9
	subf %r25, %r8, %r21
	addi %r25, %r25, -1
	cmpldi %cr0, %r20, 0
	beq %cr0, 211f
	b 212f
211:
	xor %r3, %r25, %r19
	or %r24, %r24, %r3
212:
	cmpldi %cr0, %r20, 0
	beq %cr0, 213f
	addi %r4, %r14, 2560
	li %r5, 2048
	li %r6, 0
215:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 215b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
216:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 216b
	add %r4, %r14, %r17
	subf %r5, %r17, %r15
	subf %r5, %r21, %r5
	addi %r5, %r5, -1
	add %r5, %r5, %r14
	addi %r5, %r5, 2568
	or %r6, %r21, %r21
217:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 217b
	addi %r8, %r8, 1
	li %r9, 1
	li %r10, 10
	subf %r12, %r17, %r15
	subf %r12, %r21, %r12
	addi %r12, %r12, -1
	add %r12, %r12, %r14
	addi %r12, %r12, 2568
218:
	or %r4, %r12, %r12
	add %r5, %r4, %r9
	li %r6, 1
	and %r6, %r8, %r6
	li %r7, 0
	subf %r6, %r6, %r7
	or %r7, %r21, %r21
219:
	lbz %r11, 0(%r4)
	lbz %r3, 0(%r5)
	xor %r3, %r3, %r11
	and %r3, %r3, %r6
	xor %r11, %r11, %r3
	stb %r11, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r7, %r7, -1
	cmpldi %cr0, %r7, 0
	bne %cr0, 219b
	rldicl %r8, %r8, 63, 1
	add %r9, %r9, %r9
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 218b
	addi %r11, %r1, 0
	ld %r11, 400(%r11)
	ld %r11, 40(%r11)
	addi %r12, %r11, -0
	cmpldi %cr0, %r12, 0
	beq %cr0, 220f
	addi %r12, %r11, -1
	cmpldi %cr0, %r12, 0
	beq %cr0, 222f
	rldicl %r12, %r11, 62, 2
	cmpldi %cr0, %r12, 0
	beq %cr0, 224f
	subf %r29, %r17, %r15
	subf %r29, %r21, %r29
	addi %r29, %r29, -1
	add %r28, %r21, %r29
	addi %r28, %r28, 23
	rldicl %r28, %r28, 57, 7
	addi %r28, %r28, 1
	add %r29, %r29, %r25
	addi %r29, %r29, 8
	addi %r3, %r14, 1024
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 0(%r12)
	mtctr %r12
	bctrl
	addi %r4, %r14, 2560
	rldicr %r5, %r28, 7, 56
	li %r6, 0
226:
	xor %r7, %r6, %r29
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	li %r8, 128
	and %r7, %r7, %r8
	lbz %r8, 0(%r4)
	or %r8, %r8, %r7
	stb %r8, 0(%r4)
	addi %r4, %r4, 1
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 226b
	addi %r26, %r14, 4432
	rldicl %r8, %r29, 3, 61
	li %r11, 176
	stdbrx %r8, %r26, %r11
	add %r8, %r29, %r29
	add %r8, %r8, %r8
	add %r8, %r8, %r8
	li %r11, 184
	stdbrx %r8, %r26, %r11
	addi %r27, %r29, 16
	rldicl %r27, %r27, 57, 7
	addi %r4, %r14, 2672
	li %r6, 0
	or %r9, %r28, %r28
227:
	xor %r7, %r6, %r27
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	addi %r5, %r14, 4608
	li %r10, 16
228:
	lbz %r8, 0(%r5)
	and %r8, %r8, %r7
	lbz %r11, 0(%r4)
	or %r11, %r11, %r8
	stb %r11, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 228b
	addi %r4, %r4, 112
	addi %r6, %r6, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 227b
	li %r26, 0
229:
	addi %r3, %r14, 1024
	rldicr %r4, %r26, 7, 56
	add %r4, %r4, %r14
	addi %r4, %r4, 2560
	li %r5, 1
	addi %r6, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 24(%r12)
	mtctr %r12
	bctrl
	xor %r3, %r26, %r27
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	li %r12, 0
	subf %r3, %r3, %r12
	addi %r4, %r14, 1024
	addi %r5, %r14, 4800
	li %r6, 64
230:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	and %r7, %r7, %r3
	xor %r8, %r8, %r7
	stb %r8, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 230b
	addi %r26, %r26, 1
	addi %r28, %r28, -1
	cmpldi %cr0, %r28, 0
	bne %cr0, 229b
	addi %r3, %r14, 4800
	addi %r4, %r14, 1280
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 32(%r12)
	mtctr %r12
	bctrl
	b 225f
224:
	subf %r29, %r17, %r15
	subf %r29, %r21, %r29
	addi %r29, %r29, -1
	add %r28, %r21, %r29
	addi %r28, %r28, 15
	rldicl %r28, %r28, 58, 6
	addi %r28, %r28, 1
	add %r29, %r29, %r25
	addi %r29, %r29, 8
	addi %r3, %r14, 1024
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 0(%r12)
	mtctr %r12
	bctrl
	addi %r4, %r14, 2560
	rldicr %r5, %r28, 6, 57
	li %r6, 0
231:
	xor %r7, %r6, %r29
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	li %r8, 128
	and %r7, %r7, %r8
	lbz %r8, 0(%r4)
	or %r8, %r8, %r7
	stb %r8, 0(%r4)
	addi %r4, %r4, 1
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 231b
	addi %r26, %r14, 4520
	add %r8, %r29, %r29
	add %r8, %r8, %r8
	add %r8, %r8, %r8
	li %r11, 88
	stdbrx %r8, %r26, %r11
	addi %r27, %r29, 8
	rldicl %r27, %r27, 58, 6
	addi %r4, %r14, 2616
	li %r6, 0
	or %r9, %r28, %r28
232:
	xor %r7, %r6, %r27
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	addi %r5, %r14, 4608
	li %r10, 8
233:
	lbz %r8, 0(%r5)
	and %r8, %r8, %r7
	lbz %r11, 0(%r4)
	or %r11, %r11, %r8
	stb %r11, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 233b
	addi %r4, %r4, 56
	addi %r6, %r6, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 232b
	li %r26, 0
234:
	addi %r3, %r14, 1024
	rldicr %r4, %r26, 6, 57
	add %r4, %r4, %r14
	addi %r4, %r4, 2560
	li %r5, 1
	addi %r6, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 24(%r12)
	mtctr %r12
	bctrl
	xor %r3, %r26, %r27
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	li %r12, 0
	subf %r3, %r3, %r12
	addi %r4, %r14, 1024
	addi %r5, %r14, 4800
	li %r6, 32
235:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	and %r7, %r7, %r3
	xor %r8, %r8, %r7
	stb %r8, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 235b
	addi %r26, %r26, 1
	addi %r28, %r28, -1
	cmpldi %cr0, %r28, 0
	bne %cr0, 234b
	addi %r3, %r14, 4800
	addi %r4, %r14, 1280
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 32(%r12)
	mtctr %r12
	bctrl
225:
	b 223f
222:
	subf %r29, %r17, %r15
	subf %r29, %r21, %r29
	addi %r29, %r29, -1
	add %r28, %r21, %r29
	addi %r28, %r28, 15
	rldicl %r28, %r28, 58, 6
	addi %r28, %r28, 1
	add %r29, %r29, %r25
	addi %r29, %r29, 8
	addi %r3, %r14, 1024
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 0(%r12)
	mtctr %r12
	bctrl
	addi %r4, %r14, 2560
	rldicr %r5, %r28, 6, 57
	li %r6, 0
236:
	xor %r7, %r6, %r29
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	li %r8, 128
	and %r7, %r7, %r8
	lbz %r8, 0(%r4)
	or %r8, %r8, %r7
	stb %r8, 0(%r4)
	addi %r4, %r4, 1
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 236b
	addi %r26, %r14, 4532
	add %r8, %r29, %r29
	add %r8, %r8, %r8
	add %r8, %r8, %r8
	li %r11, 76
	stdbrx %r8, %r26, %r11
	addi %r27, %r29, 8
	rldicl %r27, %r27, 58, 6
	addi %r4, %r14, 2616
	li %r6, 0
	or %r9, %r28, %r28
237:
	xor %r7, %r6, %r27
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	addi %r5, %r14, 4608
	li %r10, 8
238:
	lbz %r8, 0(%r5)
	and %r8, %r8, %r7
	lbz %r11, 0(%r4)
	or %r11, %r11, %r8
	stb %r11, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 238b
	addi %r4, %r4, 56
	addi %r6, %r6, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 237b
	li %r26, 0
239:
	addi %r3, %r14, 1024
	rldicr %r4, %r26, 6, 57
	add %r4, %r4, %r14
	addi %r4, %r4, 2560
	li %r5, 1
	addi %r6, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 24(%r12)
	mtctr %r12
	bctrl
	xor %r3, %r26, %r27
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	li %r12, 0
	subf %r3, %r3, %r12
	addi %r4, %r14, 1024
	addi %r5, %r14, 4800
	li %r6, 20
240:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	and %r7, %r7, %r3
	xor %r8, %r8, %r7
	stb %r8, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 240b
	addi %r26, %r26, 1
	addi %r28, %r28, -1
	cmpldi %cr0, %r28, 0
	bne %cr0, 239b
	addi %r3, %r14, 4800
	addi %r4, %r14, 1280
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 32(%r12)
	mtctr %r12
	bctrl
223:
	b 221f
220:
	subf %r29, %r17, %r15
	subf %r29, %r21, %r29
	addi %r29, %r29, -1
	add %r28, %r21, %r29
	addi %r28, %r28, 15
	rldicl %r28, %r28, 58, 6
	addi %r28, %r28, 1
	add %r29, %r29, %r25
	addi %r29, %r29, 8
	addi %r3, %r14, 1024
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 0(%r12)
	mtctr %r12
	bctrl
	addi %r4, %r14, 2560
	rldicr %r5, %r28, 6, 57
	li %r6, 0
241:
	xor %r7, %r6, %r29
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	li %r8, 128
	and %r7, %r7, %r8
	lbz %r8, 0(%r4)
	or %r8, %r8, %r7
	stb %r8, 0(%r4)
	addi %r4, %r4, 1
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 241b
	addi %r26, %r14, 4536
	add %r8, %r29, %r29
	add %r8, %r8, %r8
	add %r8, %r8, %r8
	std %r8, 72(%r26)
	addi %r27, %r29, 8
	rldicl %r27, %r27, 58, 6
	addi %r4, %r14, 2616
	li %r6, 0
	or %r9, %r28, %r28
242:
	xor %r7, %r6, %r27
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	addi %r5, %r14, 4608
	li %r10, 8
243:
	lbz %r8, 0(%r5)
	and %r8, %r8, %r7
	lbz %r11, 0(%r4)
	or %r11, %r11, %r8
	stb %r11, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 243b
	addi %r4, %r4, 56
	addi %r6, %r6, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 242b
	li %r26, 0
244:
	addi %r3, %r14, 1024
	rldicr %r4, %r26, 6, 57
	add %r4, %r4, %r14
	addi %r4, %r4, 2560
	li %r5, 1
	addi %r6, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 24(%r12)
	mtctr %r12
	bctrl
	xor %r3, %r26, %r27
	addi %r3, %r3, -1
	rldicl %r3, %r3, 1, 63
	li %r12, 0
	subf %r3, %r3, %r12
	addi %r4, %r14, 1024
	addi %r5, %r14, 4800
	li %r6, 16
245:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	and %r7, %r7, %r3
	xor %r8, %r8, %r7
	stb %r8, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 245b
	addi %r26, %r26, 1
	addi %r28, %r28, -1
	cmpldi %cr0, %r28, 0
	bne %cr0, 244b
	addi %r3, %r14, 4800
	addi %r4, %r14, 1280
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 32(%r12)
	mtctr %r12
	bctrl
221:
	add %r4, %r14, %r17
	add %r4, %r4, %r21
	addi %r5, %r14, 1280
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
246:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 246b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
	b 214f
213:
	addi %r4, %r14, 2560
	li %r5, 8
	li %r6, 0
247:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 247b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
248:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 248b
	add %r4, %r14, %r17
	add %r4, %r4, %r21
	subf %r4, %r19, %r4
	subf %r5, %r17, %r15
	subf %r5, %r21, %r5
	addi %r5, %r5, -1
	add %r5, %r5, %r14
	addi %r5, %r5, 2568
	or %r6, %r19, %r19
	cmpldi %cr0, %r6, 0
	bne %cr0, 249f
	b 250f
249:
251:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 251b
250:
	addi %r3, %r14, 1024
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 0(%r12)
	mtctr %r12
	bctrl
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
	li %r4, 0
	addi %r5, %r14, 2560
	add %r6, %r6, %r19
	addi %r6, %r6, 8
	addi %r3, %r14, 1024
	addi %r7, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 8(%r12)
	mtctr %r12
	bctrl
	subf %r4, %r17, %r15
	subf %r4, %r21, %r4
	addi %r4, %r4, -1
	add %r4, %r4, %r19
	addi %r4, %r4, 8
	addi %r3, %r14, 1024
	addi %r5, %r14, 1280
	addi %r6, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 16(%r12)
	mtctr %r12
	bctrl
	add %r4, %r14, %r17
	add %r4, %r4, %r21
	addi %r5, %r14, 1280
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
252:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 252b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
214:
	b 27f
26:
	li %r3, 0
27:
	b 23f
22:
	li %r3, 0
23:
	b 21f
20:
	li %r3, 0
21:
	addi %r12, %r1, 0
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r14, 112(%r12)
	ld %r15, 120(%r12)
	ld %r16, 128(%r12)
	ld %r17, 136(%r12)
	ld %r18, 144(%r12)
	ld %r19, 152(%r12)
	ld %r20, 160(%r12)
	ld %r21, 168(%r12)
	ld %r22, 176(%r12)
	ld %r23, 184(%r12)
	ld %r24, 192(%r12)
	ld %r25, 200(%r12)
	ld %r26, 208(%r12)
	ld %r27, 216(%r12)
	ld %r28, 224(%r12)
	ld %r29, 232(%r12)
	addi %r1, %r1, 256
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
	addi %r12, %r1, 0
	li %r11, 0
	std %r11, 96(%r12)
	std %r11, 104(%r12)
	std %r11, 112(%r12)
	std %r11, 120(%r12)
	std %r11, 128(%r12)
	std %r11, 136(%r12)
	std %r11, 144(%r12)
	std %r11, 152(%r12)
	addi %r1, %r1, 160
	addi %r1, %r1, 32
	blr

vg_rsa_pss_sign_precomputed:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	stdu %r1, -240(%r1)
	addi %r12, %r1, 0
	ld %r11, 368(%r12)
	std %r11, 96(%r12)
	ld %r11, 376(%r12)
	std %r11, 104(%r12)
	ld %r11, 384(%r12)
	std %r11, 112(%r12)
	ld %r11, 392(%r12)
	std %r11, 120(%r12)
	ld %r11, 400(%r12)
	std %r11, 128(%r12)
	ld %r11, 408(%r12)
	std %r11, 136(%r12)
	ld %r11, 416(%r12)
	std %r11, 144(%r12)
	ld %r11, 424(%r12)
	std %r11, 152(%r12)
	ld %r11, 432(%r12)
	std %r11, 160(%r12)
	ld %r11, 440(%r12)
	std %r11, 168(%r12)
	ld %r11, 448(%r12)
	std %r11, 176(%r12)
	ld %r11, 456(%r12)
	std %r11, 184(%r12)
	ld %r11, 464(%r12)
	std %r11, 192(%r12)
	ld %r11, 472(%r12)
	std %r11, 200(%r12)
	ld %r11, 480(%r12)
	std %r11, 208(%r12)
	ld %r11, 488(%r12)
	std %r11, 216(%r12)
	ld %r11, 496(%r12)
	std %r11, 224(%r12)
	ld %r11, 504(%r12)
	std %r11, 232(%r12)
	stdu %r1, -256(%r1)
	addi %r12, %r1, 0
	std %r14, 112(%r12)
	std %r15, 120(%r12)
	std %r16, 128(%r12)
	std %r17, 136(%r12)
	std %r18, 144(%r12)
	std %r19, 152(%r12)
	std %r20, 160(%r12)
	std %r21, 168(%r12)
	std %r22, 176(%r12)
	std %r23, 184(%r12)
	std %r24, 192(%r12)
	std %r25, 200(%r12)
	std %r26, 208(%r12)
	std %r27, 216(%r12)
	std %r28, 224(%r12)
	std %r29, 232(%r12)
	mflr %r0
	std %r0, 240(%r12)
	ld %r14, 448(%r12)
	or %r15, %r6, %r6
	or %r16, %r3, %r3
	or %r17, %r9, %r9
	or %r18, %r10, %r10
	ld %r19, 440(%r12)
	or %r20, %r5, %r5
	or %r21, %r7, %r7
	or %r22, %r8, %r8
	lbz %r9, 0(%r5)
	rldicl %r10, %r9, 63, 1
	rldicl %r11, %r10, 63, 1
	or %r10, %r10, %r11
	rldicl %r11, %r10, 62, 2
	or %r10, %r10, %r11
	rldicl %r11, %r10, 60, 4
	or %r10, %r10, %r11
	addi %r11, %r10, -1
	rldicl %r11, %r11, 1, 63
	or %r23, %r11, %r11
	cmpldi %cr0, %r9, 0
	beq %cr0, 20f
	addi %r3, %r1, 0
	ld %r3, 464(%r3)
	ld %r3, 48(%r3)
	subf %r3, %r3, %r15
	subf %r3, %r23, %r3
	addi %r3, %r3, -2
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 22f
	addi %r3, %r1, 0
	ld %r3, 464(%r3)
	ld %r3, 48(%r3)
	subf %r3, %r3, %r15
	subf %r3, %r23, %r3
	addi %r3, %r3, -2
	subf %r3, %r19, %r3
	rldicl %r3, %r3, 1, 63
	rldicl %r5, %r19, 1, 63
	or %r3, %r3, %r5
	cmpldi %cr0, %r3, 0
	bne %cr0, 24f
	addi %r4, %r14, 2560
	li %r5, 8
	li %r6, 0
26:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 26b
	addi %r6, %r1, 0
	ld %r6, 464(%r6)
	ld %r6, 48(%r6)
	addi %r12, %r1, 0
	ld %r4, 416(%r12)
	addi %r5, %r14, 2568
27:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 27b
	addi %r5, %r1, 0
	ld %r5, 464(%r5)
	ld %r5, 48(%r5)
	add %r5, %r5, %r14
	addi %r5, %r5, 2568
	addi %r12, %r1, 0
	ld %r4, 432(%r12)
	or %r6, %r19, %r19
	cmpldi %cr0, %r6, 0
	bne %cr0, 28f
	b 29f
28:
210:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 210b
29:
	addi %r3, %r14, 1024
	addi %r12, %r1, 0
	ld %r12, 464(%r12)
	ld %r12, 0(%r12)
	mtctr %r12
	bctrl
	addi %r6, %r1, 0
	ld %r6, 464(%r6)
	ld %r6, 48(%r6)
	li %r4, 0
	addi %r5, %r14, 2560
	add %r6, %r6, %r19
	addi %r6, %r6, 8
	addi %r3, %r14, 1024
	addi %r7, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 464(%r12)
	ld %r12, 8(%r12)
	mtctr %r12
	bctrl
	addi %r4, %r1, 0
	ld %r4, 464(%r4)
	ld %r4, 48(%r4)
	add %r4, %r4, %r19
	addi %r4, %r4, 8
	addi %r3, %r14, 1024
	addi %r5, %r14, 1280
	addi %r6, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 464(%r12)
	ld %r12, 16(%r12)
	mtctr %r12
	bctrl
	addi %r4, %r14, 0
	or %r5, %r15, %r15
	li %r6, 0
211:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 211b
	addi %r5, %r1, 0
	ld %r5, 464(%r5)
	ld %r5, 48(%r5)
	addi %r4, %r14, 0
	add %r4, %r4, %r15
	subf %r4, %r19, %r4
	subf %r4, %r5, %r4
	addi %r4, %r4, -2
	li %r5, 1
	stb %r5, 0(%r4)
	addi %r5, %r4, 1
	addi %r12, %r1, 0
	ld %r4, 432(%r12)
	or %r6, %r19, %r19
	cmpldi %cr0, %r6, 0
	bne %cr0, 212f
	b 213f
212:
214:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 214b
213:
	addi %r6, %r1, 0
	ld %r6, 464(%r6)
	ld %r6, 48(%r6)
	addi %r4, %r14, 1280
	addi %r5, %r14, 0
	add %r5, %r5, %r15
	subf %r5, %r6, %r5
	addi %r5, %r5, -1
215:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 215b
	addi %r4, %r14, 0
	add %r4, %r4, %r15
	addi %r4, %r4, -1
	li %r5, 188
	stb %r5, 0(%r4)
	addi %r25, %r1, 0
	ld %r25, 464(%r25)
	ld %r25, 48(%r25)
	addi %r24, %r14, 0
	add %r24, %r24, %r15
	subf %r24, %r25, %r24
	addi %r24, %r24, -1
	addi %r26, %r14, 0
	add %r26, %r26, %r23
	subf %r27, %r23, %r15
	subf %r27, %r25, %r27
	addi %r27, %r27, -1
	li %r28, 0
	li %r29, 0
216:
	addi %r3, %r14, 1024
	addi %r12, %r1, 0
	ld %r12, 472(%r12)
	ld %r12, 0(%r12)
	mtctr %r12
	bctrl
	addi %r3, %r14, 1024
	li %r4, 0
	or %r5, %r24, %r24
	or %r6, %r25, %r25
	addi %r7, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 472(%r12)
	ld %r12, 8(%r12)
	mtctr %r12
	bctrl
	addi %r5, %r14, 1344
	or %r8, %r28, %r28
	stb %r8, 3(%r5)
	rldicl %r8, %r8, 56, 8
	stb %r8, 2(%r5)
	rldicl %r8, %r8, 56, 8
	stb %r8, 1(%r5)
	rldicl %r8, %r8, 56, 8
	stb %r8, 0(%r5)
	addi %r3, %r14, 1024
	or %r4, %r25, %r25
	li %r6, 4
	addi %r7, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 472(%r12)
	ld %r12, 8(%r12)
	mtctr %r12
	bctrl
	addi %r3, %r14, 1024
	addi %r4, %r25, 4
	addi %r5, %r14, 1280
	addi %r6, %r14, 1352
	addi %r12, %r1, 0
	ld %r12, 472(%r12)
	ld %r12, 16(%r12)
	mtctr %r12
	bctrl
	addi %r9, %r1, 0
	ld %r9, 472(%r9)
	ld %r9, 48(%r9)
	addi %r11, %r14, 1280
	add %r12, %r26, %r29
	subf %r8, %r29, %r27
	subf %r10, %r9, %r8
	rldicl %r6, %r10, 1, 63
	li %r7, 0
	subf %r6, %r6, %r7
	and %r10, %r10, %r6
	add %r9, %r9, %r10
217:
	lbz %r10, 0(%r11)
	lbz %r8, 0(%r12)
	xor %r8, %r8, %r10
	stb %r8, 0(%r12)
	addi %r11, %r11, 1
	addi %r12, %r12, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 217b
	addi %r12, %r1, 0
	ld %r12, 472(%r12)
	ld %r12, 48(%r12)
	addi %r28, %r28, 1
	add %r29, %r29, %r12
	subf %r12, %r27, %r29
	rldicl %r12, %r12, 1, 63
	cmpldi %cr0, %r12, 0
	bne %cr0, 216b
	lbz %r9, 0(%r20)
	rldicl %r10, %r9, 63, 1
	rldicl %r11, %r10, 63, 1
	or %r10, %r10, %r11
	rldicl %r11, %r10, 62, 2
	or %r10, %r10, %r11
	rldicl %r11, %r10, 60, 4
	or %r10, %r10, %r11
	addi %r11, %r10, -1
	rldicl %r11, %r11, 1, 63
	li %r8, 0
	subf %r8, %r11, %r8
	li %r7, 255
	and %r8, %r8, %r7
	or %r10, %r10, %r8
	addi %r4, %r14, 0
	add %r4, %r4, %r23
	lbz %r5, 0(%r4)
	and %r5, %r5, %r10
	stb %r5, 0(%r4)
	stdu %r1, -208(%r1)
	addi %r12, %r1, 0
	std %r17, 96(%r12)
	std %r18, 104(%r12)
	ld %r0, 560(%r12)
	std %r0, 112(%r12)
	ld %r0, 568(%r12)
	std %r0, 120(%r12)
	ld %r0, 576(%r12)
	std %r0, 128(%r12)
	ld %r0, 584(%r12)
	std %r0, 136(%r12)
	ld %r0, 592(%r12)
	std %r0, 144(%r12)
	ld %r0, 600(%r12)
	std %r0, 152(%r12)
	ld %r0, 608(%r12)
	std %r0, 160(%r12)
	ld %r0, 616(%r12)
	std %r0, 168(%r12)
	li %r0, 8192
	add %r0, %r14, %r0
	std %r0, 176(%r12)
	ld %r11, 664(%r12)
	addi %r11, %r11, -1024
	std %r11, 184(%r12)
	ld %r0, 688(%r12)
	std %r0, 192(%r12)
	ld %r0, 696(%r12)
	std %r0, 200(%r12)
	or %r3, %r16, %r16
	or %r4, %r15, %r15
	or %r5, %r20, %r20
	or %r6, %r15, %r15
	or %r7, %r21, %r21
	or %r8, %r22, %r22
	addi %r9, %r14, 0
	or %r10, %r15, %r15
	bl {vg_rsa_private_checked_precomputed}
	addi %r1, %r1, 208
	b 25f
24:
	or %r4, %r16, %r16
	or %r5, %r15, %r15
	li %r6, 0
218:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 218b
	li %r3, 0
25:
	b 23f
22:
	or %r4, %r16, %r16
	or %r5, %r15, %r15
	li %r6, 0
219:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 219b
	li %r3, 0
23:
	b 21f
20:
	or %r4, %r16, %r16
	or %r5, %r15, %r15
	li %r6, 0
220:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 220b
	li %r3, 0
21:
	addi %r12, %r1, 0
	ld %r0, 240(%r12)
	mtlr %r0
	ld %r14, 112(%r12)
	ld %r15, 120(%r12)
	ld %r16, 128(%r12)
	ld %r17, 136(%r12)
	ld %r18, 144(%r12)
	ld %r19, 152(%r12)
	ld %r20, 160(%r12)
	ld %r21, 168(%r12)
	ld %r22, 176(%r12)
	ld %r23, 184(%r12)
	ld %r24, 192(%r12)
	ld %r25, 200(%r12)
	ld %r26, 208(%r12)
	ld %r27, 216(%r12)
	ld %r28, 224(%r12)
	ld %r29, 232(%r12)
	addi %r1, %r1, 256
	li %r0, 0
	stdu %r1, -3792(%r1)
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
	addi %r1, %r1, 3792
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
	addi %r1, %r1, 240
	addi %r1, %r1, 32
	blr
