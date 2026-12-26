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
	ld %r11, 40(%r11)
	addi %r12, %r11, -0
	cmpldi %cr0, %r12, 0
	beq %cr0, 20f
	addi %r12, %r11, -1
	cmpldi %cr0, %r12, 0
	beq %cr0, 22f
	rldicl %r12, %r11, 62, 2
	cmpldi %cr0, %r12, 0
	beq %cr0, 24f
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
	beq %cr0, 26f
	addi %r3, %r21, -1
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 28f
	cmpldi %cr0, %r20, 0
	beq %cr0, 210f
	li %r4, 0
	b 211f
210:
	or %r4, %r19, %r19
211:
	addi %r3, %r21, -1
	subf %r3, %r4, %r3
	rldicl %r3, %r3, 1, 63
	rldicl %r5, %r4, 1, 63
	or %r3, %r3, %r5
	cmpldi %cr0, %r3, 0
	bne %cr0, 212f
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
214:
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
215:
	lbz %r10, 0(%r11)
	lbz %r8, 0(%r12)
	xor %r8, %r8, %r10
	stb %r8, 0(%r12)
	addi %r11, %r11, 1
	addi %r12, %r12, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 215b
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 48(%r12)
	addi %r28, %r28, 1
	add %r29, %r29, %r12
	subf %r12, %r27, %r29
	rldicl %r12, %r12, 1, 63
	cmpldi %cr0, %r12, 0
	bne %cr0, 214b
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
216:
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
	bne %cr0, 216b
	add %r4, %r14, %r15
	addi %r4, %r4, -1
	lbz %r24, 0(%r4)
	li %r3, 1
	xor %r9, %r9, %r3
	or %r24, %r24, %r9
	subf %r25, %r8, %r21
	addi %r25, %r25, -1
	cmpldi %cr0, %r20, 0
	beq %cr0, 217f
	b 218f
217:
	xor %r3, %r25, %r19
	or %r24, %r24, %r3
218:
	cmpldi %cr0, %r20, 0
	beq %cr0, 219f
	addi %r4, %r14, 2560
	li %r5, 2048
	li %r6, 0
221:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 221b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
222:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 222b
	add %r4, %r14, %r17
	subf %r5, %r17, %r15
	subf %r5, %r21, %r5
	addi %r5, %r5, -1
	add %r5, %r5, %r14
	addi %r5, %r5, 2568
	or %r6, %r21, %r21
223:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 223b
	addi %r8, %r8, 1
	li %r9, 1
	li %r10, 10
	subf %r12, %r17, %r15
	subf %r12, %r21, %r12
	addi %r12, %r12, -1
	add %r12, %r12, %r14
	addi %r12, %r12, 2568
224:
	or %r4, %r12, %r12
	add %r5, %r4, %r9
	li %r6, 1
	and %r6, %r8, %r6
	li %r7, 0
	subf %r6, %r6, %r7
	or %r7, %r21, %r21
225:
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
	bne %cr0, 225b
	rldicl %r8, %r8, 63, 1
	add %r9, %r9, %r9
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 224b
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
	add %r4, %r14, %r17
	add %r4, %r4, %r21
	addi %r5, %r14, 1280
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
231:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 231b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
	b 220f
219:
	addi %r4, %r14, 2560
	li %r5, 8
	li %r6, 0
232:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 232b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
233:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 233b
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
	bne %cr0, 234f
	b 235f
234:
236:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 236b
235:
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
237:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 237b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
220:
	b 213f
212:
	li %r3, 0
213:
	b 29f
28:
	li %r3, 0
29:
	b 27f
26:
	li %r3, 0
27:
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
	b 25f
24:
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
	beq %cr0, 238f
	addi %r3, %r21, -1
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 240f
	cmpldi %cr0, %r20, 0
	beq %cr0, 242f
	li %r4, 0
	b 243f
242:
	or %r4, %r19, %r19
243:
	addi %r3, %r21, -1
	subf %r3, %r4, %r3
	rldicl %r3, %r3, 1, 63
	rldicl %r5, %r4, 1, 63
	or %r3, %r3, %r5
	cmpldi %cr0, %r3, 0
	bne %cr0, 244f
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
246:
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
247:
	lbz %r10, 0(%r11)
	lbz %r8, 0(%r12)
	xor %r8, %r8, %r10
	stb %r8, 0(%r12)
	addi %r11, %r11, 1
	addi %r12, %r12, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 247b
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 48(%r12)
	addi %r28, %r28, 1
	add %r29, %r29, %r12
	subf %r12, %r27, %r29
	rldicl %r12, %r12, 1, 63
	cmpldi %cr0, %r12, 0
	bne %cr0, 246b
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
248:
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
	bne %cr0, 248b
	add %r4, %r14, %r15
	addi %r4, %r4, -1
	lbz %r24, 0(%r4)
	li %r3, 1
	xor %r9, %r9, %r3
	or %r24, %r24, %r9
	subf %r25, %r8, %r21
	addi %r25, %r25, -1
	cmpldi %cr0, %r20, 0
	beq %cr0, 249f
	b 250f
249:
	xor %r3, %r25, %r19
	or %r24, %r24, %r3
250:
	cmpldi %cr0, %r20, 0
	beq %cr0, 251f
	addi %r4, %r14, 2560
	li %r5, 2048
	li %r6, 0
253:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 253b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
254:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 254b
	add %r4, %r14, %r17
	subf %r5, %r17, %r15
	subf %r5, %r21, %r5
	addi %r5, %r5, -1
	add %r5, %r5, %r14
	addi %r5, %r5, 2568
	or %r6, %r21, %r21
255:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 255b
	addi %r8, %r8, 1
	li %r9, 1
	li %r10, 10
	subf %r12, %r17, %r15
	subf %r12, %r21, %r12
	addi %r12, %r12, -1
	add %r12, %r12, %r14
	addi %r12, %r12, 2568
256:
	or %r4, %r12, %r12
	add %r5, %r4, %r9
	li %r6, 1
	and %r6, %r8, %r6
	li %r7, 0
	subf %r6, %r6, %r7
	or %r7, %r21, %r21
257:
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
	bne %cr0, 257b
	rldicl %r8, %r8, 63, 1
	add %r9, %r9, %r9
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 256b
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
258:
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
	bne %cr0, 258b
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
259:
	xor %r7, %r6, %r27
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	addi %r5, %r14, 4608
	li %r10, 8
260:
	lbz %r8, 0(%r5)
	and %r8, %r8, %r7
	lbz %r11, 0(%r4)
	or %r11, %r11, %r8
	stb %r11, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 260b
	addi %r4, %r4, 56
	addi %r6, %r6, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 259b
	li %r26, 0
261:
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
262:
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
	bne %cr0, 262b
	addi %r26, %r26, 1
	addi %r28, %r28, -1
	cmpldi %cr0, %r28, 0
	bne %cr0, 261b
	addi %r3, %r14, 4800
	addi %r4, %r14, 1280
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 32(%r12)
	mtctr %r12
	bctrl
	add %r4, %r14, %r17
	add %r4, %r4, %r21
	addi %r5, %r14, 1280
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
263:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 263b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
	b 252f
251:
	addi %r4, %r14, 2560
	li %r5, 8
	li %r6, 0
264:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 264b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
265:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 265b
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
	bne %cr0, 266f
	b 267f
266:
268:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 268b
267:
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
269:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 269b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
252:
	b 245f
244:
	li %r3, 0
245:
	b 241f
240:
	li %r3, 0
241:
	b 239f
238:
	li %r3, 0
239:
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
25:
	b 23f
22:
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
	beq %cr0, 270f
	addi %r3, %r21, -1
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 272f
	cmpldi %cr0, %r20, 0
	beq %cr0, 274f
	li %r4, 0
	b 275f
274:
	or %r4, %r19, %r19
275:
	addi %r3, %r21, -1
	subf %r3, %r4, %r3
	rldicl %r3, %r3, 1, 63
	rldicl %r5, %r4, 1, 63
	or %r3, %r3, %r5
	cmpldi %cr0, %r3, 0
	bne %cr0, 276f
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
278:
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
279:
	lbz %r10, 0(%r11)
	lbz %r8, 0(%r12)
	xor %r8, %r8, %r10
	stb %r8, 0(%r12)
	addi %r11, %r11, 1
	addi %r12, %r12, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 279b
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 48(%r12)
	addi %r28, %r28, 1
	add %r29, %r29, %r12
	subf %r12, %r27, %r29
	rldicl %r12, %r12, 1, 63
	cmpldi %cr0, %r12, 0
	bne %cr0, 278b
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
280:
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
	bne %cr0, 280b
	add %r4, %r14, %r15
	addi %r4, %r4, -1
	lbz %r24, 0(%r4)
	li %r3, 1
	xor %r9, %r9, %r3
	or %r24, %r24, %r9
	subf %r25, %r8, %r21
	addi %r25, %r25, -1
	cmpldi %cr0, %r20, 0
	beq %cr0, 281f
	b 282f
281:
	xor %r3, %r25, %r19
	or %r24, %r24, %r3
282:
	cmpldi %cr0, %r20, 0
	beq %cr0, 283f
	addi %r4, %r14, 2560
	li %r5, 2048
	li %r6, 0
285:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 285b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
286:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 286b
	add %r4, %r14, %r17
	subf %r5, %r17, %r15
	subf %r5, %r21, %r5
	addi %r5, %r5, -1
	add %r5, %r5, %r14
	addi %r5, %r5, 2568
	or %r6, %r21, %r21
287:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 287b
	addi %r8, %r8, 1
	li %r9, 1
	li %r10, 10
	subf %r12, %r17, %r15
	subf %r12, %r21, %r12
	addi %r12, %r12, -1
	add %r12, %r12, %r14
	addi %r12, %r12, 2568
288:
	or %r4, %r12, %r12
	add %r5, %r4, %r9
	li %r6, 1
	and %r6, %r8, %r6
	li %r7, 0
	subf %r6, %r6, %r7
	or %r7, %r21, %r21
289:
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
	bne %cr0, 289b
	rldicl %r8, %r8, 63, 1
	add %r9, %r9, %r9
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 288b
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
290:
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
	bne %cr0, 290b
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
291:
	xor %r7, %r6, %r27
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	addi %r5, %r14, 4608
	li %r10, 8
292:
	lbz %r8, 0(%r5)
	and %r8, %r8, %r7
	lbz %r11, 0(%r4)
	or %r11, %r11, %r8
	stb %r11, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 292b
	addi %r4, %r4, 56
	addi %r6, %r6, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 291b
	li %r26, 0
293:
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
294:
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
	bne %cr0, 294b
	addi %r26, %r26, 1
	addi %r28, %r28, -1
	cmpldi %cr0, %r28, 0
	bne %cr0, 293b
	addi %r3, %r14, 4800
	addi %r4, %r14, 1280
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 32(%r12)
	mtctr %r12
	bctrl
	add %r4, %r14, %r17
	add %r4, %r4, %r21
	addi %r5, %r14, 1280
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
295:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 295b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
	b 284f
283:
	addi %r4, %r14, 2560
	li %r5, 8
	li %r6, 0
296:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 296b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
297:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 297b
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
	bne %cr0, 298f
	b 299f
298:
2100:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2100b
299:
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
2101:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2101b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
284:
	b 277f
276:
	li %r3, 0
277:
	b 273f
272:
	li %r3, 0
273:
	b 271f
270:
	li %r3, 0
271:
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
23:
	b 21f
20:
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
	beq %cr0, 2102f
	addi %r3, %r21, -1
	rldicl %r3, %r3, 1, 63
	cmpldi %cr0, %r3, 0
	bne %cr0, 2104f
	cmpldi %cr0, %r20, 0
	beq %cr0, 2106f
	li %r4, 0
	b 2107f
2106:
	or %r4, %r19, %r19
2107:
	addi %r3, %r21, -1
	subf %r3, %r4, %r3
	rldicl %r3, %r3, 1, 63
	rldicl %r5, %r4, 1, 63
	or %r3, %r3, %r5
	cmpldi %cr0, %r3, 0
	bne %cr0, 2108f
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
2110:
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
2111:
	lbz %r10, 0(%r11)
	lbz %r8, 0(%r12)
	xor %r8, %r8, %r10
	stb %r8, 0(%r12)
	addi %r11, %r11, 1
	addi %r12, %r12, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 2111b
	addi %r12, %r1, 0
	ld %r12, 408(%r12)
	ld %r12, 48(%r12)
	addi %r28, %r28, 1
	add %r29, %r29, %r12
	subf %r12, %r27, %r29
	rldicl %r12, %r12, 1, 63
	cmpldi %cr0, %r12, 0
	bne %cr0, 2110b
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
2112:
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
	bne %cr0, 2112b
	add %r4, %r14, %r15
	addi %r4, %r4, -1
	lbz %r24, 0(%r4)
	li %r3, 1
	xor %r9, %r9, %r3
	or %r24, %r24, %r9
	subf %r25, %r8, %r21
	addi %r25, %r25, -1
	cmpldi %cr0, %r20, 0
	beq %cr0, 2113f
	b 2114f
2113:
	xor %r3, %r25, %r19
	or %r24, %r24, %r3
2114:
	cmpldi %cr0, %r20, 0
	beq %cr0, 2115f
	addi %r4, %r14, 2560
	li %r5, 2048
	li %r6, 0
2117:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2117b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
2118:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2118b
	add %r4, %r14, %r17
	subf %r5, %r17, %r15
	subf %r5, %r21, %r5
	addi %r5, %r5, -1
	add %r5, %r5, %r14
	addi %r5, %r5, 2568
	or %r6, %r21, %r21
2119:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2119b
	addi %r8, %r8, 1
	li %r9, 1
	li %r10, 10
	subf %r12, %r17, %r15
	subf %r12, %r21, %r12
	addi %r12, %r12, -1
	add %r12, %r12, %r14
	addi %r12, %r12, 2568
2120:
	or %r4, %r12, %r12
	add %r5, %r4, %r9
	li %r6, 1
	and %r6, %r8, %r6
	li %r7, 0
	subf %r6, %r6, %r7
	or %r7, %r21, %r21
2121:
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
	bne %cr0, 2121b
	rldicl %r8, %r8, 63, 1
	add %r9, %r9, %r9
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 2120b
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
2122:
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
	bne %cr0, 2122b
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
2123:
	xor %r7, %r6, %r27
	addi %r7, %r7, -1
	rldicl %r7, %r7, 1, 63
	li %r12, 0
	subf %r7, %r7, %r12
	addi %r5, %r14, 4608
	li %r10, 8
2124:
	lbz %r8, 0(%r5)
	and %r8, %r8, %r7
	lbz %r11, 0(%r4)
	or %r11, %r11, %r8
	stb %r11, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 2124b
	addi %r4, %r4, 56
	addi %r6, %r6, 1
	addi %r9, %r9, -1
	cmpldi %cr0, %r9, 0
	bne %cr0, 2123b
	li %r26, 0
2125:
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
2126:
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
	bne %cr0, 2126b
	addi %r26, %r26, 1
	addi %r28, %r28, -1
	cmpldi %cr0, %r28, 0
	bne %cr0, 2125b
	addi %r3, %r14, 4800
	addi %r4, %r14, 1280
	addi %r12, %r1, 0
	ld %r12, 400(%r12)
	ld %r12, 32(%r12)
	mtctr %r12
	bctrl
	add %r4, %r14, %r17
	add %r4, %r4, %r21
	addi %r5, %r14, 1280
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
2127:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2127b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
	b 2116f
2115:
	addi %r4, %r14, 2560
	li %r5, 8
	li %r6, 0
2128:
	stb %r6, 0(%r4)
	addi %r4, %r4, 1
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 2128b
	or %r4, %r16, %r16
	addi %r5, %r14, 2568
	subf %r6, %r17, %r15
	subf %r6, %r21, %r6
	addi %r6, %r6, -1
2129:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2129b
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
	bne %cr0, 2130f
	b 2131f
2130:
2132:
	lbz %r7, 0(%r4)
	stb %r7, 0(%r5)
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2132b
2131:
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
2133:
	lbz %r7, 0(%r4)
	lbz %r8, 0(%r5)
	xor %r7, %r7, %r8
	or %r24, %r24, %r7
	addi %r4, %r4, 1
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 2133b
	addi %r3, %r24, -1
	rldicl %r3, %r3, 1, 63
2116:
	b 2109f
2108:
	li %r3, 0
2109:
	b 2105f
2104:
	li %r3, 0
2105:
	b 2103f
2102:
	li %r3, 0
2103:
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
21:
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
