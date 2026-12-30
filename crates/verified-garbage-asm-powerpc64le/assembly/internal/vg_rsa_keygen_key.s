// The functions of `src/internal/vg_rsa_keygen_key.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_keygen_key:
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
	std %r29, 88(%r11)
	std %r30, 96(%r11)
	std %r31, 104(%r11)
	addi %r31, %r11, 0
	addi %r14, %r3, 0
	addi %r15, %r5, 0
	addi %r16, %r7, 0
	addi %r17, %r9, 0
	addi %r22, %r8, 0
	addi %r24, %r4, 0
	addi %r18, %r1, 96
	ld %r18, 0(%r18)
	addi %r19, %r1, 112
	ld %r19, 0(%r19)
	addi %r20, %r1, 128
	ld %r20, 0(%r20)
	addi %r21, %r1, 144
	ld %r21, 0(%r21)
	addi %r23, %r1, 152
	ld %r23, 0(%r23)
	rldicl %r29, %r22, 63, 1
	addi %r30, %r29, 2
	rldicr %r30, %r30, 2, 61
	li %r8, 62
	mulld %r8, %r8, %r30
	rldicl %r8, %r8, 62, 2
	addi %r5, %r31, 160
	li %r0, 0
20:
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 20b
	addi %r6, %r16, 0
	addi %r8, %r22, 0
	li %r5, 22
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
21:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 21b
	addi %r6, %r17, 0
	addi %r8, %r22, 0
	li %r5, 23
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
22:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	addi %r6, %r21, 0
	addi %r8, %r23, 0
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r8
	addi %r5, %r5, -1
23:
	lbz %r0, 0(%r6)
	stb %r0, 0(%r5)
	addi %r6, %r6, 1
	addi %r5, %r5, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 23b
	li %r6, 0
	li %r5, 15
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 1
	stw %r0, 0(%r5)
	li %r5, 16
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 2
	stw %r0, 0(%r5)
	li %r5, 17
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 3
	stw %r0, 0(%r5)
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 1
	stw %r0, 0(%r5)
	addi %r6, %r22, 0
	li %r5, 19
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 1
	stw %r0, 0(%r5)
	li %r6, 4
	li %r5, 20
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	add %r5, %r5, %r6
	li %r0, 2
	stw %r0, 0(%r5)
	li %r9, 1
	li %r5, 18
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 24f
	addi %r8, %r29, 0
26:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 26b
	b 25f
24:
	rldicl %r8, %r29, 63, 1
27:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 27b
25:
	mflr %r10
	li %r5, 28
	li %r6, 22
	li %r7, 23
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 112(%r31)
	li %r5, 24
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 22
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 23
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 112(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 28f
	addi %r8, %r29, 0
210:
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
	bne %cr0, 210b
	b 29f
28:
	rldicl %r8, %r29, 63, 1
211:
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
	bne %cr0, 211b
29:
	li %r5, 25
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 23
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 22
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 112(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 212f
	addi %r8, %r29, 0
214:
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
	bne %cr0, 214b
	b 213f
212:
	rldicl %r8, %r29, 63, 1
215:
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
	bne %cr0, 215b
213:
	mflr %r10
	li %r5, 28
	li %r6, 24
	li %r7, 15
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 112(%r31)
	li %r5, 26
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 28
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 10
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 112(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 216f
	addi %r8, %r29, 0
218:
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
	bne %cr0, 218b
	b 217f
216:
	rldicl %r8, %r29, 63, 1
219:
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
	bne %cr0, 219b
217:
	mflr %r10
	li %r5, 28
	li %r6, 25
	li %r7, 15
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 112(%r31)
	li %r5, 27
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 28
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 10
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 112(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 220f
	addi %r8, %r29, 0
222:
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
	bne %cr0, 222b
	b 221f
220:
	rldicl %r8, %r29, 63, 1
223:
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
	bne %cr0, 223b
221:
	mflr %r7
	li %r5, 56
	li %r6, 26
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 57
	li %r6, 27
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 55
	li %r6, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicr %r11, %r22, 3, 60
224:
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 124(%r31)
	li %r5, 58
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 56
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 124(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 225f
	addi %r8, %r29, 0
227:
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
	bne %cr0, 227b
	b 226f
225:
	rldicl %r8, %r29, 63, 1
228:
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
	bne %cr0, 228b
226:
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 58
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 55
	li %r6, 55
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 56
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 56
	li %r6, 56
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 229f
	addi %r8, %r29, 0
231:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 231b
	b 230f
229:
	rldicl %r8, %r29, 63, 1
232:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 232b
230:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 224b
	mflr %r7
	li %r5, 32
	li %r6, 55
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 30
	li %r6, 26
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 31
	li %r6, 27
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicr %r11, %r22, 3, 60
233:
	li %r5, 30
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	li %r5, 31
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 116(%r31)
	lwz %r0, 116(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 116(%r31)
	lwz %r0, 112(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 116(%r31)
	and %r0, %r0, %r3
	stw %r0, 120(%r31)
	mflr %r7
	li %r5, 28
	li %r6, 30
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r9, 0
	li %r5, 28
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 234f
	addi %r8, %r29, 0
236:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 236b
	b 235f
234:
	rldicl %r8, %r29, 63, 1
237:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 237b
235:
	li %r5, 30
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 30
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 28
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 120(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 238f
	addi %r8, %r29, 0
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
239:
	mflr %r7
	li %r5, 28
	li %r6, 31
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r9, 0
	li %r5, 28
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 242f
	addi %r8, %r29, 0
244:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 244b
	b 243f
242:
	rldicl %r8, %r29, 63, 1
245:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 245b
243:
	li %r5, 31
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 31
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 28
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 120(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 246f
	addi %r8, %r29, 0
248:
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
	bne %cr0, 248b
	b 247f
246:
	rldicl %r8, %r29, 63, 1
249:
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
	bne %cr0, 249b
247:
	mflr %r7
	li %r5, 28
	li %r6, 32
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r9, 0
	li %r5, 28
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 250f
	addi %r8, %r29, 0
252:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 252b
	b 251f
250:
	rldicl %r8, %r29, 63, 1
253:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 253b
251:
	li %r5, 32
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 32
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 28
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 120(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 254f
	addi %r8, %r29, 0
256:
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
	bne %cr0, 256b
	b 255f
254:
	rldicl %r8, %r29, 63, 1
257:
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
	bne %cr0, 257b
255:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 233b
	li %r5, 31
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	lwz %r0, 112(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 112(%r31)
	li %r5, 33
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 30
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 31
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 112(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 258f
	addi %r8, %r29, 0
260:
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
	bne %cr0, 260b
	b 259f
258:
	rldicl %r8, %r29, 63, 1
261:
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
	bne %cr0, 261b
259:
	li %r5, 34
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 31
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 30
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 112(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 262f
	addi %r8, %r29, 0
264:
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
	bne %cr0, 264b
	b 263f
262:
	rldicl %r8, %r29, 63, 1
265:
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
	bne %cr0, 265b
263:
	mflr %r10
	li %r5, 28
	li %r6, 34
	li %r7, 16
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 116(%r31)
	li %r5, 29
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 34
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 17
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 116(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 266f
	addi %r8, %r29, 0
268:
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
	bne %cr0, 268b
	b 267f
266:
	rldicl %r8, %r29, 63, 1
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
267:
	mflr %r7
	li %r5, 8
	li %r6, 29
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 0
	li %r6, 33
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicl %r11, %r22, 62, 2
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
	li %r5, 35
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 1
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 116(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 270f
	addi %r8, %r29, 0
272:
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
	bne %cr0, 272b
	b 271f
270:
	rldicl %r8, %r29, 63, 1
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
271:
	mflr %r7
	li %r5, 60
	li %r6, 32
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 36
	li %r6, 60
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 35
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 60
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r5, 21
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 136(%r31)
	mflr %r5
	li %r6, 21
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 140(%r31)
	mflr %r10
	li %r5, 28
	li %r6, 21
	li %r7, 17
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 144(%r31)
	lwz %r0, 144(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	li %r5, 40
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 21
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 112(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 274f
	addi %r8, %r29, 0
276:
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
	bne %cr0, 276b
	b 275f
274:
	rldicl %r8, %r29, 63, 1
277:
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
	bne %cr0, 277b
275:
	mflr %r7
	li %r5, 41
	li %r6, 60
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 36
	li %r6, 41
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 40
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 41
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 42
	li %r6, 37
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 8
	li %r6, 40
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 0
	li %r6, 42
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r11, 2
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
	mflr %r5
	li %r6, 1
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 116(%r31)
	mflr %r10
	li %r5, 43
	li %r6, 40
	li %r7, 3
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 56
	li %r6, 41
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 57
	li %r6, 43
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 55
	li %r6, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r11, 64
278:
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 124(%r31)
	li %r5, 58
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 56
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 124(%r31)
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
	li %r5, 59
	li %r6, 10
	li %r7, 58
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 55
	li %r6, 55
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 56
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 56
	li %r6, 56
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 283f
	addi %r8, %r29, 0
285:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 285b
	b 284f
283:
	rldicl %r8, %r29, 63, 1
286:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 286b
284:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 278b
	mflr %r7
	li %r5, 44
	li %r6, 55
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 56
	li %r6, 42
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 57
	li %r6, 43
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 55
	li %r6, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	li %r11, 64
287:
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 124(%r31)
	li %r5, 58
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 56
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 124(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 288f
	addi %r8, %r29, 0
290:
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
	bne %cr0, 290b
	b 289f
288:
	rldicl %r8, %r29, 63, 1
291:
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
	bne %cr0, 291b
289:
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 58
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 55
	li %r6, 55
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 56
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 56
	li %r6, 56
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 292f
	addi %r8, %r29, 0
294:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 294b
	b 293f
292:
	rldicl %r8, %r29, 63, 1
295:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 295b
293:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 287b
	mflr %r7
	li %r5, 45
	li %r6, 55
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r10
	li %r5, 46
	li %r6, 10
	li %r7, 15
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 45
	li %r6, 45
	li %r7, 46
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r7
	li %r5, 36
	li %r6, 45
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 40
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 45
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 47
	li %r6, 44
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r10
	li %r5, 46
	li %r6, 10
	li %r7, 45
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 47
	li %r6, 47
	li %r7, 46
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 28
	li %r6, 60
	li %r7, 16
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 120(%r31)
	lwz %r0, 120(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 116(%r31)
	and %r0, %r0, %r3
	stw %r0, 148(%r31)
	mflr %r5
	li %r6, 60
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 112(%r31)
	lwz %r0, 112(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	stw %r0, 152(%r31)
	lwz %r0, 148(%r31)
	lwz %r3, 152(%r31)
	xor %r3, %r3, %r0
	lwz %r9, 140(%r31)
	and %r3, %r3, %r9
	xor %r0, %r0, %r3
	stw %r0, 148(%r31)
	li %r5, 29
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 47
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 140(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 296f
	addi %r8, %r29, 0
298:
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
	bne %cr0, 298b
	b 297f
296:
	rldicl %r8, %r29, 63, 1
299:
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
	bne %cr0, 299b
297:
	li %r5, 60
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	mflr %r10
	li %r5, 28
	li %r6, 60
	li %r7, 17
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 116(%r31)
	lwz %r0, 116(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 112(%r31)
	and %r0, %r0, %r3
	stw %r0, 120(%r31)
	li %r5, 48
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 60
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 120(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2100f
	addi %r8, %r29, 0
2102:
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
	bne %cr0, 2102b
	b 2101f
2100:
	rldicl %r8, %r29, 63, 1
2103:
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
	bne %cr0, 2103b
2101:
	mflr %r7
	li %r5, 8
	li %r6, 48
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 0
	li %r6, 21
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	addi %r11, %r29, 0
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
	mflr %r5
	li %r6, 1
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 112(%r31)
	lwz %r0, 120(%r31)
	lwz %r3, 112(%r31)
	and %r0, %r0, %r3
	stw %r0, 116(%r31)
	lwz %r0, 116(%r31)
	lwz %r3, 148(%r31)
	xor %r3, %r3, %r0
	lwz %r9, 136(%r31)
	and %r3, %r3, %r9
	xor %r0, %r0, %r3
	stw %r0, 148(%r31)
	li %r5, 49
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 3
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 29
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 136(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2104f
	addi %r8, %r29, 0
2106:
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
	bne %cr0, 2106b
	b 2105f
2104:
	rldicl %r8, %r29, 63, 1
2107:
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
	bne %cr0, 2107b
2105:
	mflr %r10
	li %r5, 28
	li %r6, 49
	li %r7, 19
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 112(%r31)
	lwz %r0, 112(%r31)
	lwz %r3, 148(%r31)
	and %r0, %r0, %r3
	stw %r0, 152(%r31)
	li %r5, 24
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 112(%r31)
	mflr %r10
	li %r5, 28
	li %r6, 24
	li %r7, 17
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 116(%r31)
	lwz %r0, 116(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 112(%r31)
	and %r0, %r0, %r3
	stw %r0, 120(%r31)
	li %r5, 54
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 17
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 24
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 120(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2108f
	addi %r8, %r29, 0
2110:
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
	bne %cr0, 2110b
	b 2109f
2108:
	rldicl %r8, %r29, 63, 1
2111:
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
	bne %cr0, 2111b
2109:
	mflr %r7
	li %r5, 8
	li %r6, 54
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 0
	li %r6, 25
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicl %r11, %r22, 62, 2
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
	mflr %r5
	li %r6, 1
	li %r7, 15
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 116(%r31)
	mflr %r7
	li %r5, 52
	li %r6, 3
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r5
	li %r6, 26
	li %r7, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 120(%r31)
	li %r5, 29
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 26
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 120(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2112f
	addi %r8, %r29, 0
2114:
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
	bne %cr0, 2114b
	b 2113f
2112:
	rldicl %r8, %r29, 63, 1
2115:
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
	bne %cr0, 2115b
2113:
	mflr %r7
	li %r5, 41
	li %r6, 49
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 36
	li %r6, 41
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 29
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 41
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 50
	li %r6, 37
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r5
	li %r6, 27
	li %r7, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_eq}
	mtlr %r5
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	stw %r6, 120(%r31)
	li %r5, 29
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 27
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 15
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 120(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2116f
	addi %r8, %r29, 0
2118:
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
	bne %cr0, 2118b
	b 2117f
2116:
	rldicl %r8, %r29, 63, 1
2119:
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
	bne %cr0, 2119b
2117:
	mflr %r7
	li %r5, 41
	li %r6, 49
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 36
	li %r6, 41
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 38
	li %r6, 29
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r0
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	std %r0, 0(%r5)
	li %r0, 36
	mulld %r0, %r0, %r30
	add %r31, %r31, %r0
	bl {vg_rsa_key_div}
	li %r0, 36
	mulld %r0, %r0, %r30
	subf %r31, %r0, %r31
	li %r5, 61
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	ld %r0, 0(%r5)
	mtlr %r0
	mflr %r7
	li %r5, 41
	li %r6, 36
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 51
	li %r6, 37
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 56
	li %r6, 24
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 57
	li %r6, 25
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r7
	li %r5, 55
	li %r6, 10
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	rldicr %r11, %r22, 3, 60
2120:
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 124(%r31)
	li %r5, 58
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	li %r6, 10
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	li %r7, 56
	mulld %r7, %r7, %r30
	add %r7, %r7, %r31
	addi %r7, %r7, 160
	lwz %r9, 124(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2121f
	addi %r8, %r29, 0
2123:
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
	bne %cr0, 2123b
	b 2122f
2121:
	rldicl %r8, %r29, 63, 1
2124:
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
	bne %cr0, 2124b
2122:
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 58
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 55
	li %r6, 55
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 59
	li %r6, 10
	li %r7, 56
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	mflr %r10
	li %r5, 56
	li %r6, 56
	li %r7, 59
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	li %r9, 0
	li %r5, 57
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	rldicr %r6, %r29, 2, 61
	add %r6, %r5, %r6
	stw %r9, 0(%r6)
	li %r0, 1
	and %r0, %r29, %r0
	cmpldi %cr0, %r0, 0
	beq %cr0, 2125f
	addi %r8, %r29, 0
2127:
	lwz %r0, 0(%r5)
	lwz %r3, 4(%r5)
	rldicr %r3, %r3, 31, 32
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	stw %r0, 0(%r5)
	addi %r5, %r5, 4
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2127b
	b 2126f
2125:
	rldicl %r8, %r29, 63, 1
2128:
	ld %r0, 0(%r5)
	lwz %r3, 8(%r5)
	rldicr %r3, %r3, 63, 0
	rldicl %r0, %r0, 63, 1
	or %r0, %r0, %r3
	std %r0, 0(%r5)
	addi %r5, %r5, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2128b
2126:
	addi %r11, %r11, -1
	cmpldi %cr0, %r11, 0
	bne %cr0, 2120b
	mflr %r7
	li %r5, 53
	li %r6, 55
	addi %r3, %r11, 0
	addi %r9, %r12, 0
	bl {vg_rsa_key_copy}
	mtlr %r7
	addi %r11, %r3, 0
	addi %r12, %r9, 0
	mflr %r10
	li %r5, 28
	li %r6, 53
	li %r7, 18
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 120(%r31)
	lwz %r0, 120(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 148(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 116(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 112(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	li %r5, 25
	mulld %r5, %r5, %r30
	add %r5, %r5, %r31
	addi %r5, %r5, 160
	lwz %r0, 0(%r5)
	li %r3, 1
	and %r0, %r0, %r3
	stw %r0, 120(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 120(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 136(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	mflr %r10
	li %r5, 28
	li %r6, 21
	li %r7, 20
	addi %r3, %r11, 0
	bl {vg_rsa_key_sub}
	mtlr %r10
	addi %r11, %r3, 0
	stw %r9, 120(%r31)
	lwz %r0, 144(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 120(%r31)
	and %r0, %r0, %r3
	stw %r0, 140(%r31)
	lwz %r0, 156(%r31)
	lwz %r3, 140(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	lwz %r0, 152(%r31)
	li %r3, 1
	xor %r0, %r0, %r3
	lwz %r3, 156(%r31)
	and %r0, %r0, %r3
	stw %r0, 156(%r31)
	addi %r5, %r14, 0
	addi %r8, %r24, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 53
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2129:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2129b
	addi %r5, %r15, 0
	addi %r8, %r24, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 49
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2130:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2130b
	addi %r5, %r16, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 24
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2131:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2131b
	addi %r5, %r17, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 25
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2132:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2132b
	addi %r5, %r18, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 50
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2133:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2133b
	addi %r5, %r19, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 51
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2134:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2134b
	addi %r5, %r20, 0
	addi %r8, %r22, 0
	lwz %r9, 156(%r31)
	li %r0, 0
	subf %r9, %r9, %r0
	li %r6, 52
	mulld %r6, %r6, %r30
	add %r6, %r6, %r31
	addi %r6, %r6, 160
	add %r6, %r6, %r8
	addi %r6, %r6, -1
2135:
	lbz %r0, 0(%r6)
	and %r0, %r0, %r9
	stb %r0, 0(%r5)
	addi %r5, %r5, 1
	addi %r6, %r6, -1
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 2135b
	lwz %r3, 152(%r31)
	rldicr %r3, %r3, 1, 62
	lwz %r0, 156(%r31)
	add %r3, %r3, %r0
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
	blr
