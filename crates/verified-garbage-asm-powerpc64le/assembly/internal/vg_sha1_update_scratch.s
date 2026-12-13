// The functions of `src/internal/vg_sha1_update_scratch.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha1_update_scratch:
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	std %r26, 112(%r7)
	std %r27, 120(%r7)
	std %r28, 128(%r7)
	std %r29, 136(%r7)
	std %r30, 144(%r7)
	std %r31, 152(%r7)
	addi %r26, %r3, 0
	addi %r27, %r7, 0
	addi %r28, %r5, 0
	addi %r29, %r6, 0
	li %r8, 63
	and %r30, %r4, %r8
	cmpldi %cr0, %r29, 0
	beq %cr0, 20f
21:
	li %r9, 0
	cmpldi %cr0, %r30, 0
	beq %cr0, 22f
	li %r10, 64
	subf %r10, %r30, %r10
	rldicl %r8, %r29, 58, 6
	cmpldi %cr0, %r8, 0
	beq %cr0, 24f
	b 25f
24:
	add %r8, %r29, %r30
	rldicl %r8, %r8, 58, 6
	cmpldi %cr0, %r8, 0
	beq %cr0, 26f
	b 27f
26:
	addi %r10, %r29, 0
27:
25:
	subf %r29, %r10, %r29
	rldicl %r12, %r10, 61, 3
	cmpldi %cr0, %r12, 0
	beq %cr0, 28f
29:
	ld %r8, 0(%r28)
	add %r11, %r26, %r30
	std %r8, 20(%r11)
	addi %r28, %r28, 8
	addi %r30, %r30, 8
	addi %r10, %r10, -8
	rldicl %r12, %r10, 61, 3
	cmpldi %cr0, %r12, 0
	bne %cr0, 29b
28:
	cmpldi %cr0, %r10, 0
	beq %cr0, 210f
211:
	lbz %r8, 0(%r28)
	add %r11, %r26, %r30
	stb %r8, 20(%r11)
	addi %r28, %r28, 1
	addi %r30, %r30, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 211b
210:
	addi %r8, %r30, -64
	cmpldi %cr0, %r8, 0
	beq %cr0, 212f
	b 213f
212:
	addi %r4, %r26, 20
	li %r30, 0
	li %r9, 1
213:
	b 23f
22:
	rldicl %r8, %r29, 58, 6
	cmpldi %cr0, %r8, 0
	beq %cr0, 214f
	addi %r4, %r28, 0
	rldicl %r9, %r29, 58, 6
	rldicr %r8, %r9, 6, 57
	add %r28, %r28, %r8
	subf %r29, %r8, %r29
	b 215f
214:
	li %r10, 64
	subf %r10, %r30, %r10
	rldicl %r8, %r29, 58, 6
	cmpldi %cr0, %r8, 0
	beq %cr0, 216f
	b 217f
216:
	add %r8, %r29, %r30
	rldicl %r8, %r8, 58, 6
	cmpldi %cr0, %r8, 0
	beq %cr0, 218f
	b 219f
218:
	addi %r10, %r29, 0
219:
217:
	subf %r29, %r10, %r29
	rldicl %r12, %r10, 61, 3
	cmpldi %cr0, %r12, 0
	beq %cr0, 220f
221:
	ld %r8, 0(%r28)
	add %r11, %r26, %r30
	std %r8, 20(%r11)
	addi %r28, %r28, 8
	addi %r30, %r30, 8
	addi %r10, %r10, -8
	rldicl %r12, %r10, 61, 3
	cmpldi %cr0, %r12, 0
	bne %cr0, 221b
220:
	cmpldi %cr0, %r10, 0
	beq %cr0, 222f
223:
	lbz %r8, 0(%r28)
	add %r11, %r26, %r30
	stb %r8, 20(%r11)
	addi %r28, %r28, 1
	addi %r30, %r30, 1
	addi %r10, %r10, -1
	cmpldi %cr0, %r10, 0
	bne %cr0, 223b
222:
	addi %r8, %r30, -64
	cmpldi %cr0, %r8, 0
	beq %cr0, 224f
	b 225f
224:
	addi %r4, %r26, 20
	li %r30, 0
	li %r9, 1
225:
215:
23:
	cmpldi %cr0, %r9, 0
	beq %cr0, 226f
	addi %r3, %r26, 0
	addi %r5, %r9, 0
	addi %r6, %r27, 0
	bl {vg_sha1_compress}
226:
	cmpldi %cr0, %r29, 0
	bne %cr0, 21b
20:
	ld %r26, 112(%r27)
	ld %r28, 128(%r27)
	ld %r29, 136(%r27)
	ld %r30, 144(%r27)
	ld %r31, 152(%r27)
	ld %r27, 120(%r27)
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	blr
	.p2align 6
