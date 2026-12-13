// The functions of `src/internal/vg_mlkem_sample_ntt.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_sample_ntt:
	mflr %r0
	std %r29, 1680(%r5)
	std %r30, 1688(%r5)
	std %r31, 1696(%r5)
	std %r0, 1704(%r5)
	addi %r29, %r3, 0
	addi %r30, %r4, 0
	addi %r31, %r5, 0
	li %r0, 0
	std %r0, 0(%r31)
	std %r0, 8(%r31)
	std %r0, 16(%r31)
	std %r0, 24(%r31)
	std %r0, 32(%r31)
	std %r0, 40(%r31)
	std %r0, 48(%r31)
	std %r0, 56(%r31)
	std %r0, 64(%r31)
	std %r0, 72(%r31)
	std %r0, 80(%r31)
	std %r0, 88(%r31)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	std %r0, 112(%r31)
	std %r0, 120(%r31)
	std %r0, 128(%r31)
	std %r0, 136(%r31)
	std %r0, 144(%r31)
	std %r0, 152(%r31)
	std %r0, 160(%r31)
	std %r0, 168(%r31)
	std %r0, 176(%r31)
	std %r0, 184(%r31)
	std %r0, 192(%r31)
	addi %r3, %r31, 0
	li %r4, 168
	li %r5, 0
	addi %r6, %r29, 0
	li %r7, 34
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 168
	li %r6, 31
	addi %r7, %r31, 200
	bl {vg_keccak_pad_scratch}
	addi %r3, %r31, 0
	li %r4, 168
	li %r5, 0
	addi %r6, %r31, 840
	li %r7, 504
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 840
	addi %r4, %r30, 0
	li %r6, 168
	addi %r0, %r30, 1012
	li %r8, 4095
20:
	ld %r7, 0(%r3)
	and %r10, %r7, %r8
	rldicl %r11, %r7, 52, 12
	and %r11, %r11, %r8
	addi %r12, %r10, -3329
	rldicl %r12, %r12, 1, 63
	stw %r10, 0(%r4)
	rldicr %r12, %r12, 2, 61
	add %r4, %r4, %r12
	addi %r12, %r11, -3329
	rldicl %r12, %r12, 1, 63
	stw %r11, 0(%r4)
	rldicr %r12, %r12, 2, 61
	add %r4, %r4, %r12
	rldicl %r10, %r7, 40, 24
	and %r10, %r10, %r8
	rldicl %r11, %r7, 28, 36
	and %r11, %r11, %r8
	addi %r12, %r10, -3329
	rldicl %r12, %r12, 1, 63
	stw %r10, 0(%r4)
	rldicr %r12, %r12, 2, 61
	add %r4, %r4, %r12
	addi %r12, %r11, -3329
	rldicl %r12, %r12, 1, 63
	stw %r11, 0(%r4)
	rldicr %r12, %r12, 2, 61
	add %r4, %r4, %r12
	addi %r3, %r3, 6
	addi %r6, %r6, -2
	subf %r12, %r0, %r4
	addi %r7, %r6, -3
	andc %r12, %r12, %r7
	rldicl %r12, %r12, 1, 63
	cmpldi %cr0, %r12, 0
	bne %cr0, 20b
	subf %r5, %r30, %r4
	rldicl %r5, %r5, 62, 2
21:
	lbz %r7, 0(%r3)
	lbz %r8, 1(%r3)
	lbz %r9, 2(%r3)
	rldicr %r10, %r8, 60, 3
	rldicl %r10, %r10, 12, 52
	add %r10, %r7, %r10
	rldicl %r11, %r8, 60, 4
	rldicr %r12, %r9, 4, 59
	add %r11, %r11, %r12
	addi %r12, %r10, -3329
	rldicl %r12, %r12, 1, 63
	addi %r7, %r5, -256
	rldicl %r7, %r7, 1, 63
	and %r12, %r12, %r7
	cmpldi %cr0, %r12, 0
	beq %cr0, 22f
	stw %r10, 0(%r4)
	addi %r4, %r4, 4
	addi %r5, %r5, 1
22:
	addi %r12, %r11, -3329
	rldicl %r12, %r12, 1, 63
	addi %r7, %r5, -256
	rldicl %r7, %r7, 1, 63
	and %r12, %r12, %r7
	cmpldi %cr0, %r12, 0
	beq %cr0, 23f
	stw %r11, 0(%r4)
	addi %r4, %r4, 4
	addi %r5, %r5, 1
23:
	addi %r3, %r3, 3
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 21b
	rldicl %r0, %r5, 56, 8
	cmpldi %cr0, %r0, 0
	beq %cr0, 24f
	b 25f
24:
	li %r0, 0
	std %r0, 0(%r31)
	std %r0, 8(%r31)
	std %r0, 16(%r31)
	std %r0, 24(%r31)
	std %r0, 32(%r31)
	std %r0, 40(%r31)
	std %r0, 48(%r31)
	std %r0, 56(%r31)
	std %r0, 64(%r31)
	std %r0, 72(%r31)
	std %r0, 80(%r31)
	std %r0, 88(%r31)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	std %r0, 112(%r31)
	std %r0, 120(%r31)
	std %r0, 128(%r31)
	std %r0, 136(%r31)
	std %r0, 144(%r31)
	std %r0, 152(%r31)
	std %r0, 160(%r31)
	std %r0, 168(%r31)
	std %r0, 176(%r31)
	std %r0, 184(%r31)
	std %r0, 192(%r31)
	addi %r3, %r31, 0
	li %r4, 168
	li %r5, 0
	addi %r6, %r29, 0
	li %r7, 34
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 168
	li %r6, 31
	addi %r7, %r31, 200
	bl {vg_keccak_pad_scratch}
	addi %r3, %r31, 0
	li %r4, 168
	li %r5, 0
	addi %r6, %r31, 840
	li %r7, 840
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 840
	addi %r4, %r30, 0
	li %r6, 280
	addi %r0, %r30, 1012
	li %r8, 4095
26:
	ld %r7, 0(%r3)
	and %r10, %r7, %r8
	rldicl %r11, %r7, 52, 12
	and %r11, %r11, %r8
	addi %r12, %r10, -3329
	rldicl %r12, %r12, 1, 63
	stw %r10, 0(%r4)
	rldicr %r12, %r12, 2, 61
	add %r4, %r4, %r12
	addi %r12, %r11, -3329
	rldicl %r12, %r12, 1, 63
	stw %r11, 0(%r4)
	rldicr %r12, %r12, 2, 61
	add %r4, %r4, %r12
	rldicl %r10, %r7, 40, 24
	and %r10, %r10, %r8
	rldicl %r11, %r7, 28, 36
	and %r11, %r11, %r8
	addi %r12, %r10, -3329
	rldicl %r12, %r12, 1, 63
	stw %r10, 0(%r4)
	rldicr %r12, %r12, 2, 61
	add %r4, %r4, %r12
	addi %r12, %r11, -3329
	rldicl %r12, %r12, 1, 63
	stw %r11, 0(%r4)
	rldicr %r12, %r12, 2, 61
	add %r4, %r4, %r12
	addi %r3, %r3, 6
	addi %r6, %r6, -2
	subf %r12, %r0, %r4
	addi %r7, %r6, -3
	andc %r12, %r12, %r7
	rldicl %r12, %r12, 1, 63
	cmpldi %cr0, %r12, 0
	bne %cr0, 26b
	subf %r5, %r30, %r4
	rldicl %r5, %r5, 62, 2
27:
	lbz %r7, 0(%r3)
	lbz %r8, 1(%r3)
	lbz %r9, 2(%r3)
	rldicr %r10, %r8, 60, 3
	rldicl %r10, %r10, 12, 52
	add %r10, %r7, %r10
	rldicl %r11, %r8, 60, 4
	rldicr %r12, %r9, 4, 59
	add %r11, %r11, %r12
	addi %r12, %r10, -3329
	rldicl %r12, %r12, 1, 63
	addi %r7, %r5, -256
	rldicl %r7, %r7, 1, 63
	and %r12, %r12, %r7
	cmpldi %cr0, %r12, 0
	beq %cr0, 28f
	stw %r10, 0(%r4)
	addi %r4, %r4, 4
	addi %r5, %r5, 1
28:
	addi %r12, %r11, -3329
	rldicl %r12, %r12, 1, 63
	addi %r7, %r5, -256
	rldicl %r7, %r7, 1, 63
	and %r12, %r12, %r7
	cmpldi %cr0, %r12, 0
	beq %cr0, 29f
	stw %r11, 0(%r4)
	addi %r4, %r4, 4
	addi %r5, %r5, 1
29:
	addi %r3, %r3, 3
	addi %r6, %r6, -1
	cmpldi %cr0, %r6, 0
	bne %cr0, 27b
25:
	rldicl %r3, %r5, 56, 8
	ld %r0, 1704(%r31)
	mtlr %r0
	ld %r29, 1680(%r31)
	ld %r30, 1688(%r31)
	ld %r31, 1696(%r31)
	blr
	.p2align 6
