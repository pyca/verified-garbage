// The functions of `src/internal/vg_slhdsa_shake_xmss_256s.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmss_256s:
	mflr %r0
	std %r0, 1184(%r3)
	std %r19, 1152(%r3)
	std %r20, 1160(%r3)
	std %r21, 1168(%r3)
	std %r22, 1176(%r3)
	addi %r19, %r3, 0
	addi %r20, %r4, 0
	addi %r21, %r5, 0
	li %r12, 0
	li %r11, 15
	li %r8, 0
20:
	add %r7, %r19, %r8
	lbz %r9, 1984(%r7)
	add %r7, %r7, %r8
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1856(%r7)
	stb %r9, 1857(%r7)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	addi %r8, %r8, 1
	addi %r10, %r8, -32
	cmpldi %cr0, %r10, 0
	bne %cr0, 20b
	li %r8, 960
	subf %r8, %r12, %r8
	rldicl %r10, %r8, 56, 8
	and %r10, %r10, %r11
	stb %r10, 1920(%r19)
	rldicl %r10, %r8, 60, 4
	and %r10, %r10, %r11
	stb %r10, 1921(%r19)
	and %r10, %r8, %r11
	stb %r10, 1922(%r19)
	li %r22, 0
21:
	addi %r3, %r19, 0
	addi %r4, %r22, 0
	addi %r5, %r20, 0
	addi %r6, %r21, 0
	bl {vg_slhdsa_shake_wots4_n32}
	addi %r22, %r22, 4
	addi %r9, %r22, -256
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
	addi %r10, %r21, 2144
	li %r7, 0
	li %r8, 32
	addi %r9, %r10, 0
22:
	std %r7, 0(%r9)
	addi %r9, %r9, 8
	addi %r8, %r8, -1
	cmpldi %cr0, %r8, 0
	bne %cr0, 22b
	li %r9, 0
	std %r9, 1496(%r19)
	li %r9, 0
	std %r9, 1504(%r19)
	li %r9, 2
	std %r9, 1512(%r19)
	li %r9, 0
	std %r9, 1520(%r19)
	addi %r3, %r19, 0
	addi %r4, %r19, 12560
	li %r5, 256
	li %r6, 0
	addi %r7, %r10, 0
	addi %r8, %r20, 0
	bl {vg_slhdsa_shake_levels_n32}
	ld %r7, 12560(%r19)
	std %r7, 1984(%r19)
	ld %r7, 12568(%r19)
	std %r7, 1992(%r19)
	ld %r7, 12576(%r19)
	std %r7, 2000(%r19)
	ld %r7, 12584(%r19)
	std %r7, 2008(%r19)
	ld %r0, 1184(%r19)
	mtlr %r0
	ld %r20, 1160(%r19)
	ld %r21, 1168(%r19)
	ld %r22, 1176(%r19)
	ld %r19, 1152(%r19)
	blr
