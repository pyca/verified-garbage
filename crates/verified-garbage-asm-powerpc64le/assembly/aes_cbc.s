// The functions of `src/aes_cbc.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_cbc_encrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 40
	std %r31, 0(%r12)
	or %r31, %r8, %r8
	bl {vg_aes_cbc_encrypt_unwiped}
	or %r11, %r3, %r3
	or %r3, %r31, %r31
	li %r4, 0
	oris %r4, %r4, 0
	ori %r4, %r4, 2176
	or %r31, %r11, %r11
	bl {vg_zeroize}
	or %r3, %r31, %r31
	addi %r12, %r1, 40
	ld %r31, 0(%r12)
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	mflr %r4
	stdu %r1, -96(%r1)
	li %r5, 64
	bl {vg_clear_all}
	addi %r1, %r1, 96
	mtlr %r4
	li %r4, 0
	li %r3, 0
	addi %r1, %r1, 32
	blr

vg_aes_cbc_decrypt:
	mflr %r0
	std %r0, 16(%r1)
	stdu %r1, -32(%r1)
	mflr %r0
	stdu %r1, -48(%r1)
	std %r0, 32(%r1)
	addi %r12, %r1, 40
	std %r31, 0(%r12)
	or %r31, %r8, %r8
	bl {vg_aes_cbc_decrypt_unwiped}
	or %r11, %r3, %r3
	or %r3, %r31, %r31
	li %r4, 0
	oris %r4, %r4, 0
	ori %r4, %r4, 2176
	or %r31, %r11, %r11
	bl {vg_zeroize}
	or %r3, %r31, %r31
	addi %r12, %r1, 40
	ld %r31, 0(%r12)
	ld %r0, 32(%r1)
	addi %r1, %r1, 48
	mtlr %r0
	mflr %r4
	stdu %r1, -96(%r1)
	li %r5, 64
	bl {vg_clear_all}
	addi %r1, %r1, 96
	mtlr %r4
	li %r4, 0
	li %r3, 0
	addi %r1, %r1, 32
	blr
