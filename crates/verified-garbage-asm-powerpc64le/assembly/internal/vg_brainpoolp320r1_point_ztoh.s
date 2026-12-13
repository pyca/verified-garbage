// The functions of `src/internal/vg_brainpoolp320r1_point_ztoh.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_point_ztoh:
	mflr %r0
	std %r0, 3472(%r3)
	li %r4, 3152
	li %r5, 3152
	li %r6, 3112
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 3192
	li %r5, 3192
	li %r6, 3232
	bl {vg_brainpoolp320r1_mul_mod_p}
	li %r4, 3232
	li %r5, 3232
	li %r6, 3112
	bl {vg_brainpoolp320r1_mul_mod_p}
	ld %r0, 3472(%r3)
	mtlr %r0
	blr
	.p2align 6
