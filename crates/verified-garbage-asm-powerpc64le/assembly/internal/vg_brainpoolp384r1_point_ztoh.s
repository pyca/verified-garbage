// The functions of `src/internal/vg_brainpoolp384r1_point_ztoh.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_point_ztoh:
	mflr %r0
	std %r0, 3360(%r3)
	li %r4, 2976
	li %r5, 2976
	li %r6, 2928
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 3024
	li %r5, 3024
	li %r6, 3072
	bl {vg_brainpoolp384r1_mul_mod_p}
	li %r4, 3072
	li %r5, 3072
	li %r6, 2928
	bl {vg_brainpoolp384r1_mul_mod_p}
	ld %r0, 3360(%r3)
	mtlr %r0
	blr
	.p2align 6
