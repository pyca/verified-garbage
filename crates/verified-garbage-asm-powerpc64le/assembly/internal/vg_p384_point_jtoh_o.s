// The functions of `src/internal/vg_p384_point_jtoh_o.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_point_jtoh_o:
	mflr %r0
	std %r0, 3360(%r3)
	li %r4, 3424
	li %r5, 2928
	li %r6, 2928
	bl {vg_p384_mul_mod_p}
	li %r4, 2832
	li %r5, 2832
	li %r6, 2928
	bl {vg_p384_mul_mod_p}
	li %r4, 2928
	li %r5, 3424
	li %r6, 2928
	bl {vg_p384_mul_mod_p}
	ld %r0, 3360(%r3)
	mtlr %r0
	blr
