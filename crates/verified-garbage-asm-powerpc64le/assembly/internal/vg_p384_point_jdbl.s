// The functions of `src/internal/vg_p384_point_jdbl.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_point_jdbl:
	mflr %r0
	std %r0, 3360(%r3)
	li %r4, 3424
	li %r5, 3072
	li %r6, 3072
	bl {vg_p384_mul_mod_p}
	li %r4, 3472
	li %r5, 2976
	li %r6, 3424
	bl {vg_p384_sub_mod_p}
	li %r4, 3424
	li %r5, 2976
	li %r6, 3424
	bl {vg_p384_add_mod_p}
	li %r4, 3520
	li %r5, 3024
	li %r6, 3024
	bl {vg_p384_mul_mod_p}
	li %r4, 3568
	li %r5, 3024
	li %r6, 3072
	bl {vg_p384_mul_mod_p}
	li %r4, 3472
	li %r5, 3472
	li %r6, 3424
	bl {vg_p384_mul_mod_p}
	li %r4, 3520
	li %r5, 3520
	li %r6, 3520
	bl {vg_p384_add_mod_p}
	li %r4, 3424
	li %r5, 3472
	li %r6, 3472
	bl {vg_p384_add_mod_p}
	li %r4, 3072
	li %r5, 3568
	li %r6, 3568
	bl {vg_p384_add_mod_p}
	li %r4, 3472
	li %r5, 3424
	li %r6, 3472
	bl {vg_p384_add_mod_p}
	li %r4, 3424
	li %r5, 3472
	li %r6, 3472
	bl {vg_p384_mul_mod_p}
	li %r4, 3568
	li %r5, 2976
	li %r6, 3520
	bl {vg_p384_mul_mod_p}
	li %r4, 3568
	li %r5, 3568
	li %r6, 3568
	bl {vg_p384_add_mod_p}
	li %r4, 3424
	li %r5, 3424
	li %r6, 3568
	bl {vg_p384_sub_mod_p}
	li %r4, 3520
	li %r5, 3520
	li %r6, 3520
	bl {vg_p384_mul_mod_p}
	li %r4, 2976
	li %r5, 3424
	li %r6, 3568
	bl {vg_p384_sub_mod_p}
	li %r4, 3568
	li %r5, 3568
	li %r6, 2976
	bl {vg_p384_sub_mod_p}
	li %r4, 3520
	li %r5, 3520
	li %r6, 3520
	bl {vg_p384_add_mod_p}
	li %r4, 3568
	li %r5, 3472
	li %r6, 3568
	bl {vg_p384_mul_mod_p}
	li %r4, 3024
	li %r5, 3568
	li %r6, 3520
	bl {vg_p384_sub_mod_p}
	ld %r0, 3360(%r3)
	mtlr %r0
	blr
