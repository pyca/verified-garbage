// The functions of `src/internal/vg_p224_point_jmadd_o.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_point_jmadd_o:
	mflr %r0
	std %r0, 3584(%r3)
	li %r4, 3648
	li %r5, 3296
	li %r6, 3296
	bl {vg_p224_mul_mod_p}
	li %r4, 3744
	li %r5, 3424
	li %r6, 3648
	bl {vg_p224_mul_mod_p}
	li %r4, 3808
	li %r5, 3456
	li %r6, 3296
	bl {vg_p224_mul_mod_p}
	li %r4, 3808
	li %r5, 3808
	li %r6, 3648
	bl {vg_p224_mul_mod_p}
	li %r4, 3744
	li %r5, 3744
	li %r6, 3232
	bl {vg_p224_sub_mod_p}
	li %r4, 3808
	li %r5, 3808
	li %r6, 3264
	bl {vg_p224_sub_mod_p}
	li %r4, 3648
	li %r5, 3744
	li %r6, 3744
	bl {vg_p224_mul_mod_p}
	li %r4, 3680
	li %r5, 3648
	li %r6, 3744
	bl {vg_p224_mul_mod_p}
	li %r4, 3712
	li %r5, 3232
	li %r6, 3648
	bl {vg_p224_mul_mod_p}
	li %r4, 3776
	li %r5, 3264
	li %r6, 3680
	bl {vg_p224_mul_mod_p}
	li %r4, 3296
	li %r5, 3296
	li %r6, 3744
	bl {vg_p224_mul_mod_p}
	li %r4, 3232
	li %r5, 3808
	li %r6, 3808
	bl {vg_p224_mul_mod_p}
	li %r4, 3232
	li %r5, 3232
	li %r6, 3680
	bl {vg_p224_sub_mod_p}
	li %r4, 3232
	li %r5, 3232
	li %r6, 3712
	bl {vg_p224_sub_mod_p}
	li %r4, 3232
	li %r5, 3232
	li %r6, 3712
	bl {vg_p224_sub_mod_p}
	li %r4, 3264
	li %r5, 3712
	li %r6, 3232
	bl {vg_p224_sub_mod_p}
	li %r4, 3264
	li %r5, 3808
	li %r6, 3264
	bl {vg_p224_mul_mod_p}
	li %r4, 3264
	li %r5, 3264
	li %r6, 3776
	bl {vg_p224_sub_mod_p}
	ld %r0, 3584(%r3)
	mtlr %r0
	blr
