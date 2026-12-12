// The functions of `src/internal/vg_brainpoolp256r1_point_jdbla.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_point_jdbla:
	mflr %r0
	std %r0, 3584(%r3)
	li %r4, 3648
	li %r5, 3328
	li %r6, 3328
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3680
	li %r5, 3360
	li %r6, 3360
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3712
	li %r5, 3392
	li %r6, 3392
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3712
	li %r5, 3712
	li %r6, 3712
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3712
	li %r5, 3520
	li %r6, 3712
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3744
	li %r5, 3648
	li %r6, 3648
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3648
	li %r5, 3744
	li %r6, 3648
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3648
	li %r5, 3648
	li %r6, 3712
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3744
	li %r5, 3328
	li %r6, 3680
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3744
	li %r5, 3744
	li %r6, 3744
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3744
	li %r5, 3744
	li %r6, 3744
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3392
	li %r5, 3360
	li %r6, 3392
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3392
	li %r5, 3392
	li %r6, 3392
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3776
	li %r5, 3680
	li %r6, 3680
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3776
	li %r5, 3776
	li %r6, 3776
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3776
	li %r5, 3776
	li %r6, 3776
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3776
	li %r5, 3776
	li %r6, 3776
	bl {vg_brainpoolp256r1_add_mod_p}
	li %r4, 3328
	li %r5, 3648
	li %r6, 3648
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3328
	li %r5, 3328
	li %r6, 3744
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 3328
	li %r5, 3328
	li %r6, 3744
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 3808
	li %r5, 3744
	li %r6, 3328
	bl {vg_brainpoolp256r1_sub_mod_p}
	li %r4, 3360
	li %r5, 3648
	li %r6, 3808
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3360
	li %r5, 3360
	li %r6, 3776
	bl {vg_brainpoolp256r1_sub_mod_p}
	ld %r0, 3584(%r3)
	mtlr %r0
	blr
