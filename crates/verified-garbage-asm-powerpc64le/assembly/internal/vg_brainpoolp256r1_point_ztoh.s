// The functions of `src/internal/vg_brainpoolp256r1_point_ztoh.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_point_ztoh:
	mflr %r0
	std %r0, 3584(%r3)
	li %r4, 3328
	li %r5, 3328
	li %r6, 3296
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3360
	li %r5, 3360
	li %r6, 3392
	bl {vg_brainpoolp256r1_mul_mod_p}
	li %r4, 3392
	li %r5, 3392
	li %r6, 3296
	bl {vg_brainpoolp256r1_mul_mod_p}
	ld %r0, 3584(%r3)
	mtlr %r0
	blr
	.p2align 6
