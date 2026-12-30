// The functions of `src/internal/vg_ec3_inv_mred.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec3_inv_mred:
	ld %r4, 3904(%r3)
	ld %r5, 3968(%r3)
	mulld %r5, %r4, %r5
	ld %r4, 3928(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3936(%r3)
	li %r7, 0
	ld %r4, 3944(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3904(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3904(%r3)
	ld %r4, 3952(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3912(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3912(%r3)
	ld %r4, 3960(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3920(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3920(%r3)
	ld %r4, 3928(%r3)
	addc %r4, %r4, %r7
	std %r4, 3928(%r3)
	ld %r4, 3936(%r3)
	addze %r4, %r4
	std %r4, 3936(%r3)
	blr
