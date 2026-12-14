// The functions of `src/internal/vg_dsa_probable_prime_3072.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_3072:
	mflr %r0
	std %r0, 12008(%r3)
	li %r8, 48
	li %r9, 384
	li %r10, 1152
	bl {vg_dsa_probable_prime}
	ld %r0, 12008(%r9)
	mtlr %r0
	blr
