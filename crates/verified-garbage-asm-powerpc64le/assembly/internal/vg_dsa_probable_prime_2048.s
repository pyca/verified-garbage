// The functions of `src/internal/vg_dsa_probable_prime_2048.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_2048:
	mflr %r0
	std %r0, 8424(%r3)
	li %r8, 32
	li %r9, 256
	li %r10, 1088
	bl {vg_dsa_probable_prime}
	ld %r0, 8424(%r9)
	mtlr %r0
	blr
