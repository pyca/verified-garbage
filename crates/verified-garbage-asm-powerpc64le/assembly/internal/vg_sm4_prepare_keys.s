// The functions of `src/internal/vg_sm4_prepare_keys.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_prepare_keys:
	cmpldi %cr0, %r4, 0
	beq %cr0, 20f
	ld %r9, 120(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 256(%r5)
	ld %r9, 112(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 264(%r5)
	ld %r9, 104(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 272(%r5)
	ld %r9, 96(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 280(%r5)
	ld %r9, 88(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 288(%r5)
	ld %r9, 80(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 296(%r5)
	ld %r9, 72(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 304(%r5)
	ld %r9, 64(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 312(%r5)
	ld %r9, 56(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 320(%r5)
	ld %r9, 48(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 328(%r5)
	ld %r9, 40(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 336(%r5)
	ld %r9, 32(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 344(%r5)
	ld %r9, 24(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 352(%r5)
	ld %r9, 16(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 360(%r5)
	ld %r9, 8(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 368(%r5)
	ld %r9, 0(%r3)
	rldicl %r9, %r9, 32, 0
	std %r9, 376(%r5)
	b 21f
20:
	ld %r9, 0(%r3)
	std %r9, 256(%r5)
	ld %r9, 8(%r3)
	std %r9, 264(%r5)
	ld %r9, 16(%r3)
	std %r9, 272(%r5)
	ld %r9, 24(%r3)
	std %r9, 280(%r5)
	ld %r9, 32(%r3)
	std %r9, 288(%r5)
	ld %r9, 40(%r3)
	std %r9, 296(%r5)
	ld %r9, 48(%r3)
	std %r9, 304(%r5)
	ld %r9, 56(%r3)
	std %r9, 312(%r5)
	ld %r9, 64(%r3)
	std %r9, 320(%r5)
	ld %r9, 72(%r3)
	std %r9, 328(%r5)
	ld %r9, 80(%r3)
	std %r9, 336(%r5)
	ld %r9, 88(%r3)
	std %r9, 344(%r5)
	ld %r9, 96(%r3)
	std %r9, 352(%r5)
	ld %r9, 104(%r3)
	std %r9, 360(%r5)
	ld %r9, 112(%r3)
	std %r9, 368(%r5)
	ld %r9, 120(%r3)
	std %r9, 376(%r5)
21:
	blr
