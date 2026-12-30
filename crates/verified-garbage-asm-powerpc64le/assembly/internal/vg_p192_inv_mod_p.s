// The functions of `src/internal/vg_p192_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_inv_mod_p:
	mflr %r0
	std %r0, 1152(%r3)
	ld %r4, 64(%r3)
	std %r4, 3944(%r3)
	ld %r4, 72(%r3)
	std %r4, 3952(%r3)
	ld %r4, 80(%r3)
	std %r4, 3960(%r3)
	ld %r4, 448(%r3)
	std %r4, 504(%r3)
	ld %r4, 456(%r3)
	std %r4, 512(%r3)
	ld %r4, 464(%r3)
	std %r4, 520(%r3)
	lis %r4, 0
	ori %r4, %r4, 0
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 0
	ori %r4, %r4, 1
	std %r4, 3968(%r3)
	bl {vg_ec3_inv}
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 600(%r3)
	lis %r11, 0
	ori %r11, %r11, 512
	stw %r11, 604(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 608(%r3)
	lis %r11, 0
	ori %r11, %r11, 1024
	stw %r11, 612(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 616(%r3)
	lis %r11, 0
	ori %r11, %r11, 768
	stw %r11, 620(%r3)
	li %r4, 760
	li %r5, 536
	li %r6, 600
	bl {vg_p192_mul_mod_p}
	ld %r0, 1152(%r3)
	mtlr %r0
	blr
