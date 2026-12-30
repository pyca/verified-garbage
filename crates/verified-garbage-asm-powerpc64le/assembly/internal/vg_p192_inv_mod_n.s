// The functions of `src/internal/vg_p192_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_inv_mod_n:
	mflr %r0
	std %r0, 1152(%r3)
	ld %r4, 88(%r3)
	std %r4, 3944(%r3)
	ld %r4, 96(%r3)
	std %r4, 3952(%r3)
	ld %r4, 104(%r3)
	std %r4, 3960(%r3)
	ld %r4, 952(%r3)
	std %r4, 504(%r3)
	ld %r4, 960(%r3)
	std %r4, 512(%r3)
	ld %r4, 968(%r3)
	std %r4, 520(%r3)
	lis %r4, -30682
	ori %r4, %r4, 29191
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 3547
	ori %r4, %r4, 53039
	std %r4, 3968(%r3)
	bl {vg_ec3_inv}
	lis %r11, -19897
	ori %r11, %r11, 30414
	stw %r11, 600(%r3)
	lis %r11, -19167
	ori %r11, %r11, 44559
	stw %r11, 604(%r3)
	lis %r11, 14665
	ori %r11, %r11, 61150
	stw %r11, 608(%r3)
	lis %r11, -17897
	ori %r11, %r11, 63363
	stw %r11, 612(%r3)
	lis %r11, -5262
	ori %r11, %r11, 52349
	stw %r11, 616(%r3)
	lis %r11, 1804
	ori %r11, %r11, 58032
	stw %r11, 620(%r3)
	li %r4, 760
	li %r5, 536
	li %r6, 600
	bl {vg_p192_mul_mod_n}
	ld %r0, 1152(%r3)
	mtlr %r0
	blr
