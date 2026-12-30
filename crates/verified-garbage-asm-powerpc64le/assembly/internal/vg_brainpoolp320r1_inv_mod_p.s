// The functions of `src/internal/vg_brainpoolp320r1_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_inv_mod_p:
	mflr %r0
	std %r0, 1872(%r3)
	ld %r4, 64(%r3)
	std %r4, 3832(%r3)
	ld %r4, 72(%r3)
	std %r4, 3840(%r3)
	ld %r4, 80(%r3)
	std %r4, 3848(%r3)
	ld %r4, 88(%r3)
	std %r4, 3856(%r3)
	ld %r4, 96(%r3)
	std %r4, 3864(%r3)
	ld %r4, 704(%r3)
	std %r4, 792(%r3)
	ld %r4, 712(%r3)
	std %r4, 800(%r3)
	ld %r4, 720(%r3)
	std %r4, 808(%r3)
	ld %r4, 728(%r3)
	std %r4, 816(%r3)
	ld %r4, 736(%r3)
	std %r4, 824(%r3)
	lis %r4, 15646
	ori %r4, %r4, 39842
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 10890
	ori %r4, %r4, 40553
	std %r4, 3872(%r3)
	bl {vg_ec5_inv}
	lis %r11, 22179
	ori %r11, %r11, 35697
	stw %r11, 936(%r3)
	lis %r11, 17888
	ori %r11, %r11, 31648
	stw %r11, 940(%r3)
	lis %r11, 12715
	ori %r11, %r11, 30438
	stw %r11, 944(%r3)
	lis %r11, 14346
	ori %r11, %r11, 6361
	stw %r11, 948(%r3)
	lis %r11, -26985
	ori %r11, %r11, 12741
	stw %r11, 952(%r3)
	lis %r11, 76
	ori %r11, %r11, 41377
	stw %r11, 956(%r3)
	lis %r11, 23811
	ori %r11, %r11, 44360
	stw %r11, 960(%r3)
	lis %r11, -28442
	ori %r11, %r11, 25275
	stw %r11, 964(%r3)
	lis %r11, 12368
	ori %r11, %r11, 20185
	stw %r11, 968(%r3)
	lis %r11, -25350
	ori %r11, %r11, 23770
	stw %r11, 972(%r3)
	li %r4, 1224
	li %r5, 840
	li %r6, 936
	bl {vg_brainpoolp320r1_mul_mod_p}
	ld %r0, 1872(%r3)
	mtlr %r0
	blr
