// The functions of `src/internal/vg_brainpoolp320r1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_inv_mod_n:
	mflr %r0
	std %r0, 1872(%r3)
	ld %r4, 104(%r3)
	std %r4, 3832(%r3)
	ld %r4, 112(%r3)
	std %r4, 3840(%r3)
	ld %r4, 120(%r3)
	std %r4, 3848(%r3)
	ld %r4, 128(%r3)
	std %r4, 3856(%r3)
	ld %r4, 136(%r3)
	std %r4, 3864(%r3)
	ld %r4, 1544(%r3)
	std %r4, 792(%r3)
	ld %r4, 1552(%r3)
	std %r4, 800(%r3)
	ld %r4, 1560(%r3)
	std %r4, 808(%r3)
	ld %r4, 1568(%r3)
	std %r4, 816(%r3)
	ld %r4, 1576(%r3)
	std %r4, 824(%r3)
	lis %r4, 27970
	ori %r4, %r4, 58677
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 64610
	ori %r4, %r4, 16911
	std %r4, 3872(%r3)
	bl {vg_ec5_inv}
	lis %r11, 18527
	ori %r11, %r11, 2236
	stw %r11, 936(%r3)
	lis %r11, 10135
	ori %r11, %r11, 44025
	stw %r11, 940(%r3)
	lis %r11, -16330
	ori %r11, %r11, 15092
	stw %r11, 944(%r3)
	lis %r11, -7634
	ori %r11, %r11, 13331
	stw %r11, 948(%r3)
	lis %r11, 16146
	ori %r11, %r11, 10057
	stw %r11, 952(%r3)
	lis %r11, 12976
	ori %r11, %r11, 63943
	stw %r11, 956(%r3)
	lis %r11, -15528
	ori %r11, %r11, 17404
	stw %r11, 960(%r3)
	lis %r11, 31
	ori %r11, %r11, 25737
	stw %r11, 964(%r3)
	lis %r11, -20464
	ori %r11, %r11, 23863
	stw %r11, 968(%r3)
	lis %r11, -22283
	ori %r11, %r11, 39942
	stw %r11, 972(%r3)
	li %r4, 1224
	li %r5, 840
	li %r6, 936
	bl {vg_brainpoolp320r1_mul_mod_n}
	ld %r0, 1872(%r3)
	mtlr %r0
	blr
