// The functions of `src/internal/vg_brainpoolp384r1_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_inv_mod_p:
	mflr %r0
	std %r0, 2232(%r3)
	ld %r4, 64(%r3)
	std %r4, 3776(%r3)
	ld %r4, 72(%r3)
	std %r4, 3784(%r3)
	ld %r4, 80(%r3)
	std %r4, 3792(%r3)
	ld %r4, 88(%r3)
	std %r4, 3800(%r3)
	ld %r4, 96(%r3)
	std %r4, 3808(%r3)
	ld %r4, 104(%r3)
	std %r4, 3816(%r3)
	ld %r4, 832(%r3)
	std %r4, 936(%r3)
	ld %r4, 840(%r3)
	std %r4, 944(%r3)
	ld %r4, 848(%r3)
	std %r4, 952(%r3)
	ld %r4, 856(%r3)
	std %r4, 960(%r3)
	ld %r4, 864(%r3)
	std %r4, 968(%r3)
	ld %r4, 872(%r3)
	std %r4, 976(%r3)
	lis %r4, -26002
	ori %r4, %r4, 43372
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 60062
	ori %r4, %r4, 51237
	std %r4, 3824(%r3)
	bl {vg_ec6_inv}
	lis %r11, -7704
	ori %r11, %r11, 18479
	stw %r11, 1104(%r3)
	lis %r11, -31642
	ori %r11, %r11, 28430
	stw %r11, 1108(%r3)
	lis %r11, 23548
	ori %r11, %r11, 46076
	stw %r11, 1112(%r3)
	lis %r11, -18511
	ori %r11, %r11, 31673
	stw %r11, 1116(%r3)
	lis %r11, -6949
	ori %r11, %r11, 34171
	stw %r11, 1120(%r3)
	lis %r11, -21206
	ori %r11, %r11, 57822
	stw %r11, 1124(%r3)
	lis %r11, 8843
	ori %r11, %r11, 46451
	stw %r11, 1128(%r3)
	lis %r11, 18084
	ori %r11, %r11, 7959
	stw %r11, 1132(%r3)
	lis %r11, -5042
	ori %r11, %r11, 393
	stw %r11, 1136(%r3)
	lis %r11, -23310
	ori %r11, %r11, 53938
	stw %r11, 1140(%r3)
	lis %r11, -20407
	ori %r11, %r11, 57016
	stw %r11, 1144(%r3)
	lis %r11, 10694
	ori %r11, %r11, 16319
	stw %r11, 1148(%r3)
	li %r4, 1456
	li %r5, 992
	li %r6, 1104
	bl {vg_brainpoolp384r1_mul_mod_p}
	ld %r0, 2232(%r3)
	mtlr %r0
	blr
