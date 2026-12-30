// The functions of `src/internal/vg_p384_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_inv_mod_n:
	mflr %r0
	std %r0, 2232(%r3)
	ld %r4, 112(%r3)
	std %r4, 3776(%r3)
	ld %r4, 120(%r3)
	std %r4, 3784(%r3)
	ld %r4, 128(%r3)
	std %r4, 3792(%r3)
	ld %r4, 136(%r3)
	std %r4, 3800(%r3)
	ld %r4, 144(%r3)
	std %r4, 3808(%r3)
	ld %r4, 152(%r3)
	std %r4, 3816(%r3)
	ld %r4, 1840(%r3)
	std %r4, 936(%r3)
	ld %r4, 1848(%r3)
	std %r4, 944(%r3)
	ld %r4, 1856(%r3)
	std %r4, 952(%r3)
	ld %r4, 1864(%r3)
	std %r4, 960(%r3)
	ld %r4, 1872(%r3)
	std %r4, 968(%r3)
	ld %r4, 1880(%r3)
	std %r4, 976(%r3)
	lis %r4, 28372
	ori %r4, %r4, 24713
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 59535
	ori %r4, %r4, 56389
	std %r4, 3824(%r3)
	bl {vg_ec6_inv}
	lis %r11, 24654
	ori %r11, %r11, 45068
	stw %r11, 1104(%r3)
	lis %r11, -7258
	ori %r11, %r11, 30999
	stw %r11, 1108(%r3)
	lis %r11, 10491
	ori %r11, %r11, 36727
	stw %r11, 1112(%r3)
	lis %r11, 8275
	ori %r11, %r11, 30714
	stw %r11, 1116(%r3)
	lis %r11, 30989
	ori %r11, %r11, 7260
	stw %r11, 1120(%r3)
	lis %r11, -13529
	ori %r11, %r11, 43698
	stw %r11, 1124(%r3)
	lis %r11, -1639
	ori %r11, %r11, 7822
	stw %r11, 1128(%r3)
	lis %r11, 25525
	ori %r11, %r11, 24039
	stw %r11, 1132(%r3)
	lis %r11, 7899
	ori %r11, %r11, 18667
	stw %r11, 1136(%r3)
	lis %r11, -18981
	ori %r11, %r11, 54260
	stw %r11, 1140(%r3)
	lis %r11, 31058
	ori %r11, %r11, 9751
	stw %r11, 1144(%r3)
	lis %r11, 24941
	ori %r11, %r11, 2070
	stw %r11, 1148(%r3)
	li %r4, 1456
	li %r5, 992
	li %r6, 1104
	bl {vg_p384_mul_mod_n}
	ld %r0, 2232(%r3)
	mtlr %r0
	blr
