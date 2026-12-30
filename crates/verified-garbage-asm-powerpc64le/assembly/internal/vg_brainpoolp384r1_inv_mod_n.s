// The functions of `src/internal/vg_brainpoolp384r1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_inv_mod_n:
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
	lis %r4, 23806
	ori %r4, %r4, 56618
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 23733
	ori %r4, %r4, 48019
	std %r4, 3824(%r3)
	bl {vg_ec6_inv}
	lis %r11, 30533
	ori %r11, %r11, 56171
	stw %r11, 1104(%r3)
	lis %r11, -625
	ori %r11, %r11, 30523
	stw %r11, 1108(%r3)
	lis %r11, 19673
	ori %r11, %r11, 35737
	stw %r11, 1112(%r3)
	lis %r11, 15365
	ori %r11, %r11, 45247
	stw %r11, 1116(%r3)
	lis %r11, -8226
	ori %r11, %r11, 44593
	stw %r11, 1120(%r3)
	lis %r11, -13855
	ori %r11, %r11, 29032
	stw %r11, 1124(%r3)
	lis %r11, -28864
	ori %r11, %r11, 17754
	stw %r11, 1128(%r3)
	lis %r11, -4899
	ori %r11, %r11, 18113
	stw %r11, 1132(%r3)
	lis %r11, 16187
	ori %r11, %r11, 3061
	stw %r11, 1136(%r3)
	lis %r11, 15320
	ori %r11, %r11, 6194
	stw %r11, 1140(%r3)
	lis %r11, 11616
	ori %r11, %r11, 29654
	stw %r11, 1144(%r3)
	lis %r11, 21314
	ori %r11, %r11, 14353
	stw %r11, 1148(%r3)
	li %r4, 1456
	li %r5, 992
	li %r6, 1104
	bl {vg_brainpoolp384r1_mul_mod_n}
	ld %r0, 2232(%r3)
	mtlr %r0
	blr
