// The functions of `src/internal/vg_p384_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_inv_mod_p:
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
	lis %r4, 0
	ori %r4, %r4, 1
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 0
	ori %r4, %r4, 1
	std %r4, 3824(%r3)
	bl {vg_ec6_inv}
	lis %r11, 12288
	ori %r11, %r11, 0
	stw %r11, 1104(%r3)
	lis %r11, -4096
	ori %r11, %r11, 0
	stw %r11, 1108(%r3)
	lis %r11, -16385
	ori %r11, %r11, 65535
	stw %r11, 1112(%r3)
	lis %r11, 24575
	ori %r11, %r11, 65535
	stw %r11, 1116(%r3)
	lis %r11, 24576
	ori %r11, %r11, 0
	stw %r11, 1120(%r3)
	lis %r11, -8192
	ori %r11, %r11, 0
	stw %r11, 1124(%r3)
	lis %r11, -12289
	ori %r11, %r11, 65535
	stw %r11, 1128(%r3)
	lis %r11, 24575
	ori %r11, %r11, 65535
	stw %r11, 1132(%r3)
	lis %r11, 12288
	ori %r11, %r11, 0
	stw %r11, 1136(%r3)
	lis %r11, -12288
	ori %r11, %r11, 0
	stw %r11, 1140(%r3)
	lis %r11, -8193
	ori %r11, %r11, 65535
	stw %r11, 1144(%r3)
	lis %r11, 12287
	ori %r11, %r11, 65535
	stw %r11, 1148(%r3)
	li %r4, 1456
	li %r5, 992
	li %r6, 1104
	bl {vg_p384_mul_mod_p}
	ld %r0, 2232(%r3)
	mtlr %r0
	blr
