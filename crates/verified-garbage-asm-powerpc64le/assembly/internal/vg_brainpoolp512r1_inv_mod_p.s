// The functions of `src/internal/vg_brainpoolp512r1_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_mod_p:
	mflr %r0
	std %r0, 2952(%r3)
	ld %r4, 64(%r3)
	std %r4, 3664(%r3)
	ld %r4, 72(%r3)
	std %r4, 3672(%r3)
	ld %r4, 80(%r3)
	std %r4, 3680(%r3)
	ld %r4, 88(%r3)
	std %r4, 3688(%r3)
	ld %r4, 96(%r3)
	std %r4, 3696(%r3)
	ld %r4, 104(%r3)
	std %r4, 3704(%r3)
	ld %r4, 112(%r3)
	std %r4, 3712(%r3)
	ld %r4, 120(%r3)
	std %r4, 3720(%r3)
	ld %r4, 1088(%r3)
	std %r4, 1224(%r3)
	ld %r4, 1096(%r3)
	std %r4, 1232(%r3)
	ld %r4, 1104(%r3)
	std %r4, 1240(%r3)
	ld %r4, 1112(%r3)
	std %r4, 1248(%r3)
	ld %r4, 1120(%r3)
	std %r4, 1256(%r3)
	ld %r4, 1128(%r3)
	std %r4, 1264(%r3)
	ld %r4, 1136(%r3)
	std %r4, 1272(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1280(%r3)
	lis %r4, -31845
	ori %r4, %r4, 12832
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 32137
	ori %r4, %r4, 61381
	std %r4, 3728(%r3)
	bl {vg_ec8_inv}
	lis %r11, 19844
	ori %r11, %r11, 53759
	stw %r11, 1440(%r3)
	lis %r11, -21354
	ori %r11, %r11, 4313
	stw %r11, 1444(%r3)
	lis %r11, 6544
	ori %r11, %r11, 15170
	stw %r11, 1448(%r3)
	lis %r11, 18456
	ori %r11, %r11, 48267
	stw %r11, 1452(%r3)
	lis %r11, 28376
	ori %r11, %r11, 26052
	stw %r11, 1456(%r3)
	lis %r11, 12546
	ori %r11, %r11, 2072
	stw %r11, 1460(%r3)
	lis %r11, 4220
	ori %r11, %r11, 62410
	stw %r11, 1464(%r3)
	lis %r11, 15668
	ori %r11, %r11, 61299
	stw %r11, 1468(%r3)
	lis %r11, -24175
	ori %r11, %r11, 57786
	stw %r11, 1472(%r3)
	lis %r11, 32454
	ori %r11, %r11, 7831
	stw %r11, 1476(%r3)
	lis %r11, 4399
	ori %r11, %r11, 33791
	stw %r11, 1480(%r3)
	lis %r11, -17773
	ori %r11, %r11, 35605
	stw %r11, 1484(%r3)
	lis %r11, -26239
	ori %r11, %r11, 7545
	stw %r11, 1488(%r3)
	lis %r11, 24820
	ori %r11, %r11, 9648
	stw %r11, 1492(%r3)
	lis %r11, 30297
	ori %r11, %r11, 43036
	stw %r11, 1496(%r3)
	lis %r11, 12494
	ori %r11, %r11, 63398
	stw %r11, 1500(%r3)
	li %r4, 1920
	li %r5, 1296
	li %r6, 1440
	bl {vg_brainpoolp512r1_mul_mod_p}
	ld %r0, 2952(%r3)
	mtlr %r0
	blr
