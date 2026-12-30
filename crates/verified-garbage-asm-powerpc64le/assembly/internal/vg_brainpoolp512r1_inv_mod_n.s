// The functions of `src/internal/vg_brainpoolp512r1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_mod_n:
	mflr %r0
	std %r0, 2952(%r3)
	ld %r4, 128(%r3)
	std %r4, 3664(%r3)
	ld %r4, 136(%r3)
	std %r4, 3672(%r3)
	ld %r4, 144(%r3)
	std %r4, 3680(%r3)
	ld %r4, 152(%r3)
	std %r4, 3688(%r3)
	ld %r4, 160(%r3)
	std %r4, 3696(%r3)
	ld %r4, 168(%r3)
	std %r4, 3704(%r3)
	ld %r4, 176(%r3)
	std %r4, 3712(%r3)
	ld %r4, 184(%r3)
	std %r4, 3720(%r3)
	ld %r4, 2432(%r3)
	std %r4, 1224(%r3)
	ld %r4, 2440(%r3)
	std %r4, 1232(%r3)
	ld %r4, 2448(%r3)
	std %r4, 1240(%r3)
	ld %r4, 2456(%r3)
	std %r4, 1248(%r3)
	ld %r4, 2464(%r3)
	std %r4, 1256(%r3)
	ld %r4, 2472(%r3)
	std %r4, 1264(%r3)
	ld %r4, 2480(%r3)
	std %r4, 1272(%r3)
	ld %r4, 2488(%r3)
	std %r4, 1280(%r3)
	lis %r4, -21175
	ori %r4, %r4, 21535
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 3867
	ori %r4, %r4, 28711
	std %r4, 3728(%r3)
	bl {vg_ec8_inv}
	lis %r11, -30154
	ori %r11, %r11, 34475
	stw %r11, 1440(%r3)
	lis %r11, -2159
	ori %r11, %r11, 11700
	stw %r11, 1444(%r3)
	lis %r11, -15552
	ori %r11, %r11, 16338
	stw %r11, 1448(%r3)
	lis %r11, 26743
	ori %r11, %r11, 13889
	stw %r11, 1452(%r3)
	lis %r11, -8757
	ori %r11, %r11, 44694
	stw %r11, 1456(%r3)
	lis %r11, -7563
	ori %r11, %r11, 51119
	stw %r11, 1460(%r3)
	lis %r11, -4476
	ori %r11, %r11, 13955
	stw %r11, 1464(%r3)
	lis %r11, 32214
	ori %r11, %r11, 61207
	stw %r11, 1468(%r3)
	lis %r11, -9064
	ori %r11, %r11, 60059
	stw %r11, 1472(%r3)
	lis %r11, 9258
	ori %r11, %r11, 45073
	stw %r11, 1476(%r3)
	lis %r11, 31378
	ori %r11, %r11, 7388
	stw %r11, 1480(%r3)
	lis %r11, -13242
	ori %r11, %r11, 31699
	stw %r11, 1484(%r3)
	lis %r11, 24716
	ori %r11, %r11, 15796
	stw %r11, 1488(%r3)
	lis %r11, 13961
	ori %r11, %r11, 35511
	stw %r11, 1492(%r3)
	lis %r11, -16491
	ori %r11, %r11, 12848
	stw %r11, 1496(%r3)
	lis %r11, 27827
	ori %r11, %r11, 19503
	stw %r11, 1500(%r3)
	li %r4, 1920
	li %r5, 1296
	li %r6, 1440
	bl {vg_brainpoolp512r1_mul_mod_n}
	ld %r0, 2952(%r3)
	mtlr %r0
	blr
