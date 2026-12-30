// The functions of `src/internal/vg_p521_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_inv_mod_p:
	mflr %r0
	std %r0, 3312(%r3)
	ld %r4, 64(%r3)
	std %r4, 3608(%r3)
	ld %r4, 72(%r3)
	std %r4, 3616(%r3)
	ld %r4, 80(%r3)
	std %r4, 3624(%r3)
	ld %r4, 88(%r3)
	std %r4, 3632(%r3)
	ld %r4, 96(%r3)
	std %r4, 3640(%r3)
	ld %r4, 104(%r3)
	std %r4, 3648(%r3)
	ld %r4, 112(%r3)
	std %r4, 3656(%r3)
	ld %r4, 120(%r3)
	std %r4, 3664(%r3)
	ld %r4, 128(%r3)
	std %r4, 3672(%r3)
	ld %r4, 1216(%r3)
	std %r4, 1368(%r3)
	ld %r4, 1224(%r3)
	std %r4, 1376(%r3)
	ld %r4, 1232(%r3)
	std %r4, 1384(%r3)
	ld %r4, 1240(%r3)
	std %r4, 1392(%r3)
	ld %r4, 1248(%r3)
	std %r4, 1400(%r3)
	ld %r4, 1256(%r3)
	std %r4, 1408(%r3)
	ld %r4, 1264(%r3)
	std %r4, 1416(%r3)
	ld %r4, 1272(%r3)
	std %r4, 1424(%r3)
	ld %r4, 1280(%r3)
	std %r4, 1432(%r3)
	lis %r4, 0
	ori %r4, %r4, 0
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 0
	ori %r4, %r4, 1
	std %r4, 3680(%r3)
	bl {vg_ec9_inv}
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1608(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1612(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1616(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1620(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1624(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1628(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1632(%r3)
	lis %r11, 512
	ori %r11, %r11, 0
	stw %r11, 1636(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1640(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1644(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1648(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1652(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1656(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1660(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1664(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	li %r4, 2152
	li %r5, 1448
	li %r6, 1608
	bl {vg_p521_mul_mod_p}
	ld %r0, 3312(%r3)
	mtlr %r0
	blr
