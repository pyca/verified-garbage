// The functions of `src/internal/vg_p521_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_inv_mod_n:
	mflr %r0
	std %r0, 3312(%r3)
	ld %r4, 136(%r3)
	std %r4, 3608(%r3)
	ld %r4, 144(%r3)
	std %r4, 3616(%r3)
	ld %r4, 152(%r3)
	std %r4, 3624(%r3)
	ld %r4, 160(%r3)
	std %r4, 3632(%r3)
	ld %r4, 168(%r3)
	std %r4, 3640(%r3)
	ld %r4, 176(%r3)
	std %r4, 3648(%r3)
	ld %r4, 184(%r3)
	std %r4, 3656(%r3)
	ld %r4, 192(%r3)
	std %r4, 3664(%r3)
	ld %r4, 200(%r3)
	std %r4, 3672(%r3)
	ld %r4, 2728(%r3)
	std %r4, 1368(%r3)
	ld %r4, 2736(%r3)
	std %r4, 1376(%r3)
	ld %r4, 2744(%r3)
	std %r4, 1384(%r3)
	ld %r4, 2752(%r3)
	std %r4, 1392(%r3)
	ld %r4, 2760(%r3)
	std %r4, 1400(%r3)
	ld %r4, 2768(%r3)
	std %r4, 1408(%r3)
	ld %r4, 2776(%r3)
	std %r4, 1416(%r3)
	ld %r4, 2784(%r3)
	std %r4, 1424(%r3)
	ld %r4, 2792(%r3)
	std %r4, 1432(%r3)
	lis %r4, 7471
	ori %r4, %r4, 23757
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 31145
	ori %r4, %r4, 38343
	std %r4, 3680(%r3)
	bl {vg_ec9_inv}
	lis %r11, 29794
	ori %r11, %r11, 61268
	stw %r11, 1608(%r3)
	lis %r11, -14638
	ori %r11, %r11, 1738
	stw %r11, 1612(%r3)
	lis %r11, 11104
	ori %r11, %r11, 19403
	stw %r11, 1616(%r3)
	lis %r11, -22131
	ori %r11, %r11, 29098
	stw %r11, 1620(%r3)
	lis %r11, 4509
	ori %r11, %r11, 3452
	stw %r11, 1624(%r3)
	lis %r11, -15241
	ori %r11, %r11, 38776
	stw %r11, 1628(%r3)
	lis %r11, -28867
	ori %r11, %r11, 56656
	stw %r11, 1632(%r3)
	lis %r11, -25718
	ori %r11, %r11, 13607
	stw %r11, 1636(%r3)
	lis %r11, -27956
	ori %r11, %r11, 32846
	stw %r11, 1640(%r3)
	lis %r11, -21912
	ori %r11, %r11, 6899
	stw %r11, 1644(%r3)
	lis %r11, 11966
	ori %r11, %r11, 59924
	stw %r11, 1648(%r3)
	lis %r11, 27832
	ori %r11, %r11, 59065
	stw %r11, 1652(%r3)
	lis %r11, 31238
	ori %r11, %r11, 54447
	stw %r11, 1656(%r3)
	lis %r11, 28566
	ori %r11, %r11, 28305
	stw %r11, 1660(%r3)
	lis %r11, 7405
	ori %r11, %r11, 61686
	stw %r11, 1664(%r3)
	lis %r11, 16325
	ori %r11, %r11, 63282
	stw %r11, 1668(%r3)
	lis %r11, 0
	ori %r11, %r11, 452
	stw %r11, 1672(%r3)
	lis %r11, 0
	ori %r11, %r11, 0
	stw %r11, 1676(%r3)
	li %r4, 2152
	li %r5, 1448
	li %r6, 1608
	bl {vg_p521_mul_mod_n}
	ld %r0, 3312(%r3)
	mtlr %r0
	blr
