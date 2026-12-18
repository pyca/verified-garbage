// The functions of `src/internal/vg_slhdsa_shake_forspk_256s.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_forspk_256s:
	mflr %r0
	std %r0, 1352(%r3)
	std %r19, 1280(%r3)
	std %r20, 1288(%r3)
	std %r21, 1296(%r3)
	std %r22, 1304(%r3)
	std %r23, 1312(%r3)
	std %r24, 1320(%r3)
	std %r25, 1328(%r3)
	std %r26, 1336(%r3)
	std %r27, 1344(%r3)
	addi %r19, %r3, 0
	addi %r21, %r4, 0
	addi %r20, %r5, 0
	lbz %r9, 1792(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1793(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1794(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 54, 10
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2048(%r19)
	lbz %r9, 1793(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1794(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1795(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 60, 4
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2056(%r19)
	lbz %r9, 1795(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1796(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1797(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 58, 6
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2064(%r19)
	lbz %r9, 1797(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1798(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1799(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 56, 8
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2072(%r19)
	lbz %r9, 1799(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1800(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1801(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 54, 10
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2080(%r19)
	lbz %r9, 1800(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1801(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1802(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 60, 4
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2088(%r19)
	lbz %r9, 1802(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1803(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1804(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 58, 6
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2096(%r19)
	lbz %r9, 1804(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1805(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1806(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 56, 8
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2104(%r19)
	lbz %r9, 1806(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1807(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1808(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 54, 10
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2112(%r19)
	lbz %r9, 1807(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1808(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1809(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 60, 4
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2120(%r19)
	lbz %r9, 1809(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1810(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1811(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 58, 6
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2128(%r19)
	lbz %r9, 1811(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1812(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1813(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 56, 8
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2136(%r19)
	lbz %r9, 1813(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1814(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1815(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 54, 10
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2144(%r19)
	lbz %r9, 1814(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1815(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1816(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 60, 4
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2152(%r19)
	lbz %r9, 1816(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1817(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1818(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 58, 6
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2160(%r19)
	lbz %r9, 1818(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1819(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1820(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 56, 8
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2168(%r19)
	lbz %r9, 1820(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1821(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1822(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 54, 10
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2176(%r19)
	lbz %r9, 1821(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1822(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1823(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 60, 4
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2184(%r19)
	lbz %r9, 1823(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1824(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1825(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 58, 6
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2192(%r19)
	lbz %r9, 1825(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1826(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1827(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 56, 8
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2200(%r19)
	lbz %r9, 1827(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1828(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1829(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 54, 10
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2208(%r19)
	lbz %r9, 1828(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1829(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1830(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 60, 4
	li %r10, 16383
	and %r9, %r9, %r10
	std %r9, 2216(%r19)
	li %r22, 0
20:
	addi %r10, %r22, 0
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	rldicr %r11, %r10, 3, 60
	add %r11, %r11, %r19
	ld %r11, 2048(%r11)
	rldicr %r8, %r10, 14, 49
	add %r24, %r11, %r8
	li %r8, 480
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3264(%r19)
	li %r9, 3268
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3272(%r19)
	li %r9, 3276
	stwbrx %r24, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3280(%r19)
	ld %r7, 8(%r12)
	std %r7, 3288(%r19)
	ld %r7, 16(%r12)
	std %r7, 3296(%r19)
	ld %r7, 24(%r12)
	std %r7, 3304(%r19)
	addi %r10, %r22, 1
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	rldicr %r11, %r10, 3, 60
	add %r11, %r11, %r19
	ld %r11, 2048(%r11)
	rldicr %r8, %r10, 14, 49
	add %r25, %r11, %r8
	li %r8, 480
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3392(%r19)
	li %r9, 3396
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3400(%r19)
	li %r9, 3404
	stwbrx %r25, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3408(%r19)
	ld %r7, 8(%r12)
	std %r7, 3416(%r19)
	ld %r7, 16(%r12)
	std %r7, 3424(%r19)
	ld %r7, 24(%r12)
	std %r7, 3432(%r19)
	addi %r10, %r22, 2
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	rldicr %r11, %r10, 3, 60
	add %r11, %r11, %r19
	ld %r11, 2048(%r11)
	rldicr %r8, %r10, 14, 49
	add %r26, %r11, %r8
	li %r8, 480
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3520(%r19)
	li %r9, 3524
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3528(%r19)
	li %r9, 3532
	stwbrx %r26, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3536(%r19)
	ld %r7, 8(%r12)
	std %r7, 3544(%r19)
	ld %r7, 16(%r12)
	std %r7, 3552(%r19)
	ld %r7, 24(%r12)
	std %r7, 3560(%r19)
	addi %r10, %r22, 3
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	rldicr %r11, %r10, 3, 60
	add %r11, %r11, %r19
	ld %r11, 2048(%r11)
	rldicr %r8, %r10, 14, 49
	add %r27, %r11, %r8
	li %r8, 480
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3648(%r19)
	li %r9, 3652
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3656(%r19)
	li %r9, 3660
	stwbrx %r27, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3664(%r19)
	ld %r7, 8(%r12)
	std %r7, 3672(%r19)
	ld %r7, 16(%r12)
	std %r7, 3680(%r19)
	ld %r7, 24(%r12)
	std %r7, 3688(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 96
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	li %r23, 0
21:
	addi %r10, %r22, 0
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	li %r8, 480
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	addi %r8, %r23, 0
	rldicr %r8, %r8, 5, 58
	add %r12, %r12, %r8
	addi %r12, %r12, 32
	li %r9, 1
	and %r9, %r24, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 22f
	ld %r7, 3280(%r19)
	std %r7, 3312(%r19)
	ld %r7, 3288(%r19)
	std %r7, 3320(%r19)
	ld %r7, 3296(%r19)
	std %r7, 3328(%r19)
	ld %r7, 3304(%r19)
	std %r7, 3336(%r19)
	ld %r7, 0(%r12)
	std %r7, 3280(%r19)
	ld %r7, 8(%r12)
	std %r7, 3288(%r19)
	ld %r7, 16(%r12)
	std %r7, 3296(%r19)
	ld %r7, 24(%r12)
	std %r7, 3304(%r19)
	b 23f
22:
	ld %r7, 0(%r12)
	std %r7, 3312(%r19)
	ld %r7, 8(%r12)
	std %r7, 3320(%r19)
	ld %r7, 16(%r12)
	std %r7, 3328(%r19)
	ld %r7, 24(%r12)
	std %r7, 3336(%r19)
23:
	rldicl %r24, %r24, 63, 1
	addi %r10, %r23, 1
	li %r9, 3272
	stwbrx %r10, %r19, %r9
	li %r9, 3276
	stwbrx %r24, %r19, %r9
	addi %r10, %r22, 1
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	li %r8, 480
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	addi %r8, %r23, 0
	rldicr %r8, %r8, 5, 58
	add %r12, %r12, %r8
	addi %r12, %r12, 32
	li %r9, 1
	and %r9, %r25, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 24f
	ld %r7, 3408(%r19)
	std %r7, 3440(%r19)
	ld %r7, 3416(%r19)
	std %r7, 3448(%r19)
	ld %r7, 3424(%r19)
	std %r7, 3456(%r19)
	ld %r7, 3432(%r19)
	std %r7, 3464(%r19)
	ld %r7, 0(%r12)
	std %r7, 3408(%r19)
	ld %r7, 8(%r12)
	std %r7, 3416(%r19)
	ld %r7, 16(%r12)
	std %r7, 3424(%r19)
	ld %r7, 24(%r12)
	std %r7, 3432(%r19)
	b 25f
24:
	ld %r7, 0(%r12)
	std %r7, 3440(%r19)
	ld %r7, 8(%r12)
	std %r7, 3448(%r19)
	ld %r7, 16(%r12)
	std %r7, 3456(%r19)
	ld %r7, 24(%r12)
	std %r7, 3464(%r19)
25:
	rldicl %r25, %r25, 63, 1
	addi %r10, %r23, 1
	li %r9, 3400
	stwbrx %r10, %r19, %r9
	li %r9, 3404
	stwbrx %r25, %r19, %r9
	addi %r10, %r22, 2
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	li %r8, 480
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	addi %r8, %r23, 0
	rldicr %r8, %r8, 5, 58
	add %r12, %r12, %r8
	addi %r12, %r12, 32
	li %r9, 1
	and %r9, %r26, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 26f
	ld %r7, 3536(%r19)
	std %r7, 3568(%r19)
	ld %r7, 3544(%r19)
	std %r7, 3576(%r19)
	ld %r7, 3552(%r19)
	std %r7, 3584(%r19)
	ld %r7, 3560(%r19)
	std %r7, 3592(%r19)
	ld %r7, 0(%r12)
	std %r7, 3536(%r19)
	ld %r7, 8(%r12)
	std %r7, 3544(%r19)
	ld %r7, 16(%r12)
	std %r7, 3552(%r19)
	ld %r7, 24(%r12)
	std %r7, 3560(%r19)
	b 27f
26:
	ld %r7, 0(%r12)
	std %r7, 3568(%r19)
	ld %r7, 8(%r12)
	std %r7, 3576(%r19)
	ld %r7, 16(%r12)
	std %r7, 3584(%r19)
	ld %r7, 24(%r12)
	std %r7, 3592(%r19)
27:
	rldicl %r26, %r26, 63, 1
	addi %r10, %r23, 1
	li %r9, 3528
	stwbrx %r10, %r19, %r9
	li %r9, 3532
	stwbrx %r26, %r19, %r9
	addi %r10, %r22, 3
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	li %r8, 480
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	addi %r8, %r23, 0
	rldicr %r8, %r8, 5, 58
	add %r12, %r12, %r8
	addi %r12, %r12, 32
	li %r9, 1
	and %r9, %r27, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 28f
	ld %r7, 3664(%r19)
	std %r7, 3696(%r19)
	ld %r7, 3672(%r19)
	std %r7, 3704(%r19)
	ld %r7, 3680(%r19)
	std %r7, 3712(%r19)
	ld %r7, 3688(%r19)
	std %r7, 3720(%r19)
	ld %r7, 0(%r12)
	std %r7, 3664(%r19)
	ld %r7, 8(%r12)
	std %r7, 3672(%r19)
	ld %r7, 16(%r12)
	std %r7, 3680(%r19)
	ld %r7, 24(%r12)
	std %r7, 3688(%r19)
	b 29f
28:
	ld %r7, 0(%r12)
	std %r7, 3696(%r19)
	ld %r7, 8(%r12)
	std %r7, 3704(%r19)
	ld %r7, 16(%r12)
	std %r7, 3712(%r19)
	ld %r7, 24(%r12)
	std %r7, 3720(%r19)
29:
	rldicl %r27, %r27, 63, 1
	addi %r10, %r23, 1
	li %r9, 3656
	stwbrx %r10, %r19, %r9
	li %r9, 3660
	stwbrx %r27, %r19, %r9
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 128
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	addi %r23, %r23, 1
	addi %r9, %r23, -14
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
	addi %r10, %r22, 0
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	addi %r11, %r10, 0
	rldicr %r11, %r11, 5, 58
	add %r11, %r11, %r19
	ld %r7, 3280(%r19)
	std %r7, 3792(%r11)
	ld %r7, 3288(%r19)
	std %r7, 3800(%r11)
	ld %r7, 3296(%r19)
	std %r7, 3808(%r11)
	ld %r7, 3304(%r19)
	std %r7, 3816(%r11)
	addi %r10, %r22, 1
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	addi %r11, %r10, 0
	rldicr %r11, %r11, 5, 58
	add %r11, %r11, %r19
	ld %r7, 3408(%r19)
	std %r7, 3792(%r11)
	ld %r7, 3416(%r19)
	std %r7, 3800(%r11)
	ld %r7, 3424(%r19)
	std %r7, 3808(%r11)
	ld %r7, 3432(%r19)
	std %r7, 3816(%r11)
	addi %r10, %r22, 2
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	addi %r11, %r10, 0
	rldicr %r11, %r11, 5, 58
	add %r11, %r11, %r19
	ld %r7, 3536(%r19)
	std %r7, 3792(%r11)
	ld %r7, 3544(%r19)
	std %r7, 3800(%r11)
	ld %r7, 3552(%r19)
	std %r7, 3808(%r11)
	ld %r7, 3560(%r19)
	std %r7, 3816(%r11)
	addi %r10, %r22, 3
	li %r8, 21
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -21
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	addi %r11, %r10, 0
	rldicr %r11, %r11, 5, 58
	add %r11, %r11, %r19
	ld %r7, 3664(%r19)
	std %r7, 3792(%r11)
	ld %r7, 3672(%r19)
	std %r7, 3800(%r11)
	ld %r7, 3680(%r19)
	std %r7, 3808(%r11)
	ld %r7, 3688(%r19)
	std %r7, 3816(%r11)
	addi %r22, %r22, 4
	addi %r9, %r22, -22
	rldicl %r9, %r9, 1, 63
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	lis %r9, 1024
	ori %r9, %r9, 0
	stw %r9, 3776(%r19)
	li %r9, 3780
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3784(%r19)
	li %r9, 0
	stw %r9, 3788(%r19)
	addi %r3, %r19, 3728
	li %r4, 2208
	li %r5, 768
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	ld %r7, 3792(%r19)
	std %r7, 1984(%r19)
	ld %r7, 3800(%r19)
	std %r7, 1992(%r19)
	ld %r7, 3808(%r19)
	std %r7, 2000(%r19)
	ld %r7, 3816(%r19)
	std %r7, 2008(%r19)
	ld %r0, 1352(%r19)
	mtlr %r0
	ld %r20, 1288(%r19)
	ld %r21, 1296(%r19)
	ld %r22, 1304(%r19)
	ld %r23, 1312(%r19)
	ld %r24, 1320(%r19)
	ld %r25, 1328(%r19)
	ld %r26, 1336(%r19)
	ld %r27, 1344(%r19)
	ld %r19, 1280(%r19)
	blr
