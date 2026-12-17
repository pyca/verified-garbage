// The functions of `src/internal/vg_slhdsa_shake_fors_256s.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_256s:
	mflr %r0
	std %r0, 1344(%r3)
	std %r19, 1280(%r3)
	std %r20, 1288(%r3)
	std %r21, 1296(%r3)
	std %r23, 1304(%r3)
	std %r24, 1312(%r3)
	std %r25, 1320(%r3)
	std %r26, 1328(%r3)
	std %r27, 1336(%r3)
	addi %r19, %r3, 0
	addi %r24, %r4, 0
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
	li %r23, 0
	li %r27, 0
20:
	rldicr %r9, %r23, 3, 60
	add %r9, %r9, %r19
	ld %r21, 2048(%r9)
	li %r7, 0
	std %r7, 0(%r24)
	std %r7, 8(%r24)
	std %r7, 16(%r24)
	std %r7, 24(%r24)
	std %r7, 32(%r24)
	std %r7, 40(%r24)
	std %r7, 48(%r24)
	std %r7, 56(%r24)
	std %r7, 64(%r24)
	std %r7, 72(%r24)
	std %r7, 80(%r24)
	std %r7, 88(%r24)
	std %r7, 96(%r24)
	std %r7, 104(%r24)
	std %r7, 112(%r24)
	std %r7, 120(%r24)
	std %r7, 128(%r24)
	std %r7, 136(%r24)
	std %r7, 144(%r24)
	std %r7, 152(%r24)
	std %r7, 160(%r24)
	std %r7, 168(%r24)
	std %r7, 176(%r24)
	std %r7, 184(%r24)
	std %r7, 192(%r24)
	std %r7, 200(%r24)
	std %r7, 208(%r24)
	std %r7, 216(%r24)
	std %r7, 224(%r24)
	std %r7, 232(%r24)
	std %r7, 240(%r24)
	std %r7, 248(%r24)
	std %r7, 256(%r24)
	std %r7, 264(%r24)
	std %r7, 272(%r24)
	std %r7, 280(%r24)
	std %r7, 288(%r24)
	std %r7, 296(%r24)
	std %r7, 304(%r24)
	std %r7, 312(%r24)
	std %r7, 320(%r24)
	std %r7, 328(%r24)
	std %r7, 336(%r24)
	std %r7, 344(%r24)
	std %r7, 352(%r24)
	std %r7, 360(%r24)
	std %r7, 368(%r24)
	std %r7, 376(%r24)
	std %r7, 384(%r24)
	std %r7, 392(%r24)
	std %r7, 400(%r24)
	std %r7, 408(%r24)
	std %r7, 416(%r24)
	std %r7, 424(%r24)
	std %r7, 432(%r24)
	std %r7, 440(%r24)
	std %r7, 448(%r24)
	std %r7, 456(%r24)
	std %r7, 464(%r24)
	std %r7, 472(%r24)
	li %r25, 0
21:
	li %r26, 0
22:
	add %r10, %r27, %r25
	add %r10, %r10, %r26
	lis %r9, 1536
	ori %r9, %r9, 0
	stw %r9, 3264(%r19)
	li %r9, 3268
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3272(%r19)
	addi %r11, %r10, 0
	li %r9, 3276
	stwbrx %r11, %r19, %r9
	ld %r7, 1664(%r19)
	std %r7, 3280(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3288(%r19)
	ld %r7, 1680(%r19)
	std %r7, 3296(%r19)
	ld %r7, 1688(%r19)
	std %r7, 3304(%r19)
	lis %r9, 1536
	ori %r9, %r9, 0
	stw %r9, 3392(%r19)
	li %r9, 3396
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3400(%r19)
	addi %r11, %r10, 1
	li %r9, 3404
	stwbrx %r11, %r19, %r9
	ld %r7, 1664(%r19)
	std %r7, 3408(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3416(%r19)
	ld %r7, 1680(%r19)
	std %r7, 3424(%r19)
	ld %r7, 1688(%r19)
	std %r7, 3432(%r19)
	lis %r9, 1536
	ori %r9, %r9, 0
	stw %r9, 3520(%r19)
	li %r9, 3524
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3528(%r19)
	addi %r11, %r10, 2
	li %r9, 3532
	stwbrx %r11, %r19, %r9
	ld %r7, 1664(%r19)
	std %r7, 3536(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3544(%r19)
	ld %r7, 1680(%r19)
	std %r7, 3552(%r19)
	ld %r7, 1688(%r19)
	std %r7, 3560(%r19)
	lis %r9, 1536
	ori %r9, %r9, 0
	stw %r9, 3648(%r19)
	li %r9, 3652
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3656(%r19)
	addi %r11, %r10, 3
	li %r9, 3660
	stwbrx %r11, %r19, %r9
	ld %r7, 1664(%r19)
	std %r7, 3664(%r19)
	ld %r7, 1672(%r19)
	std %r7, 3672(%r19)
	ld %r7, 1680(%r19)
	std %r7, 3680(%r19)
	ld %r7, 1688(%r19)
	std %r7, 3688(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 96
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	add %r11, %r25, %r26
	addi %r12, %r11, 0
	xor %r12, %r12, %r21
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 3280(%r19)
	and %r8, %r8, %r12
	ld %r7, 0(%r24)
	xor %r7, %r7, %r8
	std %r7, 0(%r24)
	ld %r8, 3288(%r19)
	and %r8, %r8, %r12
	ld %r7, 8(%r24)
	xor %r7, %r7, %r8
	std %r7, 8(%r24)
	ld %r8, 3296(%r19)
	and %r8, %r8, %r12
	ld %r7, 16(%r24)
	xor %r7, %r7, %r8
	std %r7, 16(%r24)
	ld %r8, 3304(%r19)
	and %r8, %r8, %r12
	ld %r7, 24(%r24)
	xor %r7, %r7, %r8
	std %r7, 24(%r24)
	addi %r12, %r11, 1
	xor %r12, %r12, %r21
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 3408(%r19)
	and %r8, %r8, %r12
	ld %r7, 0(%r24)
	xor %r7, %r7, %r8
	std %r7, 0(%r24)
	ld %r8, 3416(%r19)
	and %r8, %r8, %r12
	ld %r7, 8(%r24)
	xor %r7, %r7, %r8
	std %r7, 8(%r24)
	ld %r8, 3424(%r19)
	and %r8, %r8, %r12
	ld %r7, 16(%r24)
	xor %r7, %r7, %r8
	std %r7, 16(%r24)
	ld %r8, 3432(%r19)
	and %r8, %r8, %r12
	ld %r7, 24(%r24)
	xor %r7, %r7, %r8
	std %r7, 24(%r24)
	addi %r12, %r11, 2
	xor %r12, %r12, %r21
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 3536(%r19)
	and %r8, %r8, %r12
	ld %r7, 0(%r24)
	xor %r7, %r7, %r8
	std %r7, 0(%r24)
	ld %r8, 3544(%r19)
	and %r8, %r8, %r12
	ld %r7, 8(%r24)
	xor %r7, %r7, %r8
	std %r7, 8(%r24)
	ld %r8, 3552(%r19)
	and %r8, %r8, %r12
	ld %r7, 16(%r24)
	xor %r7, %r7, %r8
	std %r7, 16(%r24)
	ld %r8, 3560(%r19)
	and %r8, %r8, %r12
	ld %r7, 24(%r24)
	xor %r7, %r7, %r8
	std %r7, 24(%r24)
	addi %r12, %r11, 3
	xor %r12, %r12, %r21
	addi %r12, %r12, -1
	rldicl %r12, %r12, 1, 63
	li %r8, 0
	subf %r12, %r12, %r8
	ld %r8, 3664(%r19)
	and %r8, %r8, %r12
	ld %r7, 0(%r24)
	xor %r7, %r7, %r8
	std %r7, 0(%r24)
	ld %r8, 3672(%r19)
	and %r8, %r8, %r12
	ld %r7, 8(%r24)
	xor %r7, %r7, %r8
	std %r7, 8(%r24)
	ld %r8, 3680(%r19)
	and %r8, %r8, %r12
	ld %r7, 16(%r24)
	xor %r7, %r7, %r8
	std %r7, 16(%r24)
	ld %r8, 3688(%r19)
	and %r8, %r8, %r12
	ld %r7, 24(%r24)
	xor %r7, %r7, %r8
	std %r7, 24(%r24)
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3264(%r19)
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3392(%r19)
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3520(%r19)
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3648(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 96
	addi %r6, %r3, 64
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n32}
	addi %r10, %r26, 0
	rldicr %r10, %r10, 5, 58
	add %r10, %r10, %r19
	ld %r7, 3280(%r19)
	std %r7, 12560(%r10)
	ld %r7, 3288(%r19)
	std %r7, 12568(%r10)
	ld %r7, 3296(%r19)
	std %r7, 12576(%r10)
	ld %r7, 3304(%r19)
	std %r7, 12584(%r10)
	ld %r7, 3408(%r19)
	std %r7, 12592(%r10)
	ld %r7, 3416(%r19)
	std %r7, 12600(%r10)
	ld %r7, 3424(%r19)
	std %r7, 12608(%r10)
	ld %r7, 3432(%r19)
	std %r7, 12616(%r10)
	ld %r7, 3536(%r19)
	std %r7, 12624(%r10)
	ld %r7, 3544(%r19)
	std %r7, 12632(%r10)
	ld %r7, 3552(%r19)
	std %r7, 12640(%r10)
	ld %r7, 3560(%r19)
	std %r7, 12648(%r10)
	ld %r7, 3664(%r19)
	std %r7, 12656(%r10)
	ld %r7, 3672(%r19)
	std %r7, 12664(%r10)
	ld %r7, 3680(%r19)
	std %r7, 12672(%r10)
	ld %r7, 3688(%r19)
	std %r7, 12680(%r10)
	addi %r26, %r26, 4
	addi %r9, %r26, -512
	cmpldi %cr0, %r9, 0
	bne %cr0, 22b
	addi %r10, %r24, 32
	add %r11, %r27, %r25
	addi %r9, %r25, 0
	std %r9, 1496(%r19)
	addi %r9, %r11, 0
	std %r9, 1504(%r19)
	li %r9, 3
	std %r9, 1512(%r19)
	addi %r9, %r20, 0
	std %r9, 1520(%r19)
	addi %r3, %r19, 0
	addi %r4, %r19, 12560
	li %r5, 512
	li %r6, 0
	addi %r7, %r10, 0
	addi %r8, %r21, 0
	bl {vg_slhdsa_shake_levels_n32}
	rldicl %r10, %r25, 55, 9
	rldicr %r10, %r10, 5, 58
	add %r10, %r10, %r19
	ld %r7, 12560(%r19)
	std %r7, 29200(%r10)
	ld %r7, 12568(%r19)
	std %r7, 29208(%r10)
	ld %r7, 12576(%r19)
	std %r7, 29216(%r10)
	ld %r7, 12584(%r19)
	std %r7, 29224(%r10)
	addi %r25, %r25, 512
	li %r10, 16384
	subf %r9, %r10, %r25
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
	ld %r7, 29200(%r19)
	std %r7, 12560(%r19)
	ld %r7, 29208(%r19)
	std %r7, 12568(%r19)
	ld %r7, 29216(%r19)
	std %r7, 12576(%r19)
	ld %r7, 29224(%r19)
	std %r7, 12584(%r19)
	ld %r7, 29232(%r19)
	std %r7, 12592(%r19)
	ld %r7, 29240(%r19)
	std %r7, 12600(%r19)
	ld %r7, 29248(%r19)
	std %r7, 12608(%r19)
	ld %r7, 29256(%r19)
	std %r7, 12616(%r19)
	ld %r7, 29264(%r19)
	std %r7, 12624(%r19)
	ld %r7, 29272(%r19)
	std %r7, 12632(%r19)
	ld %r7, 29280(%r19)
	std %r7, 12640(%r19)
	ld %r7, 29288(%r19)
	std %r7, 12648(%r19)
	ld %r7, 29296(%r19)
	std %r7, 12656(%r19)
	ld %r7, 29304(%r19)
	std %r7, 12664(%r19)
	ld %r7, 29312(%r19)
	std %r7, 12672(%r19)
	ld %r7, 29320(%r19)
	std %r7, 12680(%r19)
	ld %r7, 29328(%r19)
	std %r7, 12688(%r19)
	ld %r7, 29336(%r19)
	std %r7, 12696(%r19)
	ld %r7, 29344(%r19)
	std %r7, 12704(%r19)
	ld %r7, 29352(%r19)
	std %r7, 12712(%r19)
	ld %r7, 29360(%r19)
	std %r7, 12720(%r19)
	ld %r7, 29368(%r19)
	std %r7, 12728(%r19)
	ld %r7, 29376(%r19)
	std %r7, 12736(%r19)
	ld %r7, 29384(%r19)
	std %r7, 12744(%r19)
	ld %r7, 29392(%r19)
	std %r7, 12752(%r19)
	ld %r7, 29400(%r19)
	std %r7, 12760(%r19)
	ld %r7, 29408(%r19)
	std %r7, 12768(%r19)
	ld %r7, 29416(%r19)
	std %r7, 12776(%r19)
	ld %r7, 29424(%r19)
	std %r7, 12784(%r19)
	ld %r7, 29432(%r19)
	std %r7, 12792(%r19)
	ld %r7, 29440(%r19)
	std %r7, 12800(%r19)
	ld %r7, 29448(%r19)
	std %r7, 12808(%r19)
	ld %r7, 29456(%r19)
	std %r7, 12816(%r19)
	ld %r7, 29464(%r19)
	std %r7, 12824(%r19)
	ld %r7, 29472(%r19)
	std %r7, 12832(%r19)
	ld %r7, 29480(%r19)
	std %r7, 12840(%r19)
	ld %r7, 29488(%r19)
	std %r7, 12848(%r19)
	ld %r7, 29496(%r19)
	std %r7, 12856(%r19)
	ld %r7, 29504(%r19)
	std %r7, 12864(%r19)
	ld %r7, 29512(%r19)
	std %r7, 12872(%r19)
	ld %r7, 29520(%r19)
	std %r7, 12880(%r19)
	ld %r7, 29528(%r19)
	std %r7, 12888(%r19)
	ld %r7, 29536(%r19)
	std %r7, 12896(%r19)
	ld %r7, 29544(%r19)
	std %r7, 12904(%r19)
	ld %r7, 29552(%r19)
	std %r7, 12912(%r19)
	ld %r7, 29560(%r19)
	std %r7, 12920(%r19)
	ld %r7, 29568(%r19)
	std %r7, 12928(%r19)
	ld %r7, 29576(%r19)
	std %r7, 12936(%r19)
	ld %r7, 29584(%r19)
	std %r7, 12944(%r19)
	ld %r7, 29592(%r19)
	std %r7, 12952(%r19)
	ld %r7, 29600(%r19)
	std %r7, 12960(%r19)
	ld %r7, 29608(%r19)
	std %r7, 12968(%r19)
	ld %r7, 29616(%r19)
	std %r7, 12976(%r19)
	ld %r7, 29624(%r19)
	std %r7, 12984(%r19)
	ld %r7, 29632(%r19)
	std %r7, 12992(%r19)
	ld %r7, 29640(%r19)
	std %r7, 13000(%r19)
	ld %r7, 29648(%r19)
	std %r7, 13008(%r19)
	ld %r7, 29656(%r19)
	std %r7, 13016(%r19)
	ld %r7, 29664(%r19)
	std %r7, 13024(%r19)
	ld %r7, 29672(%r19)
	std %r7, 13032(%r19)
	ld %r7, 29680(%r19)
	std %r7, 13040(%r19)
	ld %r7, 29688(%r19)
	std %r7, 13048(%r19)
	ld %r7, 29696(%r19)
	std %r7, 13056(%r19)
	ld %r7, 29704(%r19)
	std %r7, 13064(%r19)
	ld %r7, 29712(%r19)
	std %r7, 13072(%r19)
	ld %r7, 29720(%r19)
	std %r7, 13080(%r19)
	ld %r7, 29728(%r19)
	std %r7, 13088(%r19)
	ld %r7, 29736(%r19)
	std %r7, 13096(%r19)
	ld %r7, 29744(%r19)
	std %r7, 13104(%r19)
	ld %r7, 29752(%r19)
	std %r7, 13112(%r19)
	ld %r7, 29760(%r19)
	std %r7, 13120(%r19)
	ld %r7, 29768(%r19)
	std %r7, 13128(%r19)
	ld %r7, 29776(%r19)
	std %r7, 13136(%r19)
	ld %r7, 29784(%r19)
	std %r7, 13144(%r19)
	ld %r7, 29792(%r19)
	std %r7, 13152(%r19)
	ld %r7, 29800(%r19)
	std %r7, 13160(%r19)
	ld %r7, 29808(%r19)
	std %r7, 13168(%r19)
	ld %r7, 29816(%r19)
	std %r7, 13176(%r19)
	ld %r7, 29824(%r19)
	std %r7, 13184(%r19)
	ld %r7, 29832(%r19)
	std %r7, 13192(%r19)
	ld %r7, 29840(%r19)
	std %r7, 13200(%r19)
	ld %r7, 29848(%r19)
	std %r7, 13208(%r19)
	ld %r7, 29856(%r19)
	std %r7, 13216(%r19)
	ld %r7, 29864(%r19)
	std %r7, 13224(%r19)
	ld %r7, 29872(%r19)
	std %r7, 13232(%r19)
	ld %r7, 29880(%r19)
	std %r7, 13240(%r19)
	ld %r7, 29888(%r19)
	std %r7, 13248(%r19)
	ld %r7, 29896(%r19)
	std %r7, 13256(%r19)
	ld %r7, 29904(%r19)
	std %r7, 13264(%r19)
	ld %r7, 29912(%r19)
	std %r7, 13272(%r19)
	ld %r7, 29920(%r19)
	std %r7, 13280(%r19)
	ld %r7, 29928(%r19)
	std %r7, 13288(%r19)
	ld %r7, 29936(%r19)
	std %r7, 13296(%r19)
	ld %r7, 29944(%r19)
	std %r7, 13304(%r19)
	ld %r7, 29952(%r19)
	std %r7, 13312(%r19)
	ld %r7, 29960(%r19)
	std %r7, 13320(%r19)
	ld %r7, 29968(%r19)
	std %r7, 13328(%r19)
	ld %r7, 29976(%r19)
	std %r7, 13336(%r19)
	ld %r7, 29984(%r19)
	std %r7, 13344(%r19)
	ld %r7, 29992(%r19)
	std %r7, 13352(%r19)
	ld %r7, 30000(%r19)
	std %r7, 13360(%r19)
	ld %r7, 30008(%r19)
	std %r7, 13368(%r19)
	ld %r7, 30016(%r19)
	std %r7, 13376(%r19)
	ld %r7, 30024(%r19)
	std %r7, 13384(%r19)
	ld %r7, 30032(%r19)
	std %r7, 13392(%r19)
	ld %r7, 30040(%r19)
	std %r7, 13400(%r19)
	ld %r7, 30048(%r19)
	std %r7, 13408(%r19)
	ld %r7, 30056(%r19)
	std %r7, 13416(%r19)
	ld %r7, 30064(%r19)
	std %r7, 13424(%r19)
	ld %r7, 30072(%r19)
	std %r7, 13432(%r19)
	ld %r7, 30080(%r19)
	std %r7, 13440(%r19)
	ld %r7, 30088(%r19)
	std %r7, 13448(%r19)
	ld %r7, 30096(%r19)
	std %r7, 13456(%r19)
	ld %r7, 30104(%r19)
	std %r7, 13464(%r19)
	ld %r7, 30112(%r19)
	std %r7, 13472(%r19)
	ld %r7, 30120(%r19)
	std %r7, 13480(%r19)
	ld %r7, 30128(%r19)
	std %r7, 13488(%r19)
	ld %r7, 30136(%r19)
	std %r7, 13496(%r19)
	ld %r7, 30144(%r19)
	std %r7, 13504(%r19)
	ld %r7, 30152(%r19)
	std %r7, 13512(%r19)
	ld %r7, 30160(%r19)
	std %r7, 13520(%r19)
	ld %r7, 30168(%r19)
	std %r7, 13528(%r19)
	ld %r7, 30176(%r19)
	std %r7, 13536(%r19)
	ld %r7, 30184(%r19)
	std %r7, 13544(%r19)
	ld %r7, 30192(%r19)
	std %r7, 13552(%r19)
	ld %r7, 30200(%r19)
	std %r7, 13560(%r19)
	ld %r7, 30208(%r19)
	std %r7, 13568(%r19)
	ld %r7, 30216(%r19)
	std %r7, 13576(%r19)
	addi %r10, %r24, 320
	li %r9, 0
	std %r9, 1496(%r19)
	addi %r9, %r27, 0
	std %r9, 1504(%r19)
	li %r9, 3
	std %r9, 1512(%r19)
	addi %r9, %r20, 0
	std %r9, 1520(%r19)
	addi %r3, %r19, 0
	addi %r4, %r19, 12560
	li %r5, 32
	li %r6, 9
	addi %r7, %r10, 0
	addi %r8, %r21, 0
	bl {vg_slhdsa_shake_levels_n32}
	addi %r10, %r23, 0
	rldicr %r10, %r10, 5, 58
	add %r10, %r10, %r19
	ld %r7, 12560(%r19)
	std %r7, 3792(%r10)
	ld %r7, 12568(%r19)
	std %r7, 3800(%r10)
	ld %r7, 12576(%r19)
	std %r7, 3808(%r10)
	ld %r7, 12584(%r19)
	std %r7, 3816(%r10)
	addi %r24, %r24, 480
	li %r10, 16384
	add %r27, %r27, %r10
	addi %r23, %r23, 1
	addi %r9, %r23, -22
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
	ld %r0, 1344(%r19)
	mtlr %r0
	ld %r20, 1288(%r19)
	ld %r21, 1296(%r19)
	ld %r23, 1304(%r19)
	ld %r24, 1312(%r19)
	ld %r25, 1320(%r19)
	ld %r26, 1328(%r19)
	ld %r27, 1336(%r19)
	ld %r19, 1280(%r19)
	blr
