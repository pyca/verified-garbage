// The functions of `src/internal/vg_slhdsa_shake_forspk_128f.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_forspk_128f:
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
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2048(%r19)
	lbz %r9, 1792(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1793(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1794(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 52, 12
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2056(%r19)
	lbz %r9, 1793(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1794(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1795(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 50, 14
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2064(%r19)
	lbz %r9, 1794(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1795(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1796(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 48, 16
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2072(%r19)
	lbz %r9, 1795(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1796(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1797(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2080(%r19)
	lbz %r9, 1795(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1796(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1797(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 52, 12
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2088(%r19)
	lbz %r9, 1796(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1797(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1798(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 50, 14
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2096(%r19)
	lbz %r9, 1797(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1798(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1799(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 48, 16
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2104(%r19)
	lbz %r9, 1798(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1799(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1800(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2112(%r19)
	lbz %r9, 1798(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1799(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1800(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 52, 12
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2120(%r19)
	lbz %r9, 1799(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1800(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1801(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 50, 14
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2128(%r19)
	lbz %r9, 1800(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1801(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1802(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 48, 16
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2136(%r19)
	lbz %r9, 1801(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1802(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1803(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2144(%r19)
	lbz %r9, 1801(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1802(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1803(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 52, 12
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2152(%r19)
	lbz %r9, 1802(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1803(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1804(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 50, 14
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2160(%r19)
	lbz %r9, 1803(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1804(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1805(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 48, 16
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2168(%r19)
	lbz %r9, 1804(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1805(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1806(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2176(%r19)
	lbz %r9, 1804(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1805(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1806(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 52, 12
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2184(%r19)
	lbz %r9, 1805(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1806(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1807(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 50, 14
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2192(%r19)
	lbz %r9, 1806(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1807(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1808(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 48, 16
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2200(%r19)
	lbz %r9, 1807(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1808(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1809(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2208(%r19)
	lbz %r9, 1807(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1808(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1809(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 52, 12
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2216(%r19)
	lbz %r9, 1808(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1809(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1810(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 50, 14
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2224(%r19)
	lbz %r9, 1809(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1810(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1811(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 48, 16
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2232(%r19)
	lbz %r9, 1810(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1811(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1812(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2240(%r19)
	lbz %r9, 1810(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1811(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1812(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 52, 12
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2248(%r19)
	lbz %r9, 1811(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1812(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1813(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 50, 14
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2256(%r19)
	lbz %r9, 1812(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1813(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1814(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 48, 16
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2264(%r19)
	lbz %r9, 1813(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1814(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1815(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2272(%r19)
	lbz %r9, 1813(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1814(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1815(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 52, 12
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2280(%r19)
	lbz %r9, 1814(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1815(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1816(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 50, 14
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2288(%r19)
	lbz %r9, 1815(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1816(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1817(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 48, 16
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2296(%r19)
	lbz %r9, 1816(%r19)
	rldicr %r9, %r9, 16, 47
	lbz %r10, 1817(%r19)
	rldicr %r10, %r10, 8, 55
	or %r9, %r9, %r10
	lbz %r10, 1818(%r19)
	or %r9, %r9, %r10
	rldicl %r9, %r9, 46, 18
	li %r10, 63
	and %r9, %r9, %r10
	std %r9, 2304(%r19)
	li %r22, 0
20:
	addi %r10, %r22, 0
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	rldicr %r11, %r10, 3, 60
	add %r11, %r11, %r19
	ld %r11, 2048(%r11)
	rldicr %r8, %r10, 6, 57
	add %r24, %r11, %r8
	li %r8, 112
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3248(%r19)
	li %r9, 3252
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3256(%r19)
	li %r9, 3260
	stwbrx %r24, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3264(%r19)
	ld %r7, 8(%r12)
	std %r7, 3272(%r19)
	addi %r10, %r22, 1
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	rldicr %r11, %r10, 3, 60
	add %r11, %r11, %r19
	ld %r11, 2048(%r11)
	rldicr %r8, %r10, 6, 57
	add %r25, %r11, %r8
	li %r8, 112
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3376(%r19)
	li %r9, 3380
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3384(%r19)
	li %r9, 3388
	stwbrx %r25, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3392(%r19)
	ld %r7, 8(%r12)
	std %r7, 3400(%r19)
	addi %r10, %r22, 2
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	rldicr %r11, %r10, 3, 60
	add %r11, %r11, %r19
	ld %r11, 2048(%r11)
	rldicr %r8, %r10, 6, 57
	add %r26, %r11, %r8
	li %r8, 112
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3504(%r19)
	li %r9, 3508
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3512(%r19)
	li %r9, 3516
	stwbrx %r26, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3520(%r19)
	ld %r7, 8(%r12)
	std %r7, 3528(%r19)
	addi %r10, %r22, 3
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	rldicr %r11, %r10, 3, 60
	add %r11, %r11, %r19
	ld %r11, 2048(%r11)
	rldicr %r8, %r10, 6, 57
	add %r27, %r11, %r8
	li %r8, 112
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	lis %r9, 768
	ori %r9, %r9, 0
	stw %r9, 3632(%r19)
	li %r9, 3636
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3640(%r19)
	li %r9, 3644
	stwbrx %r27, %r19, %r9
	ld %r7, 0(%r12)
	std %r7, 3648(%r19)
	ld %r7, 8(%r12)
	std %r7, 3656(%r19)
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 64
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	li %r23, 0
21:
	addi %r10, %r22, 0
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	li %r8, 112
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	addi %r8, %r23, 0
	rldicr %r8, %r8, 4, 59
	add %r12, %r12, %r8
	addi %r12, %r12, 16
	li %r9, 1
	and %r9, %r24, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 22f
	ld %r7, 3264(%r19)
	std %r7, 3280(%r19)
	ld %r7, 3272(%r19)
	std %r7, 3288(%r19)
	ld %r7, 0(%r12)
	std %r7, 3264(%r19)
	ld %r7, 8(%r12)
	std %r7, 3272(%r19)
	b 23f
22:
	ld %r7, 0(%r12)
	std %r7, 3280(%r19)
	ld %r7, 8(%r12)
	std %r7, 3288(%r19)
23:
	rldicl %r24, %r24, 63, 1
	addi %r10, %r23, 1
	li %r9, 3256
	stwbrx %r10, %r19, %r9
	li %r9, 3260
	stwbrx %r24, %r19, %r9
	addi %r10, %r22, 1
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	li %r8, 112
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	addi %r8, %r23, 0
	rldicr %r8, %r8, 4, 59
	add %r12, %r12, %r8
	addi %r12, %r12, 16
	li %r9, 1
	and %r9, %r25, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 24f
	ld %r7, 3392(%r19)
	std %r7, 3408(%r19)
	ld %r7, 3400(%r19)
	std %r7, 3416(%r19)
	ld %r7, 0(%r12)
	std %r7, 3392(%r19)
	ld %r7, 8(%r12)
	std %r7, 3400(%r19)
	b 25f
24:
	ld %r7, 0(%r12)
	std %r7, 3408(%r19)
	ld %r7, 8(%r12)
	std %r7, 3416(%r19)
25:
	rldicl %r25, %r25, 63, 1
	addi %r10, %r23, 1
	li %r9, 3384
	stwbrx %r10, %r19, %r9
	li %r9, 3388
	stwbrx %r25, %r19, %r9
	addi %r10, %r22, 2
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	li %r8, 112
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	addi %r8, %r23, 0
	rldicr %r8, %r8, 4, 59
	add %r12, %r12, %r8
	addi %r12, %r12, 16
	li %r9, 1
	and %r9, %r26, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 26f
	ld %r7, 3520(%r19)
	std %r7, 3536(%r19)
	ld %r7, 3528(%r19)
	std %r7, 3544(%r19)
	ld %r7, 0(%r12)
	std %r7, 3520(%r19)
	ld %r7, 8(%r12)
	std %r7, 3528(%r19)
	b 27f
26:
	ld %r7, 0(%r12)
	std %r7, 3536(%r19)
	ld %r7, 8(%r12)
	std %r7, 3544(%r19)
27:
	rldicl %r26, %r26, 63, 1
	addi %r10, %r23, 1
	li %r9, 3512
	stwbrx %r10, %r19, %r9
	li %r9, 3516
	stwbrx %r26, %r19, %r9
	addi %r10, %r22, 3
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	li %r8, 112
	mulld %r12, %r10, %r8
	add %r12, %r12, %r21
	addi %r8, %r23, 0
	rldicr %r8, %r8, 4, 59
	add %r12, %r12, %r8
	addi %r12, %r12, 16
	li %r9, 1
	and %r9, %r27, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 28f
	ld %r7, 3648(%r19)
	std %r7, 3664(%r19)
	ld %r7, 3656(%r19)
	std %r7, 3672(%r19)
	ld %r7, 0(%r12)
	std %r7, 3648(%r19)
	ld %r7, 8(%r12)
	std %r7, 3656(%r19)
	b 29f
28:
	ld %r7, 0(%r12)
	std %r7, 3664(%r19)
	ld %r7, 8(%r12)
	std %r7, 3672(%r19)
29:
	rldicl %r27, %r27, 63, 1
	addi %r10, %r23, 1
	li %r9, 3640
	stwbrx %r10, %r19, %r9
	li %r9, 3644
	stwbrx %r27, %r19, %r9
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 80
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	addi %r23, %r23, 1
	addi %r9, %r23, -6
	cmpldi %cr0, %r9, 0
	bne %cr0, 21b
	addi %r10, %r22, 0
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	addi %r11, %r10, 0
	rldicr %r11, %r11, 4, 59
	add %r11, %r11, %r19
	ld %r7, 3264(%r19)
	std %r7, 3776(%r11)
	ld %r7, 3272(%r19)
	std %r7, 3784(%r11)
	addi %r10, %r22, 1
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	addi %r11, %r10, 0
	rldicr %r11, %r11, 4, 59
	add %r11, %r11, %r19
	ld %r7, 3392(%r19)
	std %r7, 3776(%r11)
	ld %r7, 3400(%r19)
	std %r7, 3784(%r11)
	addi %r10, %r22, 2
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	addi %r11, %r10, 0
	rldicr %r11, %r11, 4, 59
	add %r11, %r11, %r19
	ld %r7, 3520(%r19)
	std %r7, 3776(%r11)
	ld %r7, 3528(%r19)
	std %r7, 3784(%r11)
	addi %r10, %r22, 3
	li %r8, 32
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -32
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	addi %r11, %r10, 0
	rldicr %r11, %r11, 4, 59
	add %r11, %r11, %r19
	ld %r7, 3648(%r19)
	std %r7, 3776(%r11)
	ld %r7, 3656(%r19)
	std %r7, 3784(%r11)
	addi %r22, %r22, 4
	addi %r9, %r22, -33
	rldicl %r9, %r9, 1, 63
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	lis %r9, 1024
	ori %r9, %r9, 0
	stw %r9, 3760(%r19)
	li %r9, 3764
	stwbrx %r20, %r19, %r9
	li %r9, 0
	stw %r9, 3768(%r19)
	li %r9, 0
	stw %r9, 3772(%r19)
	addi %r3, %r19, 3728
	li %r4, 2208
	li %r5, 576
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	ld %r7, 3776(%r19)
	std %r7, 1984(%r19)
	ld %r7, 3784(%r19)
	std %r7, 1992(%r19)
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
