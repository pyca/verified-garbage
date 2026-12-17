// The functions of `src/internal/vg_slhdsa_shake_xmsspk_128f.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmsspk_128f:
	mflr %r0
	std %r0, 1216(%r3)
	std %r19, 1152(%r3)
	std %r20, 1160(%r3)
	std %r21, 1168(%r3)
	std %r22, 1176(%r3)
	std %r23, 1184(%r3)
	std %r24, 1192(%r3)
	std %r25, 1200(%r3)
	std %r26, 1208(%r3)
	addi %r19, %r3, 0
	addi %r20, %r4, 0
	addi %r21, %r5, 0
	li %r12, 0
	li %r11, 15
	lbz %r9, 1984(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1856(%r19)
	stb %r9, 1857(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1985(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1858(%r19)
	stb %r9, 1859(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1986(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1860(%r19)
	stb %r9, 1861(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1987(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1862(%r19)
	stb %r9, 1863(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1988(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1864(%r19)
	stb %r9, 1865(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1989(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1866(%r19)
	stb %r9, 1867(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1990(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1868(%r19)
	stb %r9, 1869(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1991(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1870(%r19)
	stb %r9, 1871(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1992(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1872(%r19)
	stb %r9, 1873(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1993(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1874(%r19)
	stb %r9, 1875(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1994(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1876(%r19)
	stb %r9, 1877(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1995(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1878(%r19)
	stb %r9, 1879(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1996(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1880(%r19)
	stb %r9, 1881(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1997(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1882(%r19)
	stb %r9, 1883(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1998(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1884(%r19)
	stb %r9, 1885(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	lbz %r9, 1999(%r19)
	rldicl %r10, %r9, 60, 4
	and %r9, %r9, %r11
	stb %r10, 1886(%r19)
	stb %r9, 1887(%r19)
	add %r12, %r12, %r10
	add %r12, %r12, %r9
	li %r8, 480
	subf %r8, %r12, %r8
	rldicl %r10, %r8, 56, 8
	and %r10, %r10, %r11
	stb %r10, 1888(%r19)
	rldicl %r10, %r8, 60, 4
	and %r10, %r10, %r11
	stb %r10, 1889(%r19)
	and %r10, %r8, %r11
	stb %r10, 1890(%r19)
	li %r22, 0
20:
	li %r24, 15
	addi %r10, %r22, 0
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	li %r9, 0
	stw %r9, 3248(%r19)
	li %r9, 3252
	stwbrx %r20, %r19, %r9
	li %r9, 3256
	stwbrx %r10, %r19, %r9
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3264(%r19)
	ld %r7, 8(%r12)
	std %r7, 3272(%r19)
	subf %r8, %r11, %r24
	rldicl %r8, %r8, 1, 63
	li %r6, 0
	subf %r6, %r8, %r6
	xor %r8, %r11, %r24
	and %r8, %r8, %r6
	xor %r24, %r8, %r11
	addi %r10, %r22, 1
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	li %r9, 0
	stw %r9, 3376(%r19)
	li %r9, 3380
	stwbrx %r20, %r19, %r9
	li %r9, 3384
	stwbrx %r10, %r19, %r9
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3392(%r19)
	ld %r7, 8(%r12)
	std %r7, 3400(%r19)
	subf %r8, %r11, %r24
	rldicl %r8, %r8, 1, 63
	li %r6, 0
	subf %r6, %r8, %r6
	xor %r8, %r11, %r24
	and %r8, %r8, %r6
	xor %r24, %r8, %r11
	addi %r10, %r22, 2
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	li %r9, 0
	stw %r9, 3504(%r19)
	li %r9, 3508
	stwbrx %r20, %r19, %r9
	li %r9, 3512
	stwbrx %r10, %r19, %r9
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3520(%r19)
	ld %r7, 8(%r12)
	std %r7, 3528(%r19)
	subf %r8, %r11, %r24
	rldicl %r8, %r8, 1, 63
	li %r6, 0
	subf %r6, %r8, %r6
	xor %r8, %r11, %r24
	and %r8, %r8, %r6
	xor %r24, %r8, %r11
	addi %r10, %r22, 3
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	li %r9, 0
	stw %r9, 3632(%r19)
	li %r9, 3636
	stwbrx %r20, %r19, %r9
	li %r9, 3640
	stwbrx %r10, %r19, %r9
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3648(%r19)
	ld %r7, 8(%r12)
	std %r7, 3656(%r19)
	subf %r8, %r11, %r24
	rldicl %r8, %r8, 1, 63
	li %r6, 0
	subf %r6, %r8, %r6
	xor %r8, %r11, %r24
	and %r8, %r8, %r6
	xor %r24, %r8, %r11
	addi %r23, %r24, 0
	addi %r9, %r24, -15
	cmpldi %cr0, %r9, 0
	beq %cr0, 21f
22:
	li %r9, 3260
	stwbrx %r23, %r19, %r9
	li %r9, 3388
	stwbrx %r23, %r19, %r9
	li %r9, 3516
	stwbrx %r23, %r19, %r9
	li %r9, 3644
	stwbrx %r23, %r19, %r9
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 64
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	addi %r10, %r22, 0
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	subf %r8, %r11, %r23
	rldicl %r8, %r8, 1, 63
	cmpldi %cr0, %r8, 0
	beq %cr0, 23f
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3264(%r19)
	ld %r7, 8(%r12)
	std %r7, 3272(%r19)
23:
	addi %r10, %r22, 1
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	subf %r8, %r11, %r23
	rldicl %r8, %r8, 1, 63
	cmpldi %cr0, %r8, 0
	beq %cr0, 24f
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3392(%r19)
	ld %r7, 8(%r12)
	std %r7, 3400(%r19)
24:
	addi %r10, %r22, 2
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	subf %r8, %r11, %r23
	rldicl %r8, %r8, 1, 63
	cmpldi %cr0, %r8, 0
	beq %cr0, 25f
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3520(%r19)
	ld %r7, 8(%r12)
	std %r7, 3528(%r19)
25:
	addi %r10, %r22, 3
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	subf %r8, %r11, %r23
	rldicl %r8, %r8, 1, 63
	cmpldi %cr0, %r8, 0
	beq %cr0, 26f
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	ld %r7, 0(%r12)
	std %r7, 3648(%r19)
	ld %r7, 8(%r12)
	std %r7, 3656(%r19)
26:
	addi %r23, %r23, 1
	addi %r9, %r23, -15
	cmpldi %cr0, %r9, 0
	bne %cr0, 22b
21:
	addi %r10, %r22, 0
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r19
	ld %r7, 3264(%r19)
	std %r7, 3776(%r12)
	ld %r7, 3272(%r19)
	std %r7, 3784(%r12)
	addi %r10, %r22, 1
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r19
	ld %r7, 3392(%r19)
	std %r7, 3776(%r12)
	ld %r7, 3400(%r19)
	std %r7, 3784(%r12)
	addi %r10, %r22, 2
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r19
	ld %r7, 3520(%r19)
	std %r7, 3776(%r12)
	ld %r7, 3528(%r19)
	std %r7, 3784(%r12)
	addi %r10, %r22, 3
	li %r8, 34
	subf %r8, %r10, %r8
	rldicl %r8, %r8, 1, 63
	addi %r7, %r10, -34
	li %r6, 0
	subf %r6, %r8, %r6
	and %r7, %r7, %r6
	subf %r10, %r7, %r10
	add %r11, %r19, %r10
	lbz %r11, 1856(%r11)
	addi %r12, %r10, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r19
	ld %r7, 3648(%r19)
	std %r7, 3776(%r12)
	ld %r7, 3656(%r19)
	std %r7, 3784(%r12)
	addi %r22, %r22, 4
	addi %r9, %r22, -35
	rldicl %r9, %r9, 1, 63
	cmpldi %cr0, %r9, 0
	bne %cr0, 20b
	lis %r9, 256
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
	li %r5, 608
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	ld %r7, 3776(%r19)
	std %r7, 3264(%r19)
	ld %r7, 3784(%r19)
	std %r7, 3272(%r19)
	li %r25, 0
	addi %r26, %r20, 0
27:
	addi %r12, %r25, 0
	rldicr %r12, %r12, 4, 59
	add %r12, %r12, %r21
	addi %r12, %r12, 560
	li %r9, 1
	and %r9, %r26, %r9
	cmpldi %cr0, %r9, 0
	beq %cr0, 28f
	ld %r7, 3264(%r19)
	std %r7, 3280(%r19)
	ld %r7, 3272(%r19)
	std %r7, 3288(%r19)
	ld %r7, 0(%r12)
	std %r7, 3264(%r19)
	ld %r7, 8(%r12)
	std %r7, 3272(%r19)
	b 29f
28:
	ld %r7, 0(%r12)
	std %r7, 3280(%r19)
	ld %r7, 8(%r12)
	std %r7, 3288(%r19)
29:
	lis %r9, 512
	ori %r9, %r9, 0
	stw %r9, 3248(%r19)
	li %r9, 0
	stw %r9, 3252(%r19)
	addi %r10, %r25, 1
	li %r9, 3256
	stwbrx %r10, %r19, %r9
	rldicl %r26, %r26, 63, 1
	li %r9, 3260
	stwbrx %r26, %r19, %r9
	addi %r3, %r19, 3216
	li %r4, 128
	li %r5, 80
	addi %r6, %r3, 48
	addi %r7, %r19, 0
	bl {vg_slhdsa_shake_thash4_n16}
	addi %r25, %r25, 1
	addi %r9, %r25, -3
	cmpldi %cr0, %r9, 0
	bne %cr0, 27b
	ld %r7, 3264(%r19)
	std %r7, 1984(%r19)
	ld %r7, 3272(%r19)
	std %r7, 1992(%r19)
	ld %r0, 1216(%r19)
	mtlr %r0
	ld %r20, 1160(%r19)
	ld %r21, 1168(%r19)
	ld %r22, 1176(%r19)
	ld %r23, 1184(%r19)
	ld %r24, 1192(%r19)
	ld %r25, 1200(%r19)
	ld %r26, 1208(%r19)
	ld %r19, 1152(%r19)
	blr
