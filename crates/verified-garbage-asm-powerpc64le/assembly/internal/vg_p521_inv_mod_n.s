// The functions of `src/internal/vg_p521_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_inv_mod_n:
	mflr %r0
	std %r0, 3312(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 3640(%r3)
	li %r31, 84
	ld %r4, 136(%r3)
	std %r4, 1288(%r3)
	ld %r4, 144(%r3)
	std %r4, 1296(%r3)
	ld %r4, 152(%r3)
	std %r4, 1304(%r3)
	ld %r4, 160(%r3)
	std %r4, 1312(%r3)
	ld %r4, 168(%r3)
	std %r4, 1320(%r3)
	ld %r4, 176(%r3)
	std %r4, 1328(%r3)
	ld %r4, 184(%r3)
	std %r4, 1336(%r3)
	ld %r4, 192(%r3)
	std %r4, 1344(%r3)
	ld %r4, 200(%r3)
	std %r4, 1352(%r3)
	li %r4, 0
	std %r4, 1360(%r3)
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
	li %r4, 0
	std %r4, 1440(%r3)
	li %r4, 0
	std %r4, 1448(%r3)
	li %r4, 0
	std %r4, 1456(%r3)
	li %r4, 0
	std %r4, 1464(%r3)
	li %r4, 0
	std %r4, 1472(%r3)
	li %r4, 0
	std %r4, 1480(%r3)
	li %r4, 0
	std %r4, 1488(%r3)
	li %r4, 0
	std %r4, 1496(%r3)
	li %r4, 0
	std %r4, 1504(%r3)
	li %r4, 0
	std %r4, 1512(%r3)
	li %r4, 0
	std %r4, 1520(%r3)
	li %r4, 0
	std %r4, 1528(%r3)
	li %r4, 0
	std %r4, 1536(%r3)
	li %r4, 0
	std %r4, 1544(%r3)
	li %r4, 0
	std %r4, 1552(%r3)
	li %r4, 0
	std %r4, 1560(%r3)
	li %r4, 0
	std %r4, 1568(%r3)
	li %r4, 0
	std %r4, 1576(%r3)
	li %r4, 0
	std %r4, 1584(%r3)
	li %r4, 0
	std %r4, 1592(%r3)
	li %r4, 0
	std %r4, 1600(%r3)
	li %r4, 1
	std %r4, 1528(%r3)
20:
	ld %r4, 1288(%r3)
	std %r4, 3520(%r3)
	ld %r4, 1368(%r3)
	std %r4, 3528(%r3)
	ld %r11, 3640(%r3)
	li %r4, 1
	std %r4, 3608(%r3)
	std %r4, 3632(%r3)
	li %r4, 0
	std %r4, 3616(%r3)
	std %r4, 3624(%r3)
21:
	li %r12, 0
	ld %r8, 3520(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3528(%r3)
	rldicr %r9, %r9, 49, 14
	rldicl %r9, %r9, 15, 49
	rldicr %r0, %r0, 16, 47
	add %r9, %r9, %r0
	rldicr %r4, %r9, 63, 0
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r10, %r9, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r9
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r10, 62, 1
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r9, %r10, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r10
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r9, 61, 2
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r10, %r9, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r9
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r10, 60, 3
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r9, %r10, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r10
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r9, 59, 4
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r10, %r9, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r9
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r10, 58, 5
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r9, %r10, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r10
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r9, 57, 6
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r10, %r9, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r9
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r10, 56, 7
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r9, %r10, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r10
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r9, 55, 8
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r10, %r9, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r9
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r10, 54, 9
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r9, %r10, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r10
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r9, 53, 10
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r10, %r9, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r9
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r10, 52, 11
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r9, %r10, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r10
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r9, 51, 12
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r10, %r9, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r9
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r10, 50, 13
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r9, %r10, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r10
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	rldicr %r4, %r9, 49, 14
	addc %r0, %r4, %r11
	adde %r5, %r12, %r12
	add %r7, %r5, %r5
	subf %r5, %r5, %r12
	subfc %r6, %r4, %r12
	subfe %r6, %r12, %r12
	xor %r0, %r8, %r5
	subf %r0, %r5, %r0
	and %r0, %r0, %r6
	add %r10, %r9, %r0
	xor %r11, %r11, %r5
	subf %r11, %r5, %r11
	addi %r11, %r11, -2
	subf %r11, %r7, %r11
	xor %r7, %r8, %r9
	and %r7, %r7, %r5
	xor %r8, %r8, %r7
	add %r8, %r8, %r8
	or %r9, %r10, %r10
	lis %r7, 8192
	ori %r7, %r7, 8192
	rldicr %r7, %r7, 32, 31
	oris %r7, %r7, 16384
	add %r8, %r8, %r7
	add %r9, %r9, %r7
	rldicl %r4, %r8, 17, 47
	addi %r4, %r4, -16384
	rldicr %r8, %r8, 17, 46
	rldicl %r8, %r8, 16, 48
	addi %r8, %r8, -16384
	rldicl %r6, %r9, 17, 47
	addi %r6, %r6, -16384
	rldicr %r9, %r9, 17, 46
	rldicl %r9, %r9, 16, 48
	addi %r9, %r9, -16384
	ld %r5, 3520(%r3)
	ld %r7, 3528(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3520(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3528(%r3)
	ld %r5, 3608(%r3)
	ld %r7, 3624(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3608(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3624(%r3)
	ld %r5, 3616(%r3)
	ld %r7, 3632(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3616(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3632(%r3)
	addi %r31, %r31, -1
	li %r0, 3
	and %r0, %r31, %r0
	cmpldi %cr0, %r0, 0
	bne %cr0, 21b
	std %r11, 3640(%r3)
	ld %r5, 3608(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3616(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 1288(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1368(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3520(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1296(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1376(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3528(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1304(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1384(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3536(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1312(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1392(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3544(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1320(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1400(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3552(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1328(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1408(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3560(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1336(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1416(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3568(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1344(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1424(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3576(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1352(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1432(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3584(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1360(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1440(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3592(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3520(%r3)
	ld %r0, 3528(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1608(%r3)
	ld %r4, 3528(%r3)
	ld %r0, 3536(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1616(%r3)
	ld %r4, 3536(%r3)
	ld %r0, 3544(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1624(%r3)
	ld %r4, 3544(%r3)
	ld %r0, 3552(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1632(%r3)
	ld %r4, 3552(%r3)
	ld %r0, 3560(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1640(%r3)
	ld %r4, 3560(%r3)
	ld %r0, 3568(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1648(%r3)
	ld %r4, 3568(%r3)
	ld %r0, 3576(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1656(%r3)
	ld %r4, 3576(%r3)
	ld %r0, 3584(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1664(%r3)
	ld %r4, 3584(%r3)
	ld %r0, 3592(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1672(%r3)
	ld %r4, 3592(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1680(%r3)
	ld %r5, 3624(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3632(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 1288(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1368(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3520(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1296(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1376(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3528(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1304(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1384(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3536(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1312(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1392(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3544(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1320(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1400(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3552(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1328(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1408(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3560(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1336(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1416(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3568(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1344(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1424(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3576(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1352(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1432(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3584(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1360(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1440(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3592(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3520(%r3)
	ld %r0, 3528(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1688(%r3)
	ld %r4, 3528(%r3)
	ld %r0, 3536(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1696(%r3)
	ld %r4, 3536(%r3)
	ld %r0, 3544(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1704(%r3)
	ld %r4, 3544(%r3)
	ld %r0, 3552(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1712(%r3)
	ld %r4, 3552(%r3)
	ld %r0, 3560(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1720(%r3)
	ld %r4, 3560(%r3)
	ld %r0, 3568(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1728(%r3)
	ld %r4, 3568(%r3)
	ld %r0, 3576(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1736(%r3)
	ld %r4, 3576(%r3)
	ld %r0, 3584(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1744(%r3)
	ld %r4, 3584(%r3)
	ld %r0, 3592(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1752(%r3)
	ld %r4, 3592(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1760(%r3)
	ld %r4, 1608(%r3)
	std %r4, 1288(%r3)
	ld %r4, 1616(%r3)
	std %r4, 1296(%r3)
	ld %r4, 1624(%r3)
	std %r4, 1304(%r3)
	ld %r4, 1632(%r3)
	std %r4, 1312(%r3)
	ld %r4, 1640(%r3)
	std %r4, 1320(%r3)
	ld %r4, 1648(%r3)
	std %r4, 1328(%r3)
	ld %r4, 1656(%r3)
	std %r4, 1336(%r3)
	ld %r4, 1664(%r3)
	std %r4, 1344(%r3)
	ld %r4, 1672(%r3)
	std %r4, 1352(%r3)
	ld %r4, 1680(%r3)
	std %r4, 1360(%r3)
	ld %r4, 1688(%r3)
	std %r4, 1368(%r3)
	ld %r4, 1696(%r3)
	std %r4, 1376(%r3)
	ld %r4, 1704(%r3)
	std %r4, 1384(%r3)
	ld %r4, 1712(%r3)
	std %r4, 1392(%r3)
	ld %r4, 1720(%r3)
	std %r4, 1400(%r3)
	ld %r4, 1728(%r3)
	std %r4, 1408(%r3)
	ld %r4, 1736(%r3)
	std %r4, 1416(%r3)
	ld %r4, 1744(%r3)
	std %r4, 1424(%r3)
	ld %r4, 1752(%r3)
	std %r4, 1432(%r3)
	ld %r4, 1760(%r3)
	std %r4, 1440(%r3)
	ld %r5, 3608(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3616(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 1448(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1528(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3520(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1456(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1536(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3528(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1464(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1544(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3536(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1472(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1552(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3544(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1480(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1560(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3552(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1488(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1568(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3560(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1496(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1576(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3568(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1504(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1584(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3576(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1512(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1592(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3584(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1520(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1600(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3592(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3520(%r3)
	lis %r5, 7471
	ori %r5, %r5, 23757
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 31145
	ori %r5, %r5, 38343
	mulld %r5, %r4, %r5
	ld %r4, 3592(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3600(%r3)
	li %r7, 0
	ld %r4, 136(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3520(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3520(%r3)
	ld %r4, 144(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3528(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3528(%r3)
	ld %r4, 152(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3536(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3536(%r3)
	ld %r4, 160(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3544(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3544(%r3)
	ld %r4, 168(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3552(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3552(%r3)
	ld %r4, 176(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3560(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3560(%r3)
	ld %r4, 184(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3568(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3568(%r3)
	ld %r4, 192(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3576(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3576(%r3)
	ld %r4, 200(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3584(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3584(%r3)
	ld %r4, 3592(%r3)
	addc %r4, %r4, %r7
	std %r4, 3592(%r3)
	ld %r4, 3600(%r3)
	addze %r4, %r4
	std %r4, 3600(%r3)
	ld %r4, 3528(%r3)
	std %r4, 1608(%r3)
	ld %r4, 3536(%r3)
	std %r4, 1616(%r3)
	ld %r4, 3544(%r3)
	std %r4, 1624(%r3)
	ld %r4, 3552(%r3)
	std %r4, 1632(%r3)
	ld %r4, 3560(%r3)
	std %r4, 1640(%r3)
	ld %r4, 3568(%r3)
	std %r4, 1648(%r3)
	ld %r4, 3576(%r3)
	std %r4, 1656(%r3)
	ld %r4, 3584(%r3)
	std %r4, 1664(%r3)
	ld %r4, 3592(%r3)
	std %r4, 1672(%r3)
	ld %r4, 3600(%r3)
	std %r4, 1680(%r3)
	ld %r5, 3624(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3632(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 1448(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1528(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3520(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1456(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1536(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3528(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1464(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1544(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3536(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1472(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1552(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3544(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1480(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1560(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3552(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1488(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1568(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3560(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1496(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1576(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3568(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1504(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1584(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3576(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1512(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1592(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3584(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1520(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1600(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3592(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3520(%r3)
	lis %r5, 7471
	ori %r5, %r5, 23757
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 31145
	ori %r5, %r5, 38343
	mulld %r5, %r4, %r5
	ld %r4, 3592(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3600(%r3)
	li %r7, 0
	ld %r4, 136(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3520(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3520(%r3)
	ld %r4, 144(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3528(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3528(%r3)
	ld %r4, 152(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3536(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3536(%r3)
	ld %r4, 160(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3544(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3544(%r3)
	ld %r4, 168(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3552(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3552(%r3)
	ld %r4, 176(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3560(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3560(%r3)
	ld %r4, 184(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3568(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3568(%r3)
	ld %r4, 192(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3576(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3576(%r3)
	ld %r4, 200(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3584(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3584(%r3)
	ld %r4, 3592(%r3)
	addc %r4, %r4, %r7
	std %r4, 3592(%r3)
	ld %r4, 3600(%r3)
	addze %r4, %r4
	std %r4, 3600(%r3)
	ld %r4, 3528(%r3)
	std %r4, 1528(%r3)
	ld %r4, 3536(%r3)
	std %r4, 1536(%r3)
	ld %r4, 3544(%r3)
	std %r4, 1544(%r3)
	ld %r4, 3552(%r3)
	std %r4, 1552(%r3)
	ld %r4, 3560(%r3)
	std %r4, 1560(%r3)
	ld %r4, 3568(%r3)
	std %r4, 1568(%r3)
	ld %r4, 3576(%r3)
	std %r4, 1576(%r3)
	ld %r4, 3584(%r3)
	std %r4, 1584(%r3)
	ld %r4, 3592(%r3)
	std %r4, 1592(%r3)
	ld %r4, 3600(%r3)
	std %r4, 1600(%r3)
	ld %r4, 1608(%r3)
	std %r4, 1448(%r3)
	ld %r4, 1616(%r3)
	std %r4, 1456(%r3)
	ld %r4, 1624(%r3)
	std %r4, 1464(%r3)
	ld %r4, 1632(%r3)
	std %r4, 1472(%r3)
	ld %r4, 1640(%r3)
	std %r4, 1480(%r3)
	ld %r4, 1648(%r3)
	std %r4, 1488(%r3)
	ld %r4, 1656(%r3)
	std %r4, 1496(%r3)
	ld %r4, 1664(%r3)
	std %r4, 1504(%r3)
	ld %r4, 1672(%r3)
	std %r4, 1512(%r3)
	ld %r4, 1680(%r3)
	std %r4, 1520(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 1520(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 136(%r3)
	and %r4, %r4, %r8
	ld %r5, 1448(%r3)
	addc %r5, %r5, %r4
	std %r5, 1448(%r3)
	ld %r4, 144(%r3)
	and %r4, %r4, %r8
	ld %r5, 1456(%r3)
	adde %r5, %r5, %r4
	std %r5, 1456(%r3)
	ld %r4, 152(%r3)
	and %r4, %r4, %r8
	ld %r5, 1464(%r3)
	adde %r5, %r5, %r4
	std %r5, 1464(%r3)
	ld %r4, 160(%r3)
	and %r4, %r4, %r8
	ld %r5, 1472(%r3)
	adde %r5, %r5, %r4
	std %r5, 1472(%r3)
	ld %r4, 168(%r3)
	and %r4, %r4, %r8
	ld %r5, 1480(%r3)
	adde %r5, %r5, %r4
	std %r5, 1480(%r3)
	ld %r4, 176(%r3)
	and %r4, %r4, %r8
	ld %r5, 1488(%r3)
	adde %r5, %r5, %r4
	std %r5, 1488(%r3)
	ld %r4, 184(%r3)
	and %r4, %r4, %r8
	ld %r5, 1496(%r3)
	adde %r5, %r5, %r4
	std %r5, 1496(%r3)
	ld %r4, 192(%r3)
	and %r4, %r4, %r8
	ld %r5, 1504(%r3)
	adde %r5, %r5, %r4
	std %r5, 1504(%r3)
	ld %r4, 200(%r3)
	and %r4, %r4, %r8
	ld %r5, 1512(%r3)
	adde %r5, %r5, %r4
	std %r5, 1512(%r3)
	ld %r5, 1520(%r3)
	addze %r5, %r5
	std %r5, 1520(%r3)
	li %r12, 0
	ld %r4, 136(%r3)
	ld %r5, 1448(%r3)
	subfc %r5, %r4, %r5
	std %r5, 1448(%r3)
	ld %r4, 144(%r3)
	ld %r5, 1456(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1456(%r3)
	ld %r4, 152(%r3)
	ld %r5, 1464(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1464(%r3)
	ld %r4, 160(%r3)
	ld %r5, 1472(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1472(%r3)
	ld %r4, 168(%r3)
	ld %r5, 1480(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1480(%r3)
	ld %r4, 176(%r3)
	ld %r5, 1488(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1488(%r3)
	ld %r4, 184(%r3)
	ld %r5, 1496(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1496(%r3)
	ld %r4, 192(%r3)
	ld %r5, 1504(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1504(%r3)
	ld %r4, 200(%r3)
	ld %r5, 1512(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1512(%r3)
	ld %r5, 1520(%r3)
	subfe %r5, %r12, %r5
	std %r5, 1520(%r3)
	ld %r4, 1520(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 136(%r3)
	and %r4, %r4, %r8
	ld %r5, 1448(%r3)
	addc %r5, %r5, %r4
	std %r5, 1448(%r3)
	ld %r4, 144(%r3)
	and %r4, %r4, %r8
	ld %r5, 1456(%r3)
	adde %r5, %r5, %r4
	std %r5, 1456(%r3)
	ld %r4, 152(%r3)
	and %r4, %r4, %r8
	ld %r5, 1464(%r3)
	adde %r5, %r5, %r4
	std %r5, 1464(%r3)
	ld %r4, 160(%r3)
	and %r4, %r4, %r8
	ld %r5, 1472(%r3)
	adde %r5, %r5, %r4
	std %r5, 1472(%r3)
	ld %r4, 168(%r3)
	and %r4, %r4, %r8
	ld %r5, 1480(%r3)
	adde %r5, %r5, %r4
	std %r5, 1480(%r3)
	ld %r4, 176(%r3)
	and %r4, %r4, %r8
	ld %r5, 1488(%r3)
	adde %r5, %r5, %r4
	std %r5, 1488(%r3)
	ld %r4, 184(%r3)
	and %r4, %r4, %r8
	ld %r5, 1496(%r3)
	adde %r5, %r5, %r4
	std %r5, 1496(%r3)
	ld %r4, 192(%r3)
	and %r4, %r4, %r8
	ld %r5, 1504(%r3)
	adde %r5, %r5, %r4
	std %r5, 1504(%r3)
	ld %r4, 200(%r3)
	and %r4, %r4, %r8
	ld %r5, 1512(%r3)
	adde %r5, %r5, %r4
	std %r5, 1512(%r3)
	ld %r5, 1520(%r3)
	addze %r5, %r5
	std %r5, 1520(%r3)
	ld %r4, 1360(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	lis %r4, -14638
	ori %r4, %r4, 1738
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 29794
	ori %r4, %r4, 61268
	lis %r5, -2915
	ori %r5, %r5, 45140
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 7381
	ori %r5, %r5, 29877
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1608(%r3)
	lis %r4, -22131
	ori %r4, %r4, 29098
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 11104
	ori %r4, %r4, 19403
	lis %r5, -28120
	ori %r5, %r5, 22542
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 24123
	ori %r5, %r5, 64482
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1616(%r3)
	lis %r4, -15241
	ori %r4, %r4, 38776
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 4509
	ori %r4, %r4, 3452
	lis %r5, -17580
	ori %r5, %r5, 27088
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 58732
	ori %r5, %r5, 38995
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1624(%r3)
	lis %r4, -25718
	ori %r4, %r4, 13607
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 36669
	ori %r4, %r4, 56656
	lis %r5, -18948
	ori %r5, %r5, 21084
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 12273
	ori %r5, %r5, 47386
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1632(%r3)
	lis %r4, -21912
	ori %r4, %r4, 6899
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 37580
	ori %r4, %r4, 32846
	lis %r5, 21911
	ori %r5, %r5, 58636
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 27955
	ori %r5, %r5, 32683
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1640(%r3)
	lis %r4, 27832
	ori %r4, %r4, 59065
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 11966
	ori %r4, %r4, 59924
	lis %r5, -27833
	ori %r5, %r5, 6470
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 53569
	ori %r5, %r5, 5611
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1648(%r3)
	lis %r4, 28566
	ori %r4, %r4, 28305
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 31238
	ori %r4, %r4, 54447
	lis %r5, -28567
	ori %r5, %r5, 37230
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 34297
	ori %r5, %r5, 11088
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1656(%r3)
	lis %r4, 16325
	ori %r4, %r4, 63282
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 7405
	ori %r4, %r4, 61686
	lis %r5, -16326
	ori %r5, %r5, 2253
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 58130
	ori %r5, %r5, 3849
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1664(%r3)
	lis %r4, 0
	ori %r4, %r4, 0
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 0
	ori %r4, %r4, 452
	lis %r5, 0
	ori %r5, %r5, 0
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 0
	ori %r5, %r5, 59
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1672(%r3)
	li %r4, 2152
	li %r5, 1448
	li %r6, 1608
	bl {vg_p521_mul_mod_n}
	ld %r0, 3312(%r3)
	mtlr %r0
	blr
