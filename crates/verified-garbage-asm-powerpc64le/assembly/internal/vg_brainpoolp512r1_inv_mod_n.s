// The functions of `src/internal/vg_brainpoolp512r1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_mod_n:
	mflr %r0
	std %r0, 2952(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 3696(%r3)
	li %r31, 80
	ld %r4, 128(%r3)
	std %r4, 1152(%r3)
	ld %r4, 136(%r3)
	std %r4, 1160(%r3)
	ld %r4, 144(%r3)
	std %r4, 1168(%r3)
	ld %r4, 152(%r3)
	std %r4, 1176(%r3)
	ld %r4, 160(%r3)
	std %r4, 1184(%r3)
	ld %r4, 168(%r3)
	std %r4, 1192(%r3)
	ld %r4, 176(%r3)
	std %r4, 1200(%r3)
	ld %r4, 184(%r3)
	std %r4, 1208(%r3)
	li %r4, 0
	std %r4, 1216(%r3)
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
	li %r4, 0
	std %r4, 1288(%r3)
	li %r4, 0
	std %r4, 1296(%r3)
	li %r4, 0
	std %r4, 1304(%r3)
	li %r4, 0
	std %r4, 1312(%r3)
	li %r4, 0
	std %r4, 1320(%r3)
	li %r4, 0
	std %r4, 1328(%r3)
	li %r4, 0
	std %r4, 1336(%r3)
	li %r4, 0
	std %r4, 1344(%r3)
	li %r4, 0
	std %r4, 1352(%r3)
	li %r4, 0
	std %r4, 1360(%r3)
	li %r4, 0
	std %r4, 1368(%r3)
	li %r4, 0
	std %r4, 1376(%r3)
	li %r4, 0
	std %r4, 1384(%r3)
	li %r4, 0
	std %r4, 1392(%r3)
	li %r4, 0
	std %r4, 1400(%r3)
	li %r4, 0
	std %r4, 1408(%r3)
	li %r4, 0
	std %r4, 1416(%r3)
	li %r4, 0
	std %r4, 1424(%r3)
	li %r4, 0
	std %r4, 1432(%r3)
	li %r4, 1
	std %r4, 1368(%r3)
20:
	ld %r4, 1152(%r3)
	std %r4, 3584(%r3)
	ld %r4, 1224(%r3)
	std %r4, 3592(%r3)
	ld %r11, 3696(%r3)
	li %r4, 1
	std %r4, 3664(%r3)
	std %r4, 3688(%r3)
	li %r4, 0
	std %r4, 3672(%r3)
	std %r4, 3680(%r3)
21:
	li %r12, 0
	ld %r8, 3584(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3592(%r3)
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
	ld %r5, 3584(%r3)
	ld %r7, 3592(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3584(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3592(%r3)
	ld %r5, 3664(%r3)
	ld %r7, 3680(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3664(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3680(%r3)
	ld %r5, 3672(%r3)
	ld %r7, 3688(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3672(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3688(%r3)
	addi %r31, %r31, -1
	li %r0, 3
	and %r0, %r31, %r0
	cmpldi %cr0, %r0, 0
	bne %cr0, 21b
	std %r11, 3696(%r3)
	ld %r5, 3664(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3672(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 1152(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1224(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3584(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1160(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1232(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3592(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1168(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1240(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3600(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1176(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1248(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3608(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1184(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1256(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3616(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1192(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1264(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3624(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1200(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1272(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3632(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1208(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1280(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3640(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1216(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1288(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3648(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3584(%r3)
	ld %r0, 3592(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1440(%r3)
	ld %r4, 3592(%r3)
	ld %r0, 3600(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1448(%r3)
	ld %r4, 3600(%r3)
	ld %r0, 3608(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1456(%r3)
	ld %r4, 3608(%r3)
	ld %r0, 3616(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1464(%r3)
	ld %r4, 3616(%r3)
	ld %r0, 3624(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1472(%r3)
	ld %r4, 3624(%r3)
	ld %r0, 3632(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1480(%r3)
	ld %r4, 3632(%r3)
	ld %r0, 3640(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1488(%r3)
	ld %r4, 3640(%r3)
	ld %r0, 3648(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1496(%r3)
	ld %r4, 3648(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1504(%r3)
	ld %r5, 3680(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3688(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 1152(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1224(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3584(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1160(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1232(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3592(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1168(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1240(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3600(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1176(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1248(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3608(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1184(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1256(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3616(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1192(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1264(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3624(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1200(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1272(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3632(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1208(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1280(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3640(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1216(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1288(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3648(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3584(%r3)
	ld %r0, 3592(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1512(%r3)
	ld %r4, 3592(%r3)
	ld %r0, 3600(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1520(%r3)
	ld %r4, 3600(%r3)
	ld %r0, 3608(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1528(%r3)
	ld %r4, 3608(%r3)
	ld %r0, 3616(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1536(%r3)
	ld %r4, 3616(%r3)
	ld %r0, 3624(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1544(%r3)
	ld %r4, 3624(%r3)
	ld %r0, 3632(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1552(%r3)
	ld %r4, 3632(%r3)
	ld %r0, 3640(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1560(%r3)
	ld %r4, 3640(%r3)
	ld %r0, 3648(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1568(%r3)
	ld %r4, 3648(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1576(%r3)
	ld %r4, 1440(%r3)
	std %r4, 1152(%r3)
	ld %r4, 1448(%r3)
	std %r4, 1160(%r3)
	ld %r4, 1456(%r3)
	std %r4, 1168(%r3)
	ld %r4, 1464(%r3)
	std %r4, 1176(%r3)
	ld %r4, 1472(%r3)
	std %r4, 1184(%r3)
	ld %r4, 1480(%r3)
	std %r4, 1192(%r3)
	ld %r4, 1488(%r3)
	std %r4, 1200(%r3)
	ld %r4, 1496(%r3)
	std %r4, 1208(%r3)
	ld %r4, 1504(%r3)
	std %r4, 1216(%r3)
	ld %r4, 1512(%r3)
	std %r4, 1224(%r3)
	ld %r4, 1520(%r3)
	std %r4, 1232(%r3)
	ld %r4, 1528(%r3)
	std %r4, 1240(%r3)
	ld %r4, 1536(%r3)
	std %r4, 1248(%r3)
	ld %r4, 1544(%r3)
	std %r4, 1256(%r3)
	ld %r4, 1552(%r3)
	std %r4, 1264(%r3)
	ld %r4, 1560(%r3)
	std %r4, 1272(%r3)
	ld %r4, 1568(%r3)
	std %r4, 1280(%r3)
	ld %r4, 1576(%r3)
	std %r4, 1288(%r3)
	ld %r5, 3664(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3672(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 1296(%r3)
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
	std %r9, 3584(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1304(%r3)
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
	std %r9, 3592(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1312(%r3)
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
	std %r9, 3600(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1320(%r3)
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
	std %r9, 3608(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1328(%r3)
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
	std %r9, 3616(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1336(%r3)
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
	std %r9, 3624(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1344(%r3)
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
	std %r9, 3632(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1352(%r3)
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
	std %r9, 3640(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1360(%r3)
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
	std %r9, 3648(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3584(%r3)
	lis %r5, -21175
	ori %r5, %r5, 21535
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 3867
	ori %r5, %r5, 28711
	mulld %r5, %r4, %r5
	ld %r4, 3648(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3656(%r3)
	li %r7, 0
	ld %r4, 128(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3584(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3584(%r3)
	ld %r4, 136(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3592(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3592(%r3)
	ld %r4, 144(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3600(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3600(%r3)
	ld %r4, 152(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3608(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3608(%r3)
	ld %r4, 160(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3616(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3616(%r3)
	ld %r4, 168(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3624(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3624(%r3)
	ld %r4, 176(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3632(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3632(%r3)
	ld %r4, 184(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3640(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3640(%r3)
	ld %r4, 3648(%r3)
	addc %r4, %r4, %r7
	std %r4, 3648(%r3)
	ld %r4, 3656(%r3)
	addze %r4, %r4
	std %r4, 3656(%r3)
	ld %r4, 3592(%r3)
	std %r4, 1440(%r3)
	ld %r4, 3600(%r3)
	std %r4, 1448(%r3)
	ld %r4, 3608(%r3)
	std %r4, 1456(%r3)
	ld %r4, 3616(%r3)
	std %r4, 1464(%r3)
	ld %r4, 3624(%r3)
	std %r4, 1472(%r3)
	ld %r4, 3632(%r3)
	std %r4, 1480(%r3)
	ld %r4, 3640(%r3)
	std %r4, 1488(%r3)
	ld %r4, 3648(%r3)
	std %r4, 1496(%r3)
	ld %r4, 3656(%r3)
	std %r4, 1504(%r3)
	ld %r5, 3680(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3688(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 1296(%r3)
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
	std %r9, 3584(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1304(%r3)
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
	std %r9, 3592(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1312(%r3)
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
	std %r9, 3600(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1320(%r3)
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
	std %r9, 3608(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1328(%r3)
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
	std %r9, 3616(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1336(%r3)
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
	std %r9, 3624(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1344(%r3)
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
	std %r9, 3632(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1352(%r3)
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
	std %r9, 3640(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1360(%r3)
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
	std %r9, 3648(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3584(%r3)
	lis %r5, -21175
	ori %r5, %r5, 21535
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 3867
	ori %r5, %r5, 28711
	mulld %r5, %r4, %r5
	ld %r4, 3648(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3656(%r3)
	li %r7, 0
	ld %r4, 128(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3584(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3584(%r3)
	ld %r4, 136(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3592(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3592(%r3)
	ld %r4, 144(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3600(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3600(%r3)
	ld %r4, 152(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3608(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3608(%r3)
	ld %r4, 160(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3616(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3616(%r3)
	ld %r4, 168(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3624(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3624(%r3)
	ld %r4, 176(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3632(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3632(%r3)
	ld %r4, 184(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3640(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3640(%r3)
	ld %r4, 3648(%r3)
	addc %r4, %r4, %r7
	std %r4, 3648(%r3)
	ld %r4, 3656(%r3)
	addze %r4, %r4
	std %r4, 3656(%r3)
	ld %r4, 3592(%r3)
	std %r4, 1368(%r3)
	ld %r4, 3600(%r3)
	std %r4, 1376(%r3)
	ld %r4, 3608(%r3)
	std %r4, 1384(%r3)
	ld %r4, 3616(%r3)
	std %r4, 1392(%r3)
	ld %r4, 3624(%r3)
	std %r4, 1400(%r3)
	ld %r4, 3632(%r3)
	std %r4, 1408(%r3)
	ld %r4, 3640(%r3)
	std %r4, 1416(%r3)
	ld %r4, 3648(%r3)
	std %r4, 1424(%r3)
	ld %r4, 3656(%r3)
	std %r4, 1432(%r3)
	ld %r4, 1440(%r3)
	std %r4, 1296(%r3)
	ld %r4, 1448(%r3)
	std %r4, 1304(%r3)
	ld %r4, 1456(%r3)
	std %r4, 1312(%r3)
	ld %r4, 1464(%r3)
	std %r4, 1320(%r3)
	ld %r4, 1472(%r3)
	std %r4, 1328(%r3)
	ld %r4, 1480(%r3)
	std %r4, 1336(%r3)
	ld %r4, 1488(%r3)
	std %r4, 1344(%r3)
	ld %r4, 1496(%r3)
	std %r4, 1352(%r3)
	ld %r4, 1504(%r3)
	std %r4, 1360(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 1360(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 128(%r3)
	and %r4, %r4, %r8
	ld %r5, 1296(%r3)
	addc %r5, %r5, %r4
	std %r5, 1296(%r3)
	ld %r4, 136(%r3)
	and %r4, %r4, %r8
	ld %r5, 1304(%r3)
	adde %r5, %r5, %r4
	std %r5, 1304(%r3)
	ld %r4, 144(%r3)
	and %r4, %r4, %r8
	ld %r5, 1312(%r3)
	adde %r5, %r5, %r4
	std %r5, 1312(%r3)
	ld %r4, 152(%r3)
	and %r4, %r4, %r8
	ld %r5, 1320(%r3)
	adde %r5, %r5, %r4
	std %r5, 1320(%r3)
	ld %r4, 160(%r3)
	and %r4, %r4, %r8
	ld %r5, 1328(%r3)
	adde %r5, %r5, %r4
	std %r5, 1328(%r3)
	ld %r4, 168(%r3)
	and %r4, %r4, %r8
	ld %r5, 1336(%r3)
	adde %r5, %r5, %r4
	std %r5, 1336(%r3)
	ld %r4, 176(%r3)
	and %r4, %r4, %r8
	ld %r5, 1344(%r3)
	adde %r5, %r5, %r4
	std %r5, 1344(%r3)
	ld %r4, 184(%r3)
	and %r4, %r4, %r8
	ld %r5, 1352(%r3)
	adde %r5, %r5, %r4
	std %r5, 1352(%r3)
	ld %r5, 1360(%r3)
	addze %r5, %r5
	std %r5, 1360(%r3)
	li %r12, 0
	ld %r4, 128(%r3)
	ld %r5, 1296(%r3)
	subfc %r5, %r4, %r5
	std %r5, 1296(%r3)
	ld %r4, 136(%r3)
	ld %r5, 1304(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1304(%r3)
	ld %r4, 144(%r3)
	ld %r5, 1312(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1312(%r3)
	ld %r4, 152(%r3)
	ld %r5, 1320(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1320(%r3)
	ld %r4, 160(%r3)
	ld %r5, 1328(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1328(%r3)
	ld %r4, 168(%r3)
	ld %r5, 1336(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1336(%r3)
	ld %r4, 176(%r3)
	ld %r5, 1344(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1344(%r3)
	ld %r4, 184(%r3)
	ld %r5, 1352(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1352(%r3)
	ld %r5, 1360(%r3)
	subfe %r5, %r12, %r5
	std %r5, 1360(%r3)
	ld %r4, 1360(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 128(%r3)
	and %r4, %r4, %r8
	ld %r5, 1296(%r3)
	addc %r5, %r5, %r4
	std %r5, 1296(%r3)
	ld %r4, 136(%r3)
	and %r4, %r4, %r8
	ld %r5, 1304(%r3)
	adde %r5, %r5, %r4
	std %r5, 1304(%r3)
	ld %r4, 144(%r3)
	and %r4, %r4, %r8
	ld %r5, 1312(%r3)
	adde %r5, %r5, %r4
	std %r5, 1312(%r3)
	ld %r4, 152(%r3)
	and %r4, %r4, %r8
	ld %r5, 1320(%r3)
	adde %r5, %r5, %r4
	std %r5, 1320(%r3)
	ld %r4, 160(%r3)
	and %r4, %r4, %r8
	ld %r5, 1328(%r3)
	adde %r5, %r5, %r4
	std %r5, 1328(%r3)
	ld %r4, 168(%r3)
	and %r4, %r4, %r8
	ld %r5, 1336(%r3)
	adde %r5, %r5, %r4
	std %r5, 1336(%r3)
	ld %r4, 176(%r3)
	and %r4, %r4, %r8
	ld %r5, 1344(%r3)
	adde %r5, %r5, %r4
	std %r5, 1344(%r3)
	ld %r4, 184(%r3)
	and %r4, %r4, %r8
	ld %r5, 1352(%r3)
	adde %r5, %r5, %r4
	std %r5, 1352(%r3)
	ld %r5, 1360(%r3)
	addze %r5, %r5
	std %r5, 1360(%r3)
	ld %r4, 1216(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	lis %r4, -2159
	ori %r4, %r4, 11700
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 35382
	ori %r4, %r4, 34475
	lis %r5, -16906
	ori %r5, %r5, 26830
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 4722
	ori %r5, %r5, 31166
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	lis %r4, 26743
	ori %r4, %r4, 13889
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 49984
	ori %r4, %r4, 16338
	lis %r5, -19142
	ori %r5, %r5, 40255
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 17693
	ori %r5, %r5, 39690
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	lis %r4, -7563
	ori %r4, %r4, 51119
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 56779
	ori %r4, %r4, 44694
	lis %r5, 24336
	ori %r5, %r5, 39273
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 41440
	ori %r5, %r5, 25008
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	lis %r4, 32214
	ori %r4, %r4, 61207
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 61060
	ori %r4, %r4, 13955
	lis %r5, -10393
	ori %r5, %r5, 27945
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 24100
	ori %r5, %r5, 61333
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	lis %r4, 9258
	ori %r4, %r4, 45073
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 56472
	ori %r4, %r4, 60059
	lis %r5, -19912
	ori %r5, %r5, 60600
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 37786
	ori %r5, %r5, 7636
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1472(%r3)
	lis %r4, -13242
	ori %r4, %r4, 31699
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 31378
	ori %r4, %r4, 7388
	lis %r5, -278
	ori %r5, %r5, 4576
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 14647
	ori %r5, %r5, 46386
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1480(%r3)
	lis %r4, 13961
	ori %r4, %r4, 35511
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 24716
	ori %r4, %r4, 15796
	lis %r5, 2379
	ori %r5, %r5, 23542
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 54077
	ori %r5, %r5, 48722
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1488(%r3)
	lis %r4, 27827
	ori %r4, %r4, 19503
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 49045
	ori %r4, %r4, 12848
	lis %r5, 15914
	ori %r5, %r5, 20873
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 7252
	ori %r5, %r5, 37467
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1496(%r3)
	li %r4, 1920
	li %r5, 1296
	li %r6, 1440
	bl {vg_brainpoolp512r1_mul_mod_n}
	ld %r0, 2952(%r3)
	mtlr %r0
	blr
