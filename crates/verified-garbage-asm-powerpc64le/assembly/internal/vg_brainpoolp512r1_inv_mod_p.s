// The functions of `src/internal/vg_brainpoolp512r1_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_inv_mod_p:
	mflr %r0
	std %r0, 2952(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 3696(%r3)
	li %r31, 20
	ld %r4, 64(%r3)
	std %r4, 1152(%r3)
	ld %r4, 72(%r3)
	std %r4, 1160(%r3)
	ld %r4, 80(%r3)
	std %r4, 1168(%r3)
	ld %r4, 88(%r3)
	std %r4, 1176(%r3)
	ld %r4, 96(%r3)
	std %r4, 1184(%r3)
	ld %r4, 104(%r3)
	std %r4, 1192(%r3)
	ld %r4, 112(%r3)
	std %r4, 1200(%r3)
	ld %r4, 120(%r3)
	std %r4, 1208(%r3)
	li %r4, 0
	std %r4, 1216(%r3)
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
	std %r8, 3664(%r3)
	std %r4, 3672(%r3)
	std %r9, 3680(%r3)
	std %r6, 3688(%r3)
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
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1440(%r3)
	ld %r4, 3592(%r3)
	ld %r0, 3600(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1448(%r3)
	ld %r4, 3600(%r3)
	ld %r0, 3608(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1456(%r3)
	ld %r4, 3608(%r3)
	ld %r0, 3616(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1464(%r3)
	ld %r4, 3616(%r3)
	ld %r0, 3624(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1472(%r3)
	ld %r4, 3624(%r3)
	ld %r0, 3632(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1480(%r3)
	ld %r4, 3632(%r3)
	ld %r0, 3640(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1488(%r3)
	ld %r4, 3640(%r3)
	ld %r0, 3648(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1496(%r3)
	ld %r4, 3648(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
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
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1512(%r3)
	ld %r4, 3592(%r3)
	ld %r0, 3600(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1520(%r3)
	ld %r4, 3600(%r3)
	ld %r0, 3608(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1528(%r3)
	ld %r4, 3608(%r3)
	ld %r0, 3616(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1536(%r3)
	ld %r4, 3616(%r3)
	ld %r0, 3624(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1544(%r3)
	ld %r4, 3624(%r3)
	ld %r0, 3632(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1552(%r3)
	ld %r4, 3632(%r3)
	ld %r0, 3640(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1560(%r3)
	ld %r4, 3640(%r3)
	ld %r0, 3648(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1568(%r3)
	ld %r4, 3648(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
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
	lis %r5, -31845
	ori %r5, %r5, 12832
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 32137
	ori %r5, %r5, 61381
	mulld %r5, %r4, %r5
	ld %r4, 3648(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3656(%r3)
	li %r7, 0
	ld %r4, 64(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3584(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3584(%r3)
	ld %r4, 72(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3592(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3592(%r3)
	ld %r4, 80(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3600(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3600(%r3)
	ld %r4, 88(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3608(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3608(%r3)
	ld %r4, 96(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3616(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3616(%r3)
	ld %r4, 104(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3624(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3624(%r3)
	ld %r4, 112(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3632(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3632(%r3)
	ld %r4, 120(%r3)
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
	lis %r5, -31845
	ori %r5, %r5, 12832
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 32137
	ori %r5, %r5, 61381
	mulld %r5, %r4, %r5
	ld %r4, 3648(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3656(%r3)
	li %r7, 0
	ld %r4, 64(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3584(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3584(%r3)
	ld %r4, 72(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3592(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3592(%r3)
	ld %r4, 80(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3600(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3600(%r3)
	ld %r4, 88(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3608(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3608(%r3)
	ld %r4, 96(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3616(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3616(%r3)
	ld %r4, 104(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3624(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3624(%r3)
	ld %r4, 112(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3632(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3632(%r3)
	ld %r4, 120(%r3)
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
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 1360(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 64(%r3)
	and %r4, %r4, %r8
	ld %r5, 1296(%r3)
	addc %r5, %r5, %r4
	std %r5, 1296(%r3)
	ld %r4, 72(%r3)
	and %r4, %r4, %r8
	ld %r5, 1304(%r3)
	adde %r5, %r5, %r4
	std %r5, 1304(%r3)
	ld %r4, 80(%r3)
	and %r4, %r4, %r8
	ld %r5, 1312(%r3)
	adde %r5, %r5, %r4
	std %r5, 1312(%r3)
	ld %r4, 88(%r3)
	and %r4, %r4, %r8
	ld %r5, 1320(%r3)
	adde %r5, %r5, %r4
	std %r5, 1320(%r3)
	ld %r4, 96(%r3)
	and %r4, %r4, %r8
	ld %r5, 1328(%r3)
	adde %r5, %r5, %r4
	std %r5, 1328(%r3)
	ld %r4, 104(%r3)
	and %r4, %r4, %r8
	ld %r5, 1336(%r3)
	adde %r5, %r5, %r4
	std %r5, 1336(%r3)
	ld %r4, 112(%r3)
	and %r4, %r4, %r8
	ld %r5, 1344(%r3)
	adde %r5, %r5, %r4
	std %r5, 1344(%r3)
	ld %r4, 120(%r3)
	and %r4, %r4, %r8
	ld %r5, 1352(%r3)
	adde %r5, %r5, %r4
	std %r5, 1352(%r3)
	ld %r5, 1360(%r3)
	addze %r5, %r5
	std %r5, 1360(%r3)
	li %r12, 0
	ld %r4, 64(%r3)
	ld %r5, 1296(%r3)
	subfc %r5, %r4, %r5
	std %r5, 1296(%r3)
	ld %r4, 72(%r3)
	ld %r5, 1304(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1304(%r3)
	ld %r4, 80(%r3)
	ld %r5, 1312(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1312(%r3)
	ld %r4, 88(%r3)
	ld %r5, 1320(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1320(%r3)
	ld %r4, 96(%r3)
	ld %r5, 1328(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1328(%r3)
	ld %r4, 104(%r3)
	ld %r5, 1336(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1336(%r3)
	ld %r4, 112(%r3)
	ld %r5, 1344(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1344(%r3)
	ld %r4, 120(%r3)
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
	ld %r4, 64(%r3)
	and %r4, %r4, %r8
	ld %r5, 1296(%r3)
	addc %r5, %r5, %r4
	std %r5, 1296(%r3)
	ld %r4, 72(%r3)
	and %r4, %r4, %r8
	ld %r5, 1304(%r3)
	adde %r5, %r5, %r4
	std %r5, 1304(%r3)
	ld %r4, 80(%r3)
	and %r4, %r4, %r8
	ld %r5, 1312(%r3)
	adde %r5, %r5, %r4
	std %r5, 1312(%r3)
	ld %r4, 88(%r3)
	and %r4, %r4, %r8
	ld %r5, 1320(%r3)
	adde %r5, %r5, %r4
	std %r5, 1320(%r3)
	ld %r4, 96(%r3)
	and %r4, %r4, %r8
	ld %r5, 1328(%r3)
	adde %r5, %r5, %r4
	std %r5, 1328(%r3)
	ld %r4, 104(%r3)
	and %r4, %r4, %r8
	ld %r5, 1336(%r3)
	adde %r5, %r5, %r4
	std %r5, 1336(%r3)
	ld %r4, 112(%r3)
	and %r4, %r4, %r8
	ld %r5, 1344(%r3)
	adde %r5, %r5, %r4
	std %r5, 1344(%r3)
	ld %r4, 120(%r3)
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
	lis %r4, -3252
	ori %r4, %r4, 54793
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 42108
	ori %r4, %r4, 55669
	lis %r5, 13661
	ori %r5, %r5, 35404
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 46013
	ori %r5, %r5, 28542
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1440(%r3)
	lis %r4, 15322
	ori %r4, %r4, 603
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 27461
	ori %r4, %r4, 15063
	lis %r5, -4953
	ori %r5, %r5, 64723
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 49725
	ori %r5, %r5, 35757
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1448(%r3)
	lis %r4, -28234
	ori %r4, %r4, 12524
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 64873
	ori %r4, %r4, 5202
	lis %r5, 7447
	ori %r5, %r5, 28733
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 59706
	ori %r5, %r5, 27795
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1456(%r3)
	lis %r4, -7923
	ori %r4, %r4, 52440
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 64040
	ori %r4, %r4, 41696
	lis %r5, -25537
	ori %r5, %r5, 52775
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 41373
	ori %r5, %r5, 50530
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1464(%r3)
	lis %r4, 7524
	ori %r4, %r4, 24886
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 60737
	ori %r4, %r4, 55460
	lis %r5, -18177
	ori %r5, %r5, 15251
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 33521
	ori %r5, %r5, 12236
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1472(%r3)
	lis %r4, -23300
	ori %r4, %r4, 52214
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 35799
	ori %r4, %r4, 47625
	lis %r5, 9779
	ori %r5, %r5, 49597
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 10226
	ori %r5, %r5, 6149
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1480(%r3)
	lis %r4, 5701
	ori %r4, %r4, 21312
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 58278
	ori %r4, %r4, 11854
	lis %r5, 10639
	ori %r5, %r5, 37741
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 20515
	ori %r5, %r5, 52665
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1488(%r3)
	lis %r4, -25147
	ori %r4, %r4, 64776
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 25161
	ori %r4, %r4, 48290
	lis %r5, 3351
	ori %r5, %r5, 41136
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 31136
	ori %r5, %r5, 2025
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1496(%r3)
	li %r4, 1920
	li %r5, 1296
	li %r6, 1440
	bl {vg_brainpoolp512r1_mul_mod_p}
	ld %r0, 2952(%r3)
	mtlr %r0
	blr
