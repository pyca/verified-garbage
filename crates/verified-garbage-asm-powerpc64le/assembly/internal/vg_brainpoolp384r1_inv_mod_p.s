// The functions of `src/internal/vg_brainpoolp384r1_inv_mod_p.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp384r1_inv_mod_p:
	mflr %r0
	std %r0, 2232(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 3808(%r3)
	li %r31, 15
	ld %r4, 64(%r3)
	std %r4, 880(%r3)
	ld %r4, 72(%r3)
	std %r4, 888(%r3)
	ld %r4, 80(%r3)
	std %r4, 896(%r3)
	ld %r4, 88(%r3)
	std %r4, 904(%r3)
	ld %r4, 96(%r3)
	std %r4, 912(%r3)
	ld %r4, 104(%r3)
	std %r4, 920(%r3)
	li %r4, 0
	std %r4, 928(%r3)
	ld %r4, 832(%r3)
	std %r4, 936(%r3)
	ld %r4, 840(%r3)
	std %r4, 944(%r3)
	ld %r4, 848(%r3)
	std %r4, 952(%r3)
	ld %r4, 856(%r3)
	std %r4, 960(%r3)
	ld %r4, 864(%r3)
	std %r4, 968(%r3)
	ld %r4, 872(%r3)
	std %r4, 976(%r3)
	li %r4, 0
	std %r4, 984(%r3)
	li %r4, 0
	std %r4, 992(%r3)
	li %r4, 0
	std %r4, 1000(%r3)
	li %r4, 0
	std %r4, 1008(%r3)
	li %r4, 0
	std %r4, 1016(%r3)
	li %r4, 0
	std %r4, 1024(%r3)
	li %r4, 0
	std %r4, 1032(%r3)
	li %r4, 0
	std %r4, 1040(%r3)
	li %r4, 0
	std %r4, 1048(%r3)
	li %r4, 0
	std %r4, 1056(%r3)
	li %r4, 0
	std %r4, 1064(%r3)
	li %r4, 0
	std %r4, 1072(%r3)
	li %r4, 0
	std %r4, 1080(%r3)
	li %r4, 0
	std %r4, 1088(%r3)
	li %r4, 0
	std %r4, 1096(%r3)
	li %r4, 1
	std %r4, 1048(%r3)
20:
	ld %r4, 880(%r3)
	std %r4, 3712(%r3)
	ld %r4, 936(%r3)
	std %r4, 3720(%r3)
	ld %r11, 3808(%r3)
	li %r12, 0
	ld %r8, 3712(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3720(%r3)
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
	ld %r5, 3712(%r3)
	ld %r7, 3720(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3712(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3720(%r3)
	std %r8, 3776(%r3)
	std %r4, 3784(%r3)
	std %r9, 3792(%r3)
	std %r6, 3800(%r3)
	li %r12, 0
	ld %r8, 3712(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3720(%r3)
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
	ld %r5, 3712(%r3)
	ld %r7, 3720(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3712(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3720(%r3)
	ld %r5, 3776(%r3)
	ld %r7, 3792(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3776(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3792(%r3)
	ld %r5, 3784(%r3)
	ld %r7, 3800(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3784(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3800(%r3)
	li %r12, 0
	ld %r8, 3712(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3720(%r3)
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
	ld %r5, 3712(%r3)
	ld %r7, 3720(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3712(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3720(%r3)
	ld %r5, 3776(%r3)
	ld %r7, 3792(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3776(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3792(%r3)
	ld %r5, 3784(%r3)
	ld %r7, 3800(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3784(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3800(%r3)
	li %r12, 0
	ld %r8, 3712(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3720(%r3)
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
	ld %r5, 3776(%r3)
	ld %r7, 3792(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3776(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3792(%r3)
	ld %r5, 3784(%r3)
	ld %r7, 3800(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3784(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3800(%r3)
	std %r11, 3808(%r3)
	ld %r5, 3776(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3784(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 880(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 936(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3712(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 888(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 944(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3720(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 896(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 952(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3728(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 904(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 960(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3736(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 912(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 968(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3744(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 920(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 976(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3752(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 928(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 984(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3760(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3712(%r3)
	ld %r0, 3720(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1104(%r3)
	ld %r4, 3720(%r3)
	ld %r0, 3728(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1112(%r3)
	ld %r4, 3728(%r3)
	ld %r0, 3736(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1120(%r3)
	ld %r4, 3736(%r3)
	ld %r0, 3744(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1128(%r3)
	ld %r4, 3744(%r3)
	ld %r0, 3752(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1136(%r3)
	ld %r4, 3752(%r3)
	ld %r0, 3760(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1144(%r3)
	ld %r4, 3760(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1152(%r3)
	ld %r5, 3792(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3800(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 880(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 936(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3712(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 888(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 944(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3720(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 896(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 952(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3728(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 904(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 960(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3736(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 912(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 968(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3744(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 920(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 976(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3752(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 928(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 984(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3760(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3712(%r3)
	ld %r0, 3720(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1160(%r3)
	ld %r4, 3720(%r3)
	ld %r0, 3728(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1168(%r3)
	ld %r4, 3728(%r3)
	ld %r0, 3736(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1176(%r3)
	ld %r4, 3736(%r3)
	ld %r0, 3744(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1184(%r3)
	ld %r4, 3744(%r3)
	ld %r0, 3752(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1192(%r3)
	ld %r4, 3752(%r3)
	ld %r0, 3760(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1200(%r3)
	ld %r4, 3760(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 1208(%r3)
	ld %r4, 1104(%r3)
	std %r4, 880(%r3)
	ld %r4, 1112(%r3)
	std %r4, 888(%r3)
	ld %r4, 1120(%r3)
	std %r4, 896(%r3)
	ld %r4, 1128(%r3)
	std %r4, 904(%r3)
	ld %r4, 1136(%r3)
	std %r4, 912(%r3)
	ld %r4, 1144(%r3)
	std %r4, 920(%r3)
	ld %r4, 1152(%r3)
	std %r4, 928(%r3)
	ld %r4, 1160(%r3)
	std %r4, 936(%r3)
	ld %r4, 1168(%r3)
	std %r4, 944(%r3)
	ld %r4, 1176(%r3)
	std %r4, 952(%r3)
	ld %r4, 1184(%r3)
	std %r4, 960(%r3)
	ld %r4, 1192(%r3)
	std %r4, 968(%r3)
	ld %r4, 1200(%r3)
	std %r4, 976(%r3)
	ld %r4, 1208(%r3)
	std %r4, 984(%r3)
	ld %r5, 3776(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3784(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 992(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1048(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3712(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1000(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1056(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3720(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1008(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1064(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3728(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1016(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1072(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3736(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1024(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1080(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3744(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1032(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1088(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3752(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1040(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1096(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3760(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3712(%r3)
	lis %r5, -26002
	ori %r5, %r5, 43372
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 60062
	ori %r5, %r5, 51237
	mulld %r5, %r4, %r5
	ld %r4, 3760(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3768(%r3)
	li %r7, 0
	ld %r4, 64(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3712(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3712(%r3)
	ld %r4, 72(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3720(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3720(%r3)
	ld %r4, 80(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3728(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3728(%r3)
	ld %r4, 88(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3736(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3736(%r3)
	ld %r4, 96(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3744(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3744(%r3)
	ld %r4, 104(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3752(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3752(%r3)
	ld %r4, 3760(%r3)
	addc %r4, %r4, %r7
	std %r4, 3760(%r3)
	ld %r4, 3768(%r3)
	addze %r4, %r4
	std %r4, 3768(%r3)
	ld %r4, 3720(%r3)
	std %r4, 1104(%r3)
	ld %r4, 3728(%r3)
	std %r4, 1112(%r3)
	ld %r4, 3736(%r3)
	std %r4, 1120(%r3)
	ld %r4, 3744(%r3)
	std %r4, 1128(%r3)
	ld %r4, 3752(%r3)
	std %r4, 1136(%r3)
	ld %r4, 3760(%r3)
	std %r4, 1144(%r3)
	ld %r4, 3768(%r3)
	std %r4, 1152(%r3)
	ld %r5, 3792(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3800(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 992(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1048(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3712(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1000(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1056(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3720(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1008(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1064(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3728(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1016(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1072(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3736(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1024(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1080(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3744(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1032(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1088(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3752(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 1040(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 1096(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3760(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3712(%r3)
	lis %r5, -26002
	ori %r5, %r5, 43372
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 60062
	ori %r5, %r5, 51237
	mulld %r5, %r4, %r5
	ld %r4, 3760(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3768(%r3)
	li %r7, 0
	ld %r4, 64(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3712(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3712(%r3)
	ld %r4, 72(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3720(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3720(%r3)
	ld %r4, 80(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3728(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3728(%r3)
	ld %r4, 88(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3736(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3736(%r3)
	ld %r4, 96(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3744(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3744(%r3)
	ld %r4, 104(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3752(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3752(%r3)
	ld %r4, 3760(%r3)
	addc %r4, %r4, %r7
	std %r4, 3760(%r3)
	ld %r4, 3768(%r3)
	addze %r4, %r4
	std %r4, 3768(%r3)
	ld %r4, 3720(%r3)
	std %r4, 1048(%r3)
	ld %r4, 3728(%r3)
	std %r4, 1056(%r3)
	ld %r4, 3736(%r3)
	std %r4, 1064(%r3)
	ld %r4, 3744(%r3)
	std %r4, 1072(%r3)
	ld %r4, 3752(%r3)
	std %r4, 1080(%r3)
	ld %r4, 3760(%r3)
	std %r4, 1088(%r3)
	ld %r4, 3768(%r3)
	std %r4, 1096(%r3)
	ld %r4, 1104(%r3)
	std %r4, 992(%r3)
	ld %r4, 1112(%r3)
	std %r4, 1000(%r3)
	ld %r4, 1120(%r3)
	std %r4, 1008(%r3)
	ld %r4, 1128(%r3)
	std %r4, 1016(%r3)
	ld %r4, 1136(%r3)
	std %r4, 1024(%r3)
	ld %r4, 1144(%r3)
	std %r4, 1032(%r3)
	ld %r4, 1152(%r3)
	std %r4, 1040(%r3)
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 1040(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 64(%r3)
	and %r4, %r4, %r8
	ld %r5, 992(%r3)
	addc %r5, %r5, %r4
	std %r5, 992(%r3)
	ld %r4, 72(%r3)
	and %r4, %r4, %r8
	ld %r5, 1000(%r3)
	adde %r5, %r5, %r4
	std %r5, 1000(%r3)
	ld %r4, 80(%r3)
	and %r4, %r4, %r8
	ld %r5, 1008(%r3)
	adde %r5, %r5, %r4
	std %r5, 1008(%r3)
	ld %r4, 88(%r3)
	and %r4, %r4, %r8
	ld %r5, 1016(%r3)
	adde %r5, %r5, %r4
	std %r5, 1016(%r3)
	ld %r4, 96(%r3)
	and %r4, %r4, %r8
	ld %r5, 1024(%r3)
	adde %r5, %r5, %r4
	std %r5, 1024(%r3)
	ld %r4, 104(%r3)
	and %r4, %r4, %r8
	ld %r5, 1032(%r3)
	adde %r5, %r5, %r4
	std %r5, 1032(%r3)
	ld %r5, 1040(%r3)
	addze %r5, %r5
	std %r5, 1040(%r3)
	li %r12, 0
	ld %r4, 64(%r3)
	ld %r5, 992(%r3)
	subfc %r5, %r4, %r5
	std %r5, 992(%r3)
	ld %r4, 72(%r3)
	ld %r5, 1000(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1000(%r3)
	ld %r4, 80(%r3)
	ld %r5, 1008(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1008(%r3)
	ld %r4, 88(%r3)
	ld %r5, 1016(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1016(%r3)
	ld %r4, 96(%r3)
	ld %r5, 1024(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1024(%r3)
	ld %r4, 104(%r3)
	ld %r5, 1032(%r3)
	subfe %r5, %r4, %r5
	std %r5, 1032(%r3)
	ld %r5, 1040(%r3)
	subfe %r5, %r12, %r5
	std %r5, 1040(%r3)
	ld %r4, 1040(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 64(%r3)
	and %r4, %r4, %r8
	ld %r5, 992(%r3)
	addc %r5, %r5, %r4
	std %r5, 992(%r3)
	ld %r4, 72(%r3)
	and %r4, %r4, %r8
	ld %r5, 1000(%r3)
	adde %r5, %r5, %r4
	std %r5, 1000(%r3)
	ld %r4, 80(%r3)
	and %r4, %r4, %r8
	ld %r5, 1008(%r3)
	adde %r5, %r5, %r4
	std %r5, 1008(%r3)
	ld %r4, 88(%r3)
	and %r4, %r4, %r8
	ld %r5, 1016(%r3)
	adde %r5, %r5, %r4
	std %r5, 1016(%r3)
	ld %r4, 96(%r3)
	and %r4, %r4, %r8
	ld %r5, 1024(%r3)
	adde %r5, %r5, %r4
	std %r5, 1024(%r3)
	ld %r4, 104(%r3)
	and %r4, %r4, %r8
	ld %r5, 1032(%r3)
	adde %r5, %r5, %r4
	std %r5, 1032(%r3)
	ld %r5, 1040(%r3)
	addze %r5, %r5
	std %r5, 1040(%r3)
	ld %r4, 928(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	lis %r4, 13515
	ori %r4, %r4, 38848
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 10251
	ori %r4, %r4, 6739
	lis %r5, 21115
	ori %r5, %r5, 26707
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 2300
	ori %r5, %r5, 53760
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1104(%r3)
	lis %r4, -32
	ori %r4, %r4, 10691
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 38958
	ori %r4, %r4, 33424
	lis %r5, -21261
	ori %r5, %r5, 32101
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 63470
	ori %r5, %r5, 38881
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1112(%r3)
	lis %r4, 7489
	ori %r4, %r4, 33682
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 5609
	ori %r4, %r4, 41300
	lis %r5, -2704
	ori %r5, %r5, 22151
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 27085
	ori %r5, %r5, 28622
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1120(%r3)
	lis %r4, 6643
	ori %r4, %r4, 35093
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 17199
	ori %r4, %r4, 29315
	lis %r5, -1221
	ori %r5, %r5, 59380
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 43556
	ori %r5, %r5, 58416
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1128(%r3)
	lis %r4, -26070
	ori %r4, %r4, 9635
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 9187
	ori %r4, %r4, 51212
	lis %r5, 30003
	ori %r5, %r5, 18907
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 11522
	ori %r5, %r5, 31186
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1136(%r3)
	lis %r4, 12817
	ori %r4, %r4, 37485
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 12896
	ori %r4, %r4, 52569
	lis %r5, 23207
	ori %r5, %r5, 35861
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 28887
	ori %r5, %r5, 40910
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 1144(%r3)
	li %r4, 1456
	li %r5, 992
	li %r6, 1104
	bl {vg_brainpoolp384r1_mul_mod_p}
	ld %r0, 2232(%r3)
	mtlr %r0
	blr
