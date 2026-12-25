// The functions of `src/internal/vg_brainpoolp320r1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_inv_mod_n:
	mflr %r0
	std %r0, 1872(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 3864(%r3)
	li %r31, 52
	ld %r4, 104(%r3)
	std %r4, 744(%r3)
	ld %r4, 112(%r3)
	std %r4, 752(%r3)
	ld %r4, 120(%r3)
	std %r4, 760(%r3)
	ld %r4, 128(%r3)
	std %r4, 768(%r3)
	ld %r4, 136(%r3)
	std %r4, 776(%r3)
	li %r4, 0
	std %r4, 784(%r3)
	ld %r4, 1544(%r3)
	std %r4, 792(%r3)
	ld %r4, 1552(%r3)
	std %r4, 800(%r3)
	ld %r4, 1560(%r3)
	std %r4, 808(%r3)
	ld %r4, 1568(%r3)
	std %r4, 816(%r3)
	ld %r4, 1576(%r3)
	std %r4, 824(%r3)
	li %r4, 0
	std %r4, 832(%r3)
	li %r4, 0
	std %r4, 840(%r3)
	li %r4, 0
	std %r4, 848(%r3)
	li %r4, 0
	std %r4, 856(%r3)
	li %r4, 0
	std %r4, 864(%r3)
	li %r4, 0
	std %r4, 872(%r3)
	li %r4, 0
	std %r4, 880(%r3)
	li %r4, 0
	std %r4, 888(%r3)
	li %r4, 0
	std %r4, 896(%r3)
	li %r4, 0
	std %r4, 904(%r3)
	li %r4, 0
	std %r4, 912(%r3)
	li %r4, 0
	std %r4, 920(%r3)
	li %r4, 0
	std %r4, 928(%r3)
	li %r4, 1
	std %r4, 888(%r3)
20:
	ld %r4, 744(%r3)
	std %r4, 3776(%r3)
	ld %r4, 792(%r3)
	std %r4, 3784(%r3)
	ld %r11, 3864(%r3)
	li %r4, 1
	std %r4, 3832(%r3)
	std %r4, 3856(%r3)
	li %r4, 0
	std %r4, 3840(%r3)
	std %r4, 3848(%r3)
21:
	li %r12, 0
	ld %r8, 3776(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3784(%r3)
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
	ld %r5, 3776(%r3)
	ld %r7, 3784(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3776(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3784(%r3)
	ld %r5, 3832(%r3)
	ld %r7, 3848(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3832(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3848(%r3)
	ld %r5, 3840(%r3)
	ld %r7, 3856(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3840(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3856(%r3)
	addi %r31, %r31, -1
	li %r0, 3
	and %r0, %r31, %r0
	cmpldi %cr0, %r0, 0
	bne %cr0, 21b
	std %r11, 3864(%r3)
	ld %r5, 3832(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3840(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 744(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 792(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3776(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 752(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 800(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3784(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 760(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 808(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3792(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 768(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 816(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3800(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 776(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 824(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3808(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 784(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 832(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3816(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3776(%r3)
	ld %r0, 3784(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 936(%r3)
	ld %r4, 3784(%r3)
	ld %r0, 3792(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 944(%r3)
	ld %r4, 3792(%r3)
	ld %r0, 3800(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 952(%r3)
	ld %r4, 3800(%r3)
	ld %r0, 3808(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 960(%r3)
	ld %r4, 3808(%r3)
	ld %r0, 3816(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 968(%r3)
	ld %r4, 3816(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 976(%r3)
	ld %r5, 3848(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3856(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 744(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 792(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3776(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 752(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 800(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3784(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 760(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 808(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3792(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 768(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 816(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3800(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 776(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 824(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3808(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 784(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 832(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3816(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3776(%r3)
	ld %r0, 3784(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 984(%r3)
	ld %r4, 3784(%r3)
	ld %r0, 3792(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 992(%r3)
	ld %r4, 3792(%r3)
	ld %r0, 3800(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1000(%r3)
	ld %r4, 3800(%r3)
	ld %r0, 3808(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1008(%r3)
	ld %r4, 3808(%r3)
	ld %r0, 3816(%r3)
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1016(%r3)
	ld %r4, 3816(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 4, 60
	rldicr %r0, %r0, 4, 59
	add %r4, %r4, %r0
	std %r4, 1024(%r3)
	ld %r4, 936(%r3)
	std %r4, 744(%r3)
	ld %r4, 944(%r3)
	std %r4, 752(%r3)
	ld %r4, 952(%r3)
	std %r4, 760(%r3)
	ld %r4, 960(%r3)
	std %r4, 768(%r3)
	ld %r4, 968(%r3)
	std %r4, 776(%r3)
	ld %r4, 976(%r3)
	std %r4, 784(%r3)
	ld %r4, 984(%r3)
	std %r4, 792(%r3)
	ld %r4, 992(%r3)
	std %r4, 800(%r3)
	ld %r4, 1000(%r3)
	std %r4, 808(%r3)
	ld %r4, 1008(%r3)
	std %r4, 816(%r3)
	ld %r4, 1016(%r3)
	std %r4, 824(%r3)
	ld %r4, 1024(%r3)
	std %r4, 832(%r3)
	ld %r5, 3832(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3840(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 840(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 888(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3776(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 848(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 896(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3784(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 856(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 904(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3792(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 864(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 912(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3800(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 872(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 920(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3808(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 880(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 928(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3816(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3776(%r3)
	lis %r5, 27970
	ori %r5, %r5, 58677
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 64610
	ori %r5, %r5, 16911
	mulld %r5, %r4, %r5
	ld %r4, 3816(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3824(%r3)
	li %r7, 0
	ld %r4, 104(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3776(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3776(%r3)
	ld %r4, 112(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3784(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3784(%r3)
	ld %r4, 120(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3792(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3792(%r3)
	ld %r4, 128(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3800(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3800(%r3)
	ld %r4, 136(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3808(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3808(%r3)
	ld %r4, 3816(%r3)
	addc %r4, %r4, %r7
	std %r4, 3816(%r3)
	ld %r4, 3824(%r3)
	addze %r4, %r4
	std %r4, 3824(%r3)
	ld %r4, 3784(%r3)
	std %r4, 936(%r3)
	ld %r4, 3792(%r3)
	std %r4, 944(%r3)
	ld %r4, 3800(%r3)
	std %r4, 952(%r3)
	ld %r4, 3808(%r3)
	std %r4, 960(%r3)
	ld %r4, 3816(%r3)
	std %r4, 968(%r3)
	ld %r4, 3824(%r3)
	std %r4, 976(%r3)
	ld %r5, 3848(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3856(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 840(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 888(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3776(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 848(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 896(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3784(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 856(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 904(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3792(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 864(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 912(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3800(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 872(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 920(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3808(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 880(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 928(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3816(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3776(%r3)
	lis %r5, 27970
	ori %r5, %r5, 58677
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 64610
	ori %r5, %r5, 16911
	mulld %r5, %r4, %r5
	ld %r4, 3816(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3824(%r3)
	li %r7, 0
	ld %r4, 104(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3776(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3776(%r3)
	ld %r4, 112(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3784(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3784(%r3)
	ld %r4, 120(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3792(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3792(%r3)
	ld %r4, 128(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3800(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3800(%r3)
	ld %r4, 136(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3808(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3808(%r3)
	ld %r4, 3816(%r3)
	addc %r4, %r4, %r7
	std %r4, 3816(%r3)
	ld %r4, 3824(%r3)
	addze %r4, %r4
	std %r4, 3824(%r3)
	ld %r4, 3784(%r3)
	std %r4, 888(%r3)
	ld %r4, 3792(%r3)
	std %r4, 896(%r3)
	ld %r4, 3800(%r3)
	std %r4, 904(%r3)
	ld %r4, 3808(%r3)
	std %r4, 912(%r3)
	ld %r4, 3816(%r3)
	std %r4, 920(%r3)
	ld %r4, 3824(%r3)
	std %r4, 928(%r3)
	ld %r4, 936(%r3)
	std %r4, 840(%r3)
	ld %r4, 944(%r3)
	std %r4, 848(%r3)
	ld %r4, 952(%r3)
	std %r4, 856(%r3)
	ld %r4, 960(%r3)
	std %r4, 864(%r3)
	ld %r4, 968(%r3)
	std %r4, 872(%r3)
	ld %r4, 976(%r3)
	std %r4, 880(%r3)
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 880(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 104(%r3)
	and %r4, %r4, %r8
	ld %r5, 840(%r3)
	addc %r5, %r5, %r4
	std %r5, 840(%r3)
	ld %r4, 112(%r3)
	and %r4, %r4, %r8
	ld %r5, 848(%r3)
	adde %r5, %r5, %r4
	std %r5, 848(%r3)
	ld %r4, 120(%r3)
	and %r4, %r4, %r8
	ld %r5, 856(%r3)
	adde %r5, %r5, %r4
	std %r5, 856(%r3)
	ld %r4, 128(%r3)
	and %r4, %r4, %r8
	ld %r5, 864(%r3)
	adde %r5, %r5, %r4
	std %r5, 864(%r3)
	ld %r4, 136(%r3)
	and %r4, %r4, %r8
	ld %r5, 872(%r3)
	adde %r5, %r5, %r4
	std %r5, 872(%r3)
	ld %r5, 880(%r3)
	addze %r5, %r5
	std %r5, 880(%r3)
	li %r12, 0
	ld %r4, 104(%r3)
	ld %r5, 840(%r3)
	subfc %r5, %r4, %r5
	std %r5, 840(%r3)
	ld %r4, 112(%r3)
	ld %r5, 848(%r3)
	subfe %r5, %r4, %r5
	std %r5, 848(%r3)
	ld %r4, 120(%r3)
	ld %r5, 856(%r3)
	subfe %r5, %r4, %r5
	std %r5, 856(%r3)
	ld %r4, 128(%r3)
	ld %r5, 864(%r3)
	subfe %r5, %r4, %r5
	std %r5, 864(%r3)
	ld %r4, 136(%r3)
	ld %r5, 872(%r3)
	subfe %r5, %r4, %r5
	std %r5, 872(%r3)
	ld %r5, 880(%r3)
	subfe %r5, %r12, %r5
	std %r5, 880(%r3)
	ld %r4, 880(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 104(%r3)
	and %r4, %r4, %r8
	ld %r5, 840(%r3)
	addc %r5, %r5, %r4
	std %r5, 840(%r3)
	ld %r4, 112(%r3)
	and %r4, %r4, %r8
	ld %r5, 848(%r3)
	adde %r5, %r5, %r4
	std %r5, 848(%r3)
	ld %r4, 120(%r3)
	and %r4, %r4, %r8
	ld %r5, 856(%r3)
	adde %r5, %r5, %r4
	std %r5, 856(%r3)
	ld %r4, 128(%r3)
	and %r4, %r4, %r8
	ld %r5, 864(%r3)
	adde %r5, %r5, %r4
	std %r5, 864(%r3)
	ld %r4, 136(%r3)
	and %r4, %r4, %r8
	ld %r5, 872(%r3)
	adde %r5, %r5, %r4
	std %r5, 872(%r3)
	ld %r5, 880(%r3)
	addze %r5, %r5
	std %r5, 880(%r3)
	ld %r4, 784(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	lis %r4, 10135
	ori %r4, %r4, 44025
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 18527
	ori %r4, %r4, 2236
	lis %r5, 24313
	ori %r5, %r5, 43361
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 64614
	ori %r5, %r5, 35413
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 936(%r3)
	lis %r4, -7634
	ori %r4, %r4, 13331
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 49206
	ori %r4, %r4, 15092
	lis %r5, 19225
	ori %r5, %r5, 64180
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 11856
	ori %r5, %r5, 7669
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 944(%r3)
	lis %r4, 12976
	ori %r4, %r4, 63943
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 16146
	ori %r4, %r4, 10057
	lis %r5, -14626
	ori %r5, %r5, 54750
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 30588
	ori %r5, %r5, 60249
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 952(%r3)
	lis %r4, 31
	ori %r4, %r4, 25737
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 50008
	ori %r4, %r4, 17404
	lis %r5, -7907
	ori %r5, %r5, 5077
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 3753
	ori %r5, %r5, 40041
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 960(%r3)
	lis %r4, -22283
	ori %r4, %r4, 39942
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 45072
	ori %r4, %r4, 23863
	lis %r5, 10856
	ori %r5, %r5, 43801
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 34475
	ori %r5, %r5, 62080
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 968(%r3)
	li %r4, 1224
	li %r5, 840
	li %r6, 936
	bl {vg_brainpoolp320r1_mul_mod_n}
	ld %r0, 1872(%r3)
	mtlr %r0
	blr
