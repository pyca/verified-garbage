// The functions of `src/internal/vg_brainpoolp256r1_inv_mod_n.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_inv_mod_n:
	mflr %r0
	std %r0, 1512(%r3)
	li %r4, 0
	addi %r4, %r4, -2
	std %r4, 3920(%r3)
	li %r31, 10
	ld %r4, 96(%r3)
	std %r4, 608(%r3)
	ld %r4, 104(%r3)
	std %r4, 616(%r3)
	ld %r4, 112(%r3)
	std %r4, 624(%r3)
	ld %r4, 120(%r3)
	std %r4, 632(%r3)
	li %r4, 0
	std %r4, 640(%r3)
	ld %r4, 1248(%r3)
	std %r4, 648(%r3)
	ld %r4, 1256(%r3)
	std %r4, 656(%r3)
	ld %r4, 1264(%r3)
	std %r4, 664(%r3)
	ld %r4, 1272(%r3)
	std %r4, 672(%r3)
	li %r4, 0
	std %r4, 680(%r3)
	li %r4, 0
	std %r4, 688(%r3)
	li %r4, 0
	std %r4, 696(%r3)
	li %r4, 0
	std %r4, 704(%r3)
	li %r4, 0
	std %r4, 712(%r3)
	li %r4, 0
	std %r4, 720(%r3)
	li %r4, 0
	std %r4, 728(%r3)
	li %r4, 0
	std %r4, 736(%r3)
	li %r4, 0
	std %r4, 744(%r3)
	li %r4, 0
	std %r4, 752(%r3)
	li %r4, 0
	std %r4, 760(%r3)
	li %r4, 1
	std %r4, 728(%r3)
20:
	ld %r4, 608(%r3)
	std %r4, 3840(%r3)
	ld %r4, 648(%r3)
	std %r4, 3848(%r3)
	ld %r11, 3920(%r3)
	li %r12, 0
	ld %r8, 3840(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3848(%r3)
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
	ld %r5, 3840(%r3)
	ld %r7, 3848(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3840(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3848(%r3)
	std %r8, 3888(%r3)
	std %r4, 3896(%r3)
	std %r9, 3904(%r3)
	std %r6, 3912(%r3)
	li %r12, 0
	ld %r8, 3840(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3848(%r3)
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
	ld %r5, 3840(%r3)
	ld %r7, 3848(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3840(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3848(%r3)
	ld %r5, 3888(%r3)
	ld %r7, 3904(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3888(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3904(%r3)
	ld %r5, 3896(%r3)
	ld %r7, 3912(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3896(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3912(%r3)
	li %r12, 0
	ld %r8, 3840(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3848(%r3)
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
	ld %r5, 3840(%r3)
	ld %r7, 3848(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3840(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	rldicl %r0, %r0, 49, 15
	std %r0, 3848(%r3)
	ld %r5, 3888(%r3)
	ld %r7, 3904(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3888(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3904(%r3)
	ld %r5, 3896(%r3)
	ld %r7, 3912(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3896(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3912(%r3)
	li %r12, 0
	ld %r8, 3840(%r3)
	rldicr %r8, %r8, 49, 14
	rldicl %r8, %r8, 15, 49
	li %r0, 1
	rldicr %r0, %r0, 31, 32
	add %r8, %r8, %r0
	ld %r9, 3848(%r3)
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
	ld %r5, 3888(%r3)
	ld %r7, 3904(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3888(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3904(%r3)
	ld %r5, 3896(%r3)
	ld %r7, 3912(%r3)
	mulld %r0, %r8, %r5
	mulld %r10, %r4, %r7
	add %r0, %r0, %r10
	std %r0, 3896(%r3)
	mulld %r0, %r9, %r5
	mulld %r10, %r6, %r7
	add %r0, %r0, %r10
	std %r0, 3912(%r3)
	std %r11, 3920(%r3)
	ld %r5, 3888(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3896(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 608(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 648(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3840(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 616(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 656(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3848(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 624(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 664(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3856(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 632(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 672(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3864(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 640(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 680(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3872(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3840(%r3)
	ld %r0, 3848(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 768(%r3)
	ld %r4, 3848(%r3)
	ld %r0, 3856(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 776(%r3)
	ld %r4, 3856(%r3)
	ld %r0, 3864(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 784(%r3)
	ld %r4, 3864(%r3)
	ld %r0, 3872(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 792(%r3)
	ld %r4, 3872(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 800(%r3)
	ld %r5, 3904(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3912(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 608(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 648(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3840(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 616(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 656(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3848(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 624(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 664(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3856(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 632(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 672(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3864(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 640(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 680(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3872(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3840(%r3)
	ld %r0, 3848(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 808(%r3)
	ld %r4, 3848(%r3)
	ld %r0, 3856(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 816(%r3)
	ld %r4, 3856(%r3)
	ld %r0, 3864(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 824(%r3)
	ld %r4, 3864(%r3)
	ld %r0, 3872(%r3)
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 832(%r3)
	ld %r4, 3872(%r3)
	rldicl %r0, %r4, 1, 63
	li %r5, 0
	subf %r0, %r0, %r5
	rldicl %r4, %r4, 5, 59
	rldicr %r0, %r0, 5, 58
	add %r4, %r4, %r0
	std %r4, 840(%r3)
	ld %r4, 768(%r3)
	std %r4, 608(%r3)
	ld %r4, 776(%r3)
	std %r4, 616(%r3)
	ld %r4, 784(%r3)
	std %r4, 624(%r3)
	ld %r4, 792(%r3)
	std %r4, 632(%r3)
	ld %r4, 800(%r3)
	std %r4, 640(%r3)
	ld %r4, 808(%r3)
	std %r4, 648(%r3)
	ld %r4, 816(%r3)
	std %r4, 656(%r3)
	ld %r4, 824(%r3)
	std %r4, 664(%r3)
	ld %r4, 832(%r3)
	std %r4, 672(%r3)
	ld %r4, 840(%r3)
	std %r4, 680(%r3)
	ld %r5, 3888(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3896(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 688(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 728(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3840(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 696(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 736(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3848(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 704(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 744(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3856(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 712(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 752(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3864(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 720(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 760(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3872(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3840(%r3)
	lis %r5, -1025
	ori %r5, %r5, 48829
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 52148
	ori %r5, %r5, 3817
	mulld %r5, %r4, %r5
	ld %r4, 3872(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3880(%r3)
	li %r7, 0
	ld %r4, 96(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3840(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3840(%r3)
	ld %r4, 104(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3848(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3848(%r3)
	ld %r4, 112(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3856(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3856(%r3)
	ld %r4, 120(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3864(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3864(%r3)
	ld %r4, 3872(%r3)
	addc %r4, %r4, %r7
	std %r4, 3872(%r3)
	ld %r4, 3880(%r3)
	addze %r4, %r4
	std %r4, 3880(%r3)
	ld %r4, 3848(%r3)
	std %r4, 768(%r3)
	ld %r4, 3856(%r3)
	std %r4, 776(%r3)
	ld %r4, 3864(%r3)
	std %r4, 784(%r3)
	ld %r4, 3872(%r3)
	std %r4, 792(%r3)
	ld %r4, 3880(%r3)
	std %r4, 800(%r3)
	ld %r5, 3904(%r3)
	rldicl %r0, %r5, 1, 63
	li %r6, 0
	subf %r6, %r0, %r6
	xor %r5, %r5, %r6
	subf %r5, %r6, %r5
	ld %r7, 3912(%r3)
	rldicl %r0, %r7, 1, 63
	li %r8, 0
	subf %r8, %r0, %r8
	xor %r7, %r7, %r8
	subf %r7, %r8, %r7
	and %r9, %r5, %r6
	and %r0, %r7, %r8
	add %r9, %r9, %r0
	li %r10, 0
	ld %r4, 688(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 728(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3840(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 696(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 736(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3848(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 704(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 744(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3856(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 712(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 752(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3864(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 720(%r3)
	xor %r4, %r4, %r6
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	ld %r4, 760(%r3)
	xor %r4, %r4, %r8
	mulld %r0, %r7, %r4
	mulhdu %r4, %r7, %r4
	addc %r9, %r9, %r0
	adde %r10, %r10, %r4
	std %r9, 3872(%r3)
	or %r9, %r10, %r10
	li %r10, 0
	ld %r4, 3840(%r3)
	lis %r5, -1025
	ori %r5, %r5, 48829
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 52148
	ori %r5, %r5, 3817
	mulld %r5, %r4, %r5
	ld %r4, 3872(%r3)
	rldicl %r0, %r4, 1, 63
	li %r6, 0
	subf %r0, %r0, %r6
	std %r0, 3880(%r3)
	li %r7, 0
	ld %r4, 96(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3840(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3840(%r3)
	ld %r4, 104(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3848(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3848(%r3)
	ld %r4, 112(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3856(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3856(%r3)
	ld %r4, 120(%r3)
	mulld %r0, %r5, %r4
	mulhdu %r4, %r5, %r4
	ld %r6, 3864(%r3)
	addc %r0, %r0, %r6
	addze %r4, %r4
	addc %r0, %r0, %r7
	addze %r7, %r4
	std %r0, 3864(%r3)
	ld %r4, 3872(%r3)
	addc %r4, %r4, %r7
	std %r4, 3872(%r3)
	ld %r4, 3880(%r3)
	addze %r4, %r4
	std %r4, 3880(%r3)
	ld %r4, 3848(%r3)
	std %r4, 728(%r3)
	ld %r4, 3856(%r3)
	std %r4, 736(%r3)
	ld %r4, 3864(%r3)
	std %r4, 744(%r3)
	ld %r4, 3872(%r3)
	std %r4, 752(%r3)
	ld %r4, 3880(%r3)
	std %r4, 760(%r3)
	ld %r4, 768(%r3)
	std %r4, 688(%r3)
	ld %r4, 776(%r3)
	std %r4, 696(%r3)
	ld %r4, 784(%r3)
	std %r4, 704(%r3)
	ld %r4, 792(%r3)
	std %r4, 712(%r3)
	ld %r4, 800(%r3)
	std %r4, 720(%r3)
	addi %r31, %r31, -1
	cmpldi %cr0, %r31, 0
	bne %cr0, 20b
	ld %r4, 720(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 96(%r3)
	and %r4, %r4, %r8
	ld %r5, 688(%r3)
	addc %r5, %r5, %r4
	std %r5, 688(%r3)
	ld %r4, 104(%r3)
	and %r4, %r4, %r8
	ld %r5, 696(%r3)
	adde %r5, %r5, %r4
	std %r5, 696(%r3)
	ld %r4, 112(%r3)
	and %r4, %r4, %r8
	ld %r5, 704(%r3)
	adde %r5, %r5, %r4
	std %r5, 704(%r3)
	ld %r4, 120(%r3)
	and %r4, %r4, %r8
	ld %r5, 712(%r3)
	adde %r5, %r5, %r4
	std %r5, 712(%r3)
	ld %r5, 720(%r3)
	addze %r5, %r5
	std %r5, 720(%r3)
	li %r12, 0
	ld %r4, 96(%r3)
	ld %r5, 688(%r3)
	subfc %r5, %r4, %r5
	std %r5, 688(%r3)
	ld %r4, 104(%r3)
	ld %r5, 696(%r3)
	subfe %r5, %r4, %r5
	std %r5, 696(%r3)
	ld %r4, 112(%r3)
	ld %r5, 704(%r3)
	subfe %r5, %r4, %r5
	std %r5, 704(%r3)
	ld %r4, 120(%r3)
	ld %r5, 712(%r3)
	subfe %r5, %r4, %r5
	std %r5, 712(%r3)
	ld %r5, 720(%r3)
	subfe %r5, %r12, %r5
	std %r5, 720(%r3)
	ld %r4, 720(%r3)
	rldicl %r8, %r4, 1, 63
	li %r5, 0
	subf %r8, %r8, %r5
	ld %r4, 96(%r3)
	and %r4, %r4, %r8
	ld %r5, 688(%r3)
	addc %r5, %r5, %r4
	std %r5, 688(%r3)
	ld %r4, 104(%r3)
	and %r4, %r4, %r8
	ld %r5, 696(%r3)
	adde %r5, %r5, %r4
	std %r5, 696(%r3)
	ld %r4, 112(%r3)
	and %r4, %r4, %r8
	ld %r5, 704(%r3)
	adde %r5, %r5, %r4
	std %r5, 704(%r3)
	ld %r4, 120(%r3)
	and %r4, %r4, %r8
	ld %r5, 712(%r3)
	adde %r5, %r5, %r4
	std %r5, 712(%r3)
	ld %r5, 720(%r3)
	addze %r5, %r5
	std %r5, 720(%r3)
	ld %r4, 640(%r3)
	rldicl %r6, %r4, 1, 63
	li %r5, 0
	subf %r6, %r6, %r5
	lis %r4, 22529
	ori %r4, %r4, 31929
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 2676
	ori %r4, %r4, 31563
	lis %r5, 14364
	ori %r5, %r5, 37321
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 36051
	ori %r5, %r5, 56156
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 768(%r3)
	lis %r4, 29883
	ori %r4, %r4, 44353
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 22237
	ori %r4, %r4, 20221
	lis %r5, 6013
	ori %r5, %r5, 52578
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 24196
	ori %r5, %r5, 22522
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 776(%r3)
	lis %r4, 3989
	ori %r4, %r4, 1665
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 43394
	ori %r4, %r4, 14721
	lis %r5, 11985
	ori %r5, %r5, 1038
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 62465
	ori %r5, %r5, 21488
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 784(%r3)
	lis %r4, -22779
	ori %r4, %r4, 62062
	rldicr %r4, %r4, 32, 31
	oris %r4, %r4, 61319
	ori %r4, %r4, 19239
	lis %r5, 757
	ori %r5, %r5, 25964
	rldicr %r5, %r5, 32, 31
	oris %r5, %r5, 45671
	ori %r5, %r5, 24213
	xor %r5, %r5, %r4
	and %r5, %r5, %r6
	xor %r4, %r4, %r5
	std %r4, 792(%r3)
	li %r4, 992
	li %r5, 688
	li %r6, 768
	bl {vg_brainpoolp256r1_mul_mod_n}
	ld %r0, 1512(%r3)
	mtlr %r0
	blr
