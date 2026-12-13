// The functions of `src/internal/vg_x25519_fe51_sqn.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x25519_fe51_sqn:
	ld %r12, 1448(%r6)
	ld %r14, 1648(%r6)
	ld %r15, 1656(%r6)
	ld %r16, 1664(%r6)
	ld %r17, 1672(%r6)
	ld %r18, 1680(%r6)
	rldicr %r19, %r14, 4, 59
	rldicr %r14, %r14, 9, 54
	rldicr %r20, %r15, 5, 58
	rldicr %r21, %r16, 5, 58
	rldicr %r22, %r17, 5, 58
	rldicr %r23, %r18, 5, 58
	mulld %r4, %r14, %r19
	rldicl %r7, %r4, 51, 13
	mulhdu %r28, %r14, %r19
	mulld %r4, %r14, %r20
	rldicl %r8, %r4, 51, 13
	mulhdu %r29, %r14, %r20
	mulld %r4, %r14, %r21
	rldicl %r9, %r4, 51, 13
	mulhdu %r30, %r14, %r21
	mulld %r4, %r14, %r22
	rldicl %r10, %r4, 51, 13
	mulhdu %r31, %r14, %r22
	mulld %r4, %r14, %r23
	rldicl %r11, %r4, 51, 13
	mulhdu %r5, %r14, %r23
	rldicr %r19, %r15, 4, 59
	rldicr %r15, %r15, 9, 54
	li %r24, 19
	mulld %r23, %r23, %r24
	mulld %r4, %r15, %r19
	rldicl %r4, %r4, 51, 13
	add %r9, %r9, %r4
	mulhdu %r4, %r15, %r19
	add %r30, %r30, %r4
	mulld %r4, %r15, %r21
	rldicl %r4, %r4, 51, 13
	add %r10, %r10, %r4
	mulhdu %r4, %r15, %r21
	add %r31, %r31, %r4
	mulld %r4, %r15, %r22
	rldicl %r4, %r4, 51, 13
	add %r11, %r11, %r4
	mulhdu %r4, %r15, %r22
	add %r5, %r5, %r4
	mulld %r4, %r15, %r23
	rldicl %r4, %r4, 51, 13
	add %r7, %r7, %r4
	mulhdu %r4, %r15, %r23
	add %r28, %r28, %r4
	rldicr %r19, %r16, 4, 59
	rldicr %r16, %r16, 9, 54
	mulld %r22, %r22, %r24
	mulld %r4, %r16, %r19
	rldicl %r4, %r4, 51, 13
	add %r11, %r11, %r4
	mulhdu %r4, %r16, %r19
	add %r5, %r5, %r4
	mulld %r4, %r16, %r22
	rldicl %r4, %r4, 51, 13
	add %r7, %r7, %r4
	mulhdu %r4, %r16, %r22
	add %r28, %r28, %r4
	mulld %r4, %r16, %r23
	rldicl %r4, %r4, 51, 13
	add %r8, %r8, %r4
	mulhdu %r4, %r16, %r23
	add %r29, %r29, %r4
	rldicr %r17, %r17, 8, 55
	mulld %r4, %r17, %r22
	rldicl %r4, %r4, 51, 13
	add %r8, %r8, %r4
	mulhdu %r4, %r17, %r22
	add %r29, %r29, %r4
	rldicr %r17, %r17, 1, 62
	mulld %r4, %r17, %r23
	rldicl %r4, %r4, 51, 13
	add %r9, %r9, %r4
	mulhdu %r4, %r17, %r23
	add %r30, %r30, %r4
	rldicr %r18, %r18, 8, 55
	mulld %r4, %r18, %r23
	rldicl %r4, %r4, 51, 13
	add %r10, %r10, %r4
	mulhdu %r4, %r18, %r23
	add %r31, %r31, %r4
	add %r8, %r8, %r28
	add %r9, %r9, %r29
	add %r10, %r10, %r30
	add %r11, %r11, %r31
	li %r4, 1
	rldicr %r4, %r4, 51, 12
	addi %r4, %r4, -1
	li %r15, 19
	and %r14, %r5, %r4
	rldicl %r5, %r5, 13, 51
	mulld %r14, %r14, %r15
	mulld %r5, %r5, %r15
	add %r7, %r7, %r14
	add %r8, %r8, %r5
	rldicl %r16, %r7, 13, 51
	rldicl %r17, %r8, 13, 51
	rldicl %r18, %r9, 13, 51
	rldicl %r19, %r10, 13, 51
	rldicl %r20, %r11, 13, 51
	and %r7, %r7, %r4
	and %r8, %r8, %r4
	and %r9, %r9, %r4
	and %r10, %r10, %r4
	and %r11, %r11, %r4
	mulld %r20, %r20, %r15
	add %r7, %r7, %r20
	add %r8, %r8, %r16
	add %r9, %r9, %r17
	add %r10, %r10, %r18
	add %r11, %r11, %r19
	std %r7, 1648(%r6)
	std %r8, 1656(%r6)
	std %r9, 1664(%r6)
	std %r10, 1672(%r6)
	std %r11, 1680(%r6)
20:
	or %r14, %r7, %r7
	or %r15, %r8, %r8
	or %r16, %r9, %r9
	or %r17, %r10, %r10
	or %r18, %r11, %r11
	rldicr %r19, %r14, 4, 59
	rldicr %r14, %r14, 9, 54
	rldicr %r20, %r15, 5, 58
	rldicr %r21, %r16, 5, 58
	rldicr %r22, %r17, 5, 58
	rldicr %r23, %r18, 5, 58
	mulld %r4, %r14, %r19
	rldicl %r7, %r4, 51, 13
	mulhdu %r28, %r14, %r19
	mulld %r4, %r14, %r20
	rldicl %r8, %r4, 51, 13
	mulhdu %r29, %r14, %r20
	mulld %r4, %r14, %r21
	rldicl %r9, %r4, 51, 13
	mulhdu %r30, %r14, %r21
	mulld %r4, %r14, %r22
	rldicl %r10, %r4, 51, 13
	mulhdu %r31, %r14, %r22
	mulld %r4, %r14, %r23
	rldicl %r11, %r4, 51, 13
	mulhdu %r5, %r14, %r23
	rldicr %r19, %r15, 4, 59
	rldicr %r15, %r15, 9, 54
	li %r24, 19
	mulld %r23, %r23, %r24
	mulld %r4, %r15, %r19
	rldicl %r4, %r4, 51, 13
	add %r9, %r9, %r4
	mulhdu %r4, %r15, %r19
	add %r30, %r30, %r4
	mulld %r4, %r15, %r21
	rldicl %r4, %r4, 51, 13
	add %r10, %r10, %r4
	mulhdu %r4, %r15, %r21
	add %r31, %r31, %r4
	mulld %r4, %r15, %r22
	rldicl %r4, %r4, 51, 13
	add %r11, %r11, %r4
	mulhdu %r4, %r15, %r22
	add %r5, %r5, %r4
	mulld %r4, %r15, %r23
	rldicl %r4, %r4, 51, 13
	add %r7, %r7, %r4
	mulhdu %r4, %r15, %r23
	add %r28, %r28, %r4
	rldicr %r19, %r16, 4, 59
	rldicr %r16, %r16, 9, 54
	mulld %r22, %r22, %r24
	mulld %r4, %r16, %r19
	rldicl %r4, %r4, 51, 13
	add %r11, %r11, %r4
	mulhdu %r4, %r16, %r19
	add %r5, %r5, %r4
	mulld %r4, %r16, %r22
	rldicl %r4, %r4, 51, 13
	add %r7, %r7, %r4
	mulhdu %r4, %r16, %r22
	add %r28, %r28, %r4
	mulld %r4, %r16, %r23
	rldicl %r4, %r4, 51, 13
	add %r8, %r8, %r4
	mulhdu %r4, %r16, %r23
	add %r29, %r29, %r4
	rldicr %r17, %r17, 8, 55
	mulld %r4, %r17, %r22
	rldicl %r4, %r4, 51, 13
	add %r8, %r8, %r4
	mulhdu %r4, %r17, %r22
	add %r29, %r29, %r4
	rldicr %r17, %r17, 1, 62
	mulld %r4, %r17, %r23
	rldicl %r4, %r4, 51, 13
	add %r9, %r9, %r4
	mulhdu %r4, %r17, %r23
	add %r30, %r30, %r4
	rldicr %r18, %r18, 8, 55
	mulld %r4, %r18, %r23
	rldicl %r4, %r4, 51, 13
	add %r10, %r10, %r4
	mulhdu %r4, %r18, %r23
	add %r31, %r31, %r4
	add %r8, %r8, %r28
	add %r9, %r9, %r29
	add %r10, %r10, %r30
	add %r11, %r11, %r31
	li %r4, 1
	rldicr %r4, %r4, 51, 12
	addi %r4, %r4, -1
	li %r15, 19
	and %r14, %r5, %r4
	rldicl %r5, %r5, 13, 51
	mulld %r14, %r14, %r15
	mulld %r5, %r5, %r15
	add %r7, %r7, %r14
	add %r8, %r8, %r5
	rldicl %r16, %r7, 13, 51
	rldicl %r17, %r8, 13, 51
	rldicl %r18, %r9, 13, 51
	rldicl %r19, %r10, 13, 51
	rldicl %r20, %r11, 13, 51
	and %r7, %r7, %r4
	and %r8, %r8, %r4
	and %r9, %r9, %r4
	and %r10, %r10, %r4
	and %r11, %r11, %r4
	mulld %r20, %r20, %r15
	add %r7, %r7, %r20
	add %r8, %r8, %r16
	add %r9, %r9, %r17
	add %r10, %r10, %r18
	add %r11, %r11, %r19
	std %r7, 1648(%r6)
	std %r8, 1656(%r6)
	std %r9, 1664(%r6)
	std %r10, 1672(%r6)
	std %r11, 1680(%r6)
	addi %r12, %r12, -1
	cmpldi %cr0, %r12, 0
	bne %cr0, 20b
	blr
