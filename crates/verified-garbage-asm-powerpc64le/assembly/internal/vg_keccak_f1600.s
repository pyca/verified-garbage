// The functions of `src/internal/vg_keccak_f1600.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600:
	std %r2, 32(%r4)
	std %r14, 40(%r4)
	std %r15, 48(%r4)
	std %r16, 56(%r4)
	std %r17, 64(%r4)
	std %r18, 72(%r4)
	std %r19, 80(%r4)
	std %r20, 88(%r4)
	std %r21, 96(%r4)
	std %r22, 104(%r4)
	std %r23, 112(%r4)
	std %r24, 120(%r4)
	std %r25, 128(%r4)
	std %r26, 136(%r4)
	std %r27, 144(%r4)
	std %r28, 152(%r4)
	std %r29, 160(%r4)
	std %r30, 168(%r4)
	std %r31, 176(%r4)
	std %r3, 8(%r4)
	lis %r0, -32768
	rldicr %r0, %r0, 32, 31
	std %r0, 16(%r4)
	ld %r2, 0(%r3)
	ld %r7, 8(%r3)
	ld %r8, 16(%r3)
	ld %r9, 24(%r3)
	ld %r10, 32(%r3)
	ld %r11, 40(%r3)
	ld %r12, 48(%r3)
	ld %r14, 56(%r3)
	ld %r15, 64(%r3)
	ld %r16, 72(%r3)
	ld %r17, 80(%r3)
	ld %r18, 88(%r3)
	ld %r19, 96(%r3)
	ld %r20, 104(%r3)
	ld %r21, 112(%r3)
	ld %r22, 120(%r3)
	ld %r23, 128(%r3)
	ld %r24, 136(%r3)
	ld %r25, 144(%r3)
	ld %r26, 152(%r3)
	ld %r27, 160(%r3)
	ld %r28, 168(%r3)
	ld %r29, 176(%r3)
	ld %r30, 184(%r3)
	ld %r31, 192(%r3)
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 1
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32898
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32906
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32768
	xoris %r2, %r2, 32768
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32907
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 1
	xoris %r2, %r2, 32768
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32897
	xoris %r2, %r2, 32768
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32777
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 138
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 136
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32777
	xoris %r2, %r2, 32768
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 10
	xoris %r2, %r2, 32768
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32907
	xoris %r2, %r2, 32768
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 139
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32905
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32771
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32770
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 128
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32778
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 10
	xoris %r2, %r2, 32768
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32897
	xoris %r2, %r2, 32768
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32896
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 1
	xoris %r2, %r2, 32768
	xor %r0, %r2, %r11
	xor %r0, %r0, %r17
	xor %r0, %r0, %r22
	xor %r0, %r0, %r27
	xor %r5, %r7, %r12
	xor %r5, %r5, %r18
	xor %r5, %r5, %r23
	xor %r5, %r5, %r28
	xor %r6, %r8, %r14
	xor %r6, %r6, %r19
	xor %r6, %r6, %r24
	xor %r6, %r6, %r29
	rldicl %r3, %r6, 1, 0
	xor %r3, %r3, %r0
	xor %r7, %r7, %r3
	xor %r12, %r12, %r3
	xor %r18, %r18, %r3
	xor %r23, %r23, %r3
	xor %r28, %r28, %r3
	xor %r3, %r9, %r15
	xor %r3, %r3, %r20
	xor %r3, %r3, %r25
	xor %r3, %r3, %r30
	std %r9, 0(%r4)
	rldicl %r9, %r3, 1, 0
	xor %r9, %r9, %r5
	xor %r8, %r8, %r9
	xor %r14, %r14, %r9
	xor %r19, %r19, %r9
	xor %r24, %r24, %r9
	xor %r29, %r29, %r9
	xor %r9, %r10, %r16
	xor %r9, %r9, %r21
	xor %r9, %r9, %r26
	xor %r9, %r9, %r31
	rldicl %r0, %r0, 1, 0
	xor %r0, %r0, %r3
	xor %r10, %r10, %r0
	xor %r16, %r16, %r0
	xor %r21, %r21, %r0
	xor %r26, %r26, %r0
	xor %r31, %r31, %r0
	rldicl %r5, %r5, 1, 0
	xor %r5, %r5, %r9
	xor %r2, %r2, %r5
	xor %r11, %r11, %r5
	xor %r17, %r17, %r5
	xor %r22, %r22, %r5
	xor %r27, %r27, %r5
	rldicl %r3, %r9, 1, 0
	xor %r3, %r3, %r6
	xor %r15, %r15, %r3
	xor %r20, %r20, %r3
	xor %r25, %r25, %r3
	xor %r30, %r30, %r3
	ld %r6, 0(%r4)
	xor %r6, %r6, %r3
	rldicl %r9, %r25, 21, 0
	rldicl %r25, %r24, 15, 0
	rldicl %r24, %r18, 10, 0
	rldicl %r18, %r14, 6, 0
	rldicl %r14, %r17, 3, 0
	rldicl %r17, %r7, 1, 0
	rldicl %r7, %r12, 44, 0
	rldicl %r12, %r16, 20, 0
	rldicl %r16, %r29, 61, 0
	rldicl %r29, %r21, 39, 0
	rldicl %r21, %r27, 18, 0
	rldicl %r27, %r8, 62, 0
	rldicl %r8, %r19, 43, 0
	rldicl %r19, %r20, 25, 0
	rldicl %r20, %r26, 8, 0
	rldicl %r26, %r30, 56, 0
	rldicl %r30, %r22, 41, 0
	rldicl %r22, %r10, 27, 0
	rldicl %r10, %r31, 14, 0
	rldicl %r31, %r28, 2, 0
	rldicl %r28, %r15, 55, 0
	rldicl %r15, %r23, 45, 0
	rldicl %r23, %r11, 36, 0
	rldicl %r11, %r6, 28, 0
	andc %r0, %r2, %r10
	andc %r5, %r7, %r2
	andc %r6, %r8, %r7
	xor %r2, %r2, %r6
	andc %r6, %r9, %r8
	xor %r7, %r7, %r6
	andc %r6, %r10, %r9
	xor %r8, %r8, %r6
	xor %r9, %r9, %r0
	xor %r10, %r10, %r5
	andc %r0, %r11, %r16
	andc %r5, %r12, %r11
	andc %r6, %r14, %r12
	xor %r11, %r11, %r6
	andc %r6, %r15, %r14
	xor %r12, %r12, %r6
	andc %r6, %r16, %r15
	xor %r14, %r14, %r6
	xor %r15, %r15, %r0
	xor %r16, %r16, %r5
	andc %r0, %r17, %r21
	andc %r5, %r18, %r17
	andc %r6, %r19, %r18
	xor %r17, %r17, %r6
	andc %r6, %r20, %r19
	xor %r18, %r18, %r6
	andc %r6, %r21, %r20
	xor %r19, %r19, %r6
	xor %r20, %r20, %r0
	xor %r21, %r21, %r5
	andc %r0, %r22, %r26
	andc %r5, %r23, %r22
	andc %r6, %r24, %r23
	xor %r22, %r22, %r6
	andc %r6, %r25, %r24
	xor %r23, %r23, %r6
	andc %r6, %r26, %r25
	xor %r24, %r24, %r6
	xor %r25, %r25, %r0
	xor %r26, %r26, %r5
	andc %r0, %r27, %r31
	andc %r5, %r28, %r27
	andc %r6, %r29, %r28
	xor %r27, %r27, %r6
	andc %r6, %r30, %r29
	xor %r28, %r28, %r6
	andc %r6, %r31, %r30
	xor %r29, %r29, %r6
	xor %r30, %r30, %r0
	xor %r31, %r31, %r5
	xori %r2, %r2, 32776
	xoris %r2, %r2, 32768
	ld %r0, 16(%r4)
	xor %r2, %r2, %r0
	std %r29, 184(%r4)
	std %r30, 192(%r4)
	std %r31, 200(%r4)
	addi %r0, %r26, 0
	addi %r5, %r27, 0
	addi %r6, %r28, 0
	ld %r26, 136(%r4)
	ld %r27, 144(%r4)
	ld %r28, 152(%r4)
	ld %r29, 160(%r4)
	ld %r30, 168(%r4)
	ld %r31, 176(%r4)
	ld %r3, 8(%r4)
	std %r2, 0(%r3)
	std %r7, 8(%r3)
	std %r8, 16(%r3)
	std %r9, 24(%r3)
	std %r10, 32(%r3)
	std %r11, 40(%r3)
	std %r12, 48(%r3)
	std %r14, 56(%r3)
	std %r15, 64(%r3)
	std %r16, 72(%r3)
	std %r17, 80(%r3)
	std %r18, 88(%r3)
	std %r19, 96(%r3)
	std %r20, 104(%r3)
	std %r21, 112(%r3)
	std %r22, 120(%r3)
	std %r23, 128(%r3)
	std %r24, 136(%r3)
	std %r25, 144(%r3)
	std %r0, 152(%r3)
	std %r5, 160(%r3)
	std %r6, 168(%r3)
	ld %r7, 184(%r4)
	std %r7, 176(%r3)
	ld %r8, 192(%r4)
	std %r8, 184(%r3)
	ld %r9, 200(%r4)
	std %r9, 192(%r3)
	ld %r2, 32(%r4)
	ld %r14, 40(%r4)
	ld %r15, 48(%r4)
	ld %r16, 56(%r4)
	ld %r17, 64(%r4)
	ld %r18, 72(%r4)
	ld %r19, 80(%r4)
	ld %r20, 88(%r4)
	ld %r21, 96(%r4)
	ld %r22, 104(%r4)
	ld %r23, 112(%r4)
	ld %r24, 120(%r4)
	ld %r25, 128(%r4)
	blr
	.p2align 6
