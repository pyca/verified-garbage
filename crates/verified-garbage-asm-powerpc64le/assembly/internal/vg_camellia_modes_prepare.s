// The functions of `src/internal/vg_camellia_modes_prepare.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_modes_prepare:
	or %r4, %r28, %r28
	or %r9, %r29, %r29
	or %r10, %r30, %r30
	or %r11, %r31, %r31
	or %r12, %r3, %r3
	or %r0, %r28, %r28
	or %r8, %r6, %r6
	std %r14, 2944(%r8)
	std %r15, 2952(%r8)
	std %r16, 2960(%r8)
	std %r17, 2968(%r8)
	std %r18, 2976(%r8)
	std %r19, 2984(%r8)
	std %r20, 2992(%r8)
	std %r21, 3000(%r8)
	std %r22, 3008(%r8)
	std %r23, 3016(%r8)
	std %r24, 3024(%r8)
	std %r25, 3032(%r8)
	std %r26, 3040(%r8)
	std %r27, 3048(%r8)
	std %r28, 3056(%r8)
	std %r29, 3064(%r8)
	std %r30, 3072(%r8)
	std %r31, 3080(%r8)
	lis %r22, 255
	ori %r22, %r22, 255
	rldicr %r22, %r22, 32, 31
	oris %r22, %r22, 255
	ori %r22, %r22, 255
	std %r22, 384(%r8)
	lis %r22, -256
	ori %r22, %r22, 65280
	rldicr %r22, %r22, 32, 31
	oris %r22, %r22, 65280
	ori %r22, %r22, 65280
	std %r22, 392(%r8)
	lis %r22, 255
	ori %r22, %r22, 65280
	rldicr %r22, %r22, 32, 31
	oris %r22, %r22, 0
	ori %r22, %r22, 0
	std %r22, 400(%r8)
	lis %r22, 0
	ori %r22, %r22, 0
	rldicr %r22, %r22, 32, 31
	oris %r22, %r22, 255
	ori %r22, %r22, 65280
	std %r22, 408(%r8)
	lis %r22, 0
	ori %r22, %r22, 255
	rldicr %r22, %r22, 32, 31
	oris %r22, %r22, 65280
	ori %r22, %r22, 0
	std %r22, 416(%r8)
	addi %r22, %r4, -18
	cmpldi %cr0, %r5, 0
	beq %cr0, 20f
	cmpldi %cr0, %r22, 0
	beq %cr0, 22f
	addi %r7, %r8, 2816
	addi %r3, %r3, 256
	li %r23, 30
	b 23f
22:
	addi %r7, %r8, 2304
	addi %r3, %r3, 192
	li %r23, 22
23:
	addi %r4, %r8, 768
	ld %r14, 0(%r3)
	or %r15, %r14, %r14
	or %r16, %r14, %r14
	or %r17, %r14, %r14
	or %r18, %r14, %r14
	or %r19, %r14, %r14
	or %r20, %r14, %r14
	or %r21, %r14, %r14
	lis %r26, 0
	ori %r26, %r26, 0
	rldicr %r26, %r26, 32, 31
	oris %r26, %r26, 65535
	ori %r26, %r26, 0
	lis %r27, 0
	ori %r27, %r27, 65280
	rldicr %r27, %r27, 32, 31
	oris %r27, %r27, 0
	ori %r27, %r27, 65280
	lis %r29, 21845
	ori %r29, %r29, 21845
	rldicr %r29, %r29, 32, 31
	oris %r29, %r29, 21845
	ori %r29, %r29, 21845
	lis %r30, 13107
	ori %r30, %r30, 13107
	rldicr %r30, %r30, 32, 31
	oris %r30, %r30, 13107
	ori %r30, %r30, 13107
	lis %r31, 3855
	ori %r31, %r31, 3855
	rldicr %r31, %r31, 32, 31
	oris %r31, %r31, 3855
	ori %r31, %r31, 3855
	rldicl %r22, %r14, 48, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r26
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 16, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 48, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r26
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 16, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 48, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r26
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 16, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 48, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r26
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 16, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 48, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r26
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 16, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 48, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r26
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 16, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 48, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r26
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 16, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 48, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r26
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 16, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 56, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r27
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 8, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 56, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r27
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 8, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 56, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r27
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 8, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 56, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r27
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 8, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 56, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r27
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 8, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 56, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r27
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 8, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 56, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r27
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 8, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 56, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r27
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 8, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 60, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r31
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 4, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 60, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r31
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 4, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 60, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r31
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 4, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 60, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r31
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 4, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r14, 62, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r30
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 2, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 62, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r30
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 2, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r18, 62, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r30
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 2, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 62, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r30
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 2, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r14, 63, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r29
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 1, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r16, 63, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r29
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 1, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r18, 63, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r29
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 1, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r20, 63, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r29
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 1, 0
	xor %r20, %r20, %r22
	std %r14, 0(%r4)
	std %r15, 8(%r4)
	std %r16, 16(%r4)
	std %r17, 24(%r4)
	std %r18, 32(%r4)
	std %r19, 40(%r4)
	std %r20, 48(%r4)
	std %r21, 56(%r4)
	addi %r4, %r4, 64
	ld %r14, 8(%r3)
	or %r15, %r14, %r14
	or %r16, %r14, %r14
	or %r17, %r14, %r14
	or %r18, %r14, %r14
	or %r19, %r14, %r14
	or %r20, %r14, %r14
	or %r21, %r14, %r14
	lis %r26, 0
	ori %r26, %r26, 0
	rldicr %r26, %r26, 32, 31
	oris %r26, %r26, 65535
	ori %r26, %r26, 0
	lis %r27, 0
	ori %r27, %r27, 65280
	rldicr %r27, %r27, 32, 31
	oris %r27, %r27, 0
	ori %r27, %r27, 65280
	lis %r29, 21845
	ori %r29, %r29, 21845
	rldicr %r29, %r29, 32, 31
	oris %r29, %r29, 21845
	ori %r29, %r29, 21845
	lis %r30, 13107
	ori %r30, %r30, 13107
	rldicr %r30, %r30, 32, 31
	oris %r30, %r30, 13107
	ori %r30, %r30, 13107
	lis %r31, 3855
	ori %r31, %r31, 3855
	rldicr %r31, %r31, 32, 31
	oris %r31, %r31, 3855
	ori %r31, %r31, 3855
	rldicl %r22, %r14, 48, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r26
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 16, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 48, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r26
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 16, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 48, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r26
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 16, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 48, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r26
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 16, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 48, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r26
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 16, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 48, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r26
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 16, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 48, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r26
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 16, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 48, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r26
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 16, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 56, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r27
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 8, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 56, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r27
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 8, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 56, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r27
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 8, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 56, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r27
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 8, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 56, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r27
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 8, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 56, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r27
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 8, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 56, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r27
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 8, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 56, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r27
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 8, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 60, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r31
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 4, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 60, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r31
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 4, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 60, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r31
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 4, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 60, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r31
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 4, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r14, 62, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r30
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 2, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 62, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r30
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 2, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r18, 62, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r30
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 2, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 62, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r30
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 2, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r14, 63, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r29
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 1, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r16, 63, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r29
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 1, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r18, 63, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r29
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 1, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r20, 63, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r29
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 1, 0
	xor %r20, %r20, %r22
	std %r14, 0(%r4)
	std %r15, 8(%r4)
	std %r16, 16(%r4)
	std %r17, 24(%r4)
	std %r18, 32(%r4)
	std %r19, 40(%r4)
	std %r20, 48(%r4)
	std %r21, 56(%r4)
	addi %r4, %r4, 64
	addi %r3, %r3, -8
24:
	ld %r14, 0(%r3)
	or %r15, %r14, %r14
	or %r16, %r14, %r14
	or %r17, %r14, %r14
	or %r18, %r14, %r14
	or %r19, %r14, %r14
	or %r20, %r14, %r14
	or %r21, %r14, %r14
	lis %r26, 0
	ori %r26, %r26, 0
	rldicr %r26, %r26, 32, 31
	oris %r26, %r26, 65535
	ori %r26, %r26, 0
	lis %r27, 0
	ori %r27, %r27, 65280
	rldicr %r27, %r27, 32, 31
	oris %r27, %r27, 0
	ori %r27, %r27, 65280
	lis %r29, 21845
	ori %r29, %r29, 21845
	rldicr %r29, %r29, 32, 31
	oris %r29, %r29, 21845
	ori %r29, %r29, 21845
	lis %r30, 13107
	ori %r30, %r30, 13107
	rldicr %r30, %r30, 32, 31
	oris %r30, %r30, 13107
	ori %r30, %r30, 13107
	lis %r31, 3855
	ori %r31, %r31, 3855
	rldicr %r31, %r31, 32, 31
	oris %r31, %r31, 3855
	ori %r31, %r31, 3855
	rldicl %r22, %r14, 48, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r26
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 16, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 48, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r26
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 16, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 48, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r26
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 16, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 48, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r26
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 16, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 48, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r26
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 16, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 48, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r26
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 16, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 48, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r26
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 16, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 48, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r26
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 16, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 56, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r27
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 8, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 56, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r27
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 8, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 56, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r27
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 8, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 56, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r27
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 8, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 56, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r27
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 8, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 56, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r27
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 8, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 56, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r27
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 8, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 56, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r27
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 8, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 60, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r31
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 4, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 60, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r31
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 4, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 60, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r31
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 4, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 60, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r31
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 4, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r14, 62, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r30
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 2, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 62, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r30
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 2, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r18, 62, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r30
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 2, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 62, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r30
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 2, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r14, 63, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r29
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 1, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r16, 63, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r29
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 1, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r18, 63, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r29
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 1, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r20, 63, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r29
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 1, 0
	xor %r20, %r20, %r22
	std %r14, 0(%r4)
	std %r15, 8(%r4)
	std %r16, 16(%r4)
	std %r17, 24(%r4)
	std %r18, 32(%r4)
	std %r19, 40(%r4)
	std %r20, 48(%r4)
	std %r21, 56(%r4)
	addi %r4, %r4, 64
	addi %r3, %r3, -8
	addi %r23, %r23, -1
	cmpldi %cr0, %r23, 0
	bne %cr0, 24b
	addi %r3, %r3, -8
	ld %r14, 0(%r3)
	or %r15, %r14, %r14
	or %r16, %r14, %r14
	or %r17, %r14, %r14
	or %r18, %r14, %r14
	or %r19, %r14, %r14
	or %r20, %r14, %r14
	or %r21, %r14, %r14
	lis %r26, 0
	ori %r26, %r26, 0
	rldicr %r26, %r26, 32, 31
	oris %r26, %r26, 65535
	ori %r26, %r26, 0
	lis %r27, 0
	ori %r27, %r27, 65280
	rldicr %r27, %r27, 32, 31
	oris %r27, %r27, 0
	ori %r27, %r27, 65280
	lis %r29, 21845
	ori %r29, %r29, 21845
	rldicr %r29, %r29, 32, 31
	oris %r29, %r29, 21845
	ori %r29, %r29, 21845
	lis %r30, 13107
	ori %r30, %r30, 13107
	rldicr %r30, %r30, 32, 31
	oris %r30, %r30, 13107
	ori %r30, %r30, 13107
	lis %r31, 3855
	ori %r31, %r31, 3855
	rldicr %r31, %r31, 32, 31
	oris %r31, %r31, 3855
	ori %r31, %r31, 3855
	rldicl %r22, %r14, 48, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r26
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 16, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 48, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r26
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 16, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 48, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r26
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 16, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 48, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r26
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 16, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 48, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r26
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 16, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 48, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r26
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 16, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 48, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r26
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 16, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 48, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r26
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 16, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 56, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r27
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 8, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 56, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r27
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 8, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 56, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r27
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 8, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 56, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r27
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 8, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 56, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r27
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 8, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 56, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r27
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 8, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 56, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r27
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 8, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 56, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r27
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 8, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 60, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r31
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 4, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 60, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r31
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 4, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 60, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r31
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 4, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 60, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r31
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 4, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r14, 62, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r30
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 2, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 62, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r30
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 2, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r18, 62, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r30
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 2, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 62, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r30
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 2, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r14, 63, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r29
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 1, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r16, 63, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r29
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 1, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r18, 63, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r29
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 1, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r20, 63, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r29
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 1, 0
	xor %r20, %r20, %r22
	std %r14, 0(%r4)
	std %r15, 8(%r4)
	std %r16, 16(%r4)
	std %r17, 24(%r4)
	std %r18, 32(%r4)
	std %r19, 40(%r4)
	std %r20, 48(%r4)
	std %r21, 56(%r4)
	addi %r4, %r4, 64
	ld %r14, 8(%r3)
	or %r15, %r14, %r14
	or %r16, %r14, %r14
	or %r17, %r14, %r14
	or %r18, %r14, %r14
	or %r19, %r14, %r14
	or %r20, %r14, %r14
	or %r21, %r14, %r14
	lis %r26, 0
	ori %r26, %r26, 0
	rldicr %r26, %r26, 32, 31
	oris %r26, %r26, 65535
	ori %r26, %r26, 0
	lis %r27, 0
	ori %r27, %r27, 65280
	rldicr %r27, %r27, 32, 31
	oris %r27, %r27, 0
	ori %r27, %r27, 65280
	lis %r29, 21845
	ori %r29, %r29, 21845
	rldicr %r29, %r29, 32, 31
	oris %r29, %r29, 21845
	ori %r29, %r29, 21845
	lis %r30, 13107
	ori %r30, %r30, 13107
	rldicr %r30, %r30, 32, 31
	oris %r30, %r30, 13107
	ori %r30, %r30, 13107
	lis %r31, 3855
	ori %r31, %r31, 3855
	rldicr %r31, %r31, 32, 31
	oris %r31, %r31, 3855
	ori %r31, %r31, 3855
	rldicl %r22, %r14, 48, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r26
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 16, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 48, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r26
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 16, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 48, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r26
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 16, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 48, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r26
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 16, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 48, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r26
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 16, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 48, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r26
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 16, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 48, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r26
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 16, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 48, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r26
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 16, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 56, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r27
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 8, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 56, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r27
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 8, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 56, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r27
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 8, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 56, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r27
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 8, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 56, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r27
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 8, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 56, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r27
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 8, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 56, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r27
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 8, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 56, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r27
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 8, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 60, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r31
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 4, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 60, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r31
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 4, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 60, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r31
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 4, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 60, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r31
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 4, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r14, 62, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r30
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 2, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 62, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r30
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 2, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r18, 62, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r30
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 2, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 62, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r30
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 2, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r14, 63, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r29
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 1, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r16, 63, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r29
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 1, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r18, 63, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r29
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 1, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r20, 63, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r29
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 1, 0
	xor %r20, %r20, %r22
	std %r14, 0(%r4)
	std %r15, 8(%r4)
	std %r16, 16(%r4)
	std %r17, 24(%r4)
	std %r18, 32(%r4)
	std %r19, 40(%r4)
	std %r20, 48(%r4)
	std %r21, 56(%r4)
	addi %r4, %r4, 64
	b 21f
20:
	cmpldi %cr0, %r22, 0
	beq %cr0, 25f
	addi %r7, %r8, 2816
	li %r23, 34
	b 26f
25:
	addi %r7, %r8, 2304
	li %r23, 26
26:
	addi %r4, %r8, 768
27:
	ld %r14, 0(%r3)
	or %r15, %r14, %r14
	or %r16, %r14, %r14
	or %r17, %r14, %r14
	or %r18, %r14, %r14
	or %r19, %r14, %r14
	or %r20, %r14, %r14
	or %r21, %r14, %r14
	lis %r26, 0
	ori %r26, %r26, 0
	rldicr %r26, %r26, 32, 31
	oris %r26, %r26, 65535
	ori %r26, %r26, 0
	lis %r27, 0
	ori %r27, %r27, 65280
	rldicr %r27, %r27, 32, 31
	oris %r27, %r27, 0
	ori %r27, %r27, 65280
	lis %r29, 21845
	ori %r29, %r29, 21845
	rldicr %r29, %r29, 32, 31
	oris %r29, %r29, 21845
	ori %r29, %r29, 21845
	lis %r30, 13107
	ori %r30, %r30, 13107
	rldicr %r30, %r30, 32, 31
	oris %r30, %r30, 13107
	ori %r30, %r30, 13107
	lis %r31, 3855
	ori %r31, %r31, 3855
	rldicr %r31, %r31, 32, 31
	oris %r31, %r31, 3855
	ori %r31, %r31, 3855
	rldicl %r22, %r14, 48, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r26
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 16, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 48, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r26
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 16, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 48, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r26
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 16, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 48, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r26
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 16, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 48, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r26
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 16, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 48, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r26
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 16, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 48, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r26
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 16, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 48, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r26
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 16, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 56, 0
	xor %r22, %r22, %r14
	and %r22, %r22, %r27
	xor %r14, %r14, %r22
	rldicl %r22, %r22, 8, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 56, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r27
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 8, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 56, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r27
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 8, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 56, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r27
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 8, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r18, 56, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r27
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 8, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 56, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r27
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 8, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r20, 56, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r27
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 8, 0
	xor %r20, %r20, %r22
	rldicl %r22, %r21, 56, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r27
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 8, 0
	xor %r21, %r21, %r22
	rldicl %r22, %r14, 60, 0
	xor %r22, %r22, %r18
	and %r22, %r22, %r31
	xor %r18, %r18, %r22
	rldicl %r22, %r22, 4, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 60, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r31
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 4, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r16, 60, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r31
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 4, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r17, 60, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r31
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 4, 0
	xor %r17, %r17, %r22
	rldicl %r22, %r14, 62, 0
	xor %r22, %r22, %r16
	and %r22, %r22, %r30
	xor %r16, %r16, %r22
	rldicl %r22, %r22, 2, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r15, 62, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r30
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 2, 0
	xor %r15, %r15, %r22
	rldicl %r22, %r18, 62, 0
	xor %r22, %r22, %r20
	and %r22, %r22, %r30
	xor %r20, %r20, %r22
	rldicl %r22, %r22, 2, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r19, 62, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r30
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 2, 0
	xor %r19, %r19, %r22
	rldicl %r22, %r14, 63, 0
	xor %r22, %r22, %r15
	and %r22, %r22, %r29
	xor %r15, %r15, %r22
	rldicl %r22, %r22, 1, 0
	xor %r14, %r14, %r22
	rldicl %r22, %r16, 63, 0
	xor %r22, %r22, %r17
	and %r22, %r22, %r29
	xor %r17, %r17, %r22
	rldicl %r22, %r22, 1, 0
	xor %r16, %r16, %r22
	rldicl %r22, %r18, 63, 0
	xor %r22, %r22, %r19
	and %r22, %r22, %r29
	xor %r19, %r19, %r22
	rldicl %r22, %r22, 1, 0
	xor %r18, %r18, %r22
	rldicl %r22, %r20, 63, 0
	xor %r22, %r22, %r21
	and %r22, %r22, %r29
	xor %r21, %r21, %r22
	rldicl %r22, %r22, 1, 0
	xor %r20, %r20, %r22
	std %r14, 0(%r4)
	std %r15, 8(%r4)
	std %r16, 16(%r4)
	std %r17, 24(%r4)
	std %r18, 32(%r4)
	std %r19, 40(%r4)
	std %r20, 48(%r4)
	std %r21, 56(%r4)
	addi %r4, %r4, 64
	addi %r3, %r3, 8
	addi %r23, %r23, -1
	cmpldi %cr0, %r23, 0
	bne %cr0, 27b
21:
	ld %r14, 2944(%r8)
	ld %r15, 2952(%r8)
	ld %r16, 2960(%r8)
	ld %r17, 2968(%r8)
	ld %r18, 2976(%r8)
	ld %r19, 2984(%r8)
	ld %r20, 2992(%r8)
	ld %r21, 3000(%r8)
	ld %r22, 3008(%r8)
	ld %r23, 3016(%r8)
	ld %r24, 3024(%r8)
	ld %r25, 3032(%r8)
	ld %r26, 3040(%r8)
	ld %r27, 3048(%r8)
	ld %r28, 3056(%r8)
	ld %r29, 3064(%r8)
	ld %r30, 3072(%r8)
	ld %r31, 3080(%r8)
	or %r5, %r6, %r6
	or %r3, %r12, %r12
	or %r28, %r0, %r0
	or %r29, %r9, %r9
	or %r30, %r10, %r10
	or %r31, %r11, %r11
	blr
	.p2align 6
