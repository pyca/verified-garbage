// The functions of `src/internal/vg_mlkem768_keygen_body.rs` of `verified-garbage-asm-powerpc64le`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_keygen_body:
	mflr %r0
	std %r24, 840(%r6)
	std %r25, 848(%r6)
	std %r26, 856(%r6)
	std %r27, 864(%r6)
	std %r28, 872(%r6)
	std %r29, 880(%r6)
	std %r30, 888(%r6)
	std %r31, 896(%r6)
	std %r0, 904(%r6)
	addi %r30, %r3, 0
	addi %r29, %r4, 0
	addi %r28, %r5, 0
	addi %r31, %r6, 0
	li %r0, 3
	stb %r0, 1184(%r31)
	li %r0, 0
	std %r0, 0(%r31)
	std %r0, 8(%r31)
	std %r0, 16(%r31)
	std %r0, 24(%r31)
	std %r0, 32(%r31)
	std %r0, 40(%r31)
	std %r0, 48(%r31)
	std %r0, 56(%r31)
	std %r0, 64(%r31)
	std %r0, 72(%r31)
	std %r0, 80(%r31)
	std %r0, 88(%r31)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	std %r0, 112(%r31)
	std %r0, 120(%r31)
	std %r0, 128(%r31)
	std %r0, 136(%r31)
	std %r0, 144(%r31)
	std %r0, 152(%r31)
	std %r0, 160(%r31)
	std %r0, 168(%r31)
	std %r0, 176(%r31)
	std %r0, 184(%r31)
	std %r0, 192(%r31)
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 72
	addi %r6, %r30, 0
	li %r7, 32
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 72
	addi %r6, %r31, 1184
	li %r7, 1
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 72
	li %r6, 6
	addi %r7, %r31, 200
	bl {vg_keccak_pad_scratch}
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 72
	addi %r6, %r31, 920
	li %r7, 64
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 920
	addi %r9, %r31, 1248
	li %r5, 4
20:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 20b
	li %r26, 0
21:
	stb %r26, 984(%r31)
	li %r0, 0
	std %r0, 0(%r31)
	std %r0, 8(%r31)
	std %r0, 16(%r31)
	std %r0, 24(%r31)
	std %r0, 32(%r31)
	std %r0, 40(%r31)
	std %r0, 48(%r31)
	std %r0, 56(%r31)
	std %r0, 64(%r31)
	std %r0, 72(%r31)
	std %r0, 80(%r31)
	std %r0, 88(%r31)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	std %r0, 112(%r31)
	std %r0, 120(%r31)
	std %r0, 128(%r31)
	std %r0, 136(%r31)
	std %r0, 144(%r31)
	std %r0, 152(%r31)
	std %r0, 160(%r31)
	std %r0, 168(%r31)
	std %r0, 176(%r31)
	std %r0, 184(%r31)
	std %r0, 192(%r31)
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r31, 952
	li %r7, 33
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 136
	li %r6, 31
	addi %r7, %r31, 200
	bl {vg_keccak_pad_scratch}
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r31, 1056
	li %r7, 128
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r31, 1056
	rldicr %r4, %r26, 10, 53
	add %r4, %r31, %r4
	addi %r4, %r4, 5120
	bl {vg_mlkem_cbd2}
	rldicr %r3, %r26, 10, 53
	add %r3, %r31, %r3
	addi %r3, %r3, 5120
	addi %r4, %r31, 18432
	bl {vg_mlkem_ntt}
	addi %r26, %r26, 1
	addi %r0, %r26, -6
	cmpldi %cr0, %r0, 0
	bne %cr0, 21b
	li %r24, 1
	li %r26, 0
22:
	addi %r3, %r31, 13312
	li %r4, 0
	li %r5, 32
23:
	std %r4, 0(%r3)
	std %r4, 8(%r3)
	std %r4, 16(%r3)
	std %r4, 24(%r3)
	addi %r3, %r3, 32
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 23b
	li %r25, 0
24:
	rldicr %r7, %r26, 8, 55
	add %r7, %r7, %r25
	addi %r8, %r7, 1
	addi %r3, %r31, 1248
	addi %r4, %r31, 15360
	addi %r5, %r31, 26624
	addi %r6, %r31, 27648
	bl {vg_mlkem_sample_ntt_x2}
	and %r24, %r24, %r3
	and %r24, %r24, %r4
	std %r4, 1288(%r31)
	cmpldi %cr0, %r3, 0
	beq %cr0, 25f
	addi %r4, %r31, 15360
	b 26f
25:
	rldicr %r4, %r25, 10, 53
	add %r4, %r31, %r4
	addi %r4, %r4, 5120
26:
	addi %r3, %r31, 13312
	rldicr %r5, %r25, 10, 53
	add %r5, %r31, %r5
	addi %r5, %r5, 5120
	addi %r6, %r31, 18432
	bl {vg_mlkem_multiply_add_ntts}
	addi %r25, %r25, 1
	addi %r0, %r25, -3
	ld %r3, 1288(%r31)
	cmpldi %cr0, %r3, 0
	beq %cr0, 27f
	addi %r4, %r31, 26624
	b 28f
27:
	rldicr %r4, %r25, 10, 53
	add %r4, %r31, %r4
	addi %r4, %r4, 5120
28:
	addi %r3, %r31, 13312
	rldicr %r5, %r25, 10, 53
	add %r5, %r31, %r5
	addi %r5, %r5, 5120
	addi %r6, %r31, 18432
	bl {vg_mlkem_multiply_add_ntts}
	addi %r25, %r25, 1
	addi %r0, %r25, -2
	cmpldi %cr0, %r0, 0
	bne %cr0, 24b
	stb %r25, 1280(%r31)
	stb %r26, 1281(%r31)
	addi %r3, %r31, 1248
	addi %r4, %r31, 15360
	addi %r5, %r31, 16384
	bl {vg_mlkem_sample_ntt}
	and %r24, %r24, %r3
	cmpldi %cr0, %r3, 0
	beq %cr0, 29f
	addi %r4, %r31, 15360
	b 210f
29:
	rldicr %r4, %r25, 10, 53
	add %r4, %r31, %r4
	addi %r4, %r4, 5120
210:
	addi %r3, %r31, 13312
	rldicr %r5, %r25, 10, 53
	add %r5, %r31, %r5
	addi %r5, %r5, 5120
	addi %r6, %r31, 18432
	bl {vg_mlkem_multiply_add_ntts}
	addi %r25, %r25, 1
	addi %r0, %r25, -3
	addi %r3, %r31, 13312
	rldicr %r4, %r26, 10, 53
	add %r4, %r31, %r4
	addi %r4, %r4, 8192
	bl {vg_mlkem_add}
	addi %r3, %r31, 13312
	li %r0, 384
	mulld %r0, %r26, %r0
	add %r4, %r29, %r0
	bl {vg_mlkem_encode12}
	addi %r26, %r26, 1
	addi %r0, %r26, -3
	cmpldi %cr0, %r0, 0
	bne %cr0, 22b
	li %r26, 0
211:
	rldicr %r3, %r26, 10, 53
	add %r3, %r31, %r3
	addi %r3, %r3, 5120
	li %r0, 384
	mulld %r0, %r26, %r0
	add %r4, %r28, %r0
	bl {vg_mlkem_encode12}
	addi %r26, %r26, 1
	addi %r0, %r26, -3
	cmpldi %cr0, %r0, 0
	bne %cr0, 211b
	addi %r3, %r31, 1248
	addi %r9, %r29, 1152
	li %r5, 4
212:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 212b
	addi %r3, %r29, 0
	addi %r9, %r28, 1152
	li %r5, 148
213:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 213b
	li %r0, 0
	std %r0, 0(%r31)
	std %r0, 8(%r31)
	std %r0, 16(%r31)
	std %r0, 24(%r31)
	std %r0, 32(%r31)
	std %r0, 40(%r31)
	std %r0, 48(%r31)
	std %r0, 56(%r31)
	std %r0, 64(%r31)
	std %r0, 72(%r31)
	std %r0, 80(%r31)
	std %r0, 88(%r31)
	std %r0, 96(%r31)
	std %r0, 104(%r31)
	std %r0, 112(%r31)
	std %r0, 120(%r31)
	std %r0, 128(%r31)
	std %r0, 136(%r31)
	std %r0, 144(%r31)
	std %r0, 152(%r31)
	std %r0, 160(%r31)
	std %r0, 168(%r31)
	std %r0, 176(%r31)
	std %r0, 184(%r31)
	std %r0, 192(%r31)
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r29, 0
	li %r7, 1184
	addi %r8, %r31, 200
	bl {vg_keccak_absorb_scratch}
	addi %r5, %r3, 0
	addi %r3, %r31, 0
	li %r4, 136
	li %r6, 6
	addi %r7, %r31, 200
	bl {vg_keccak_pad_scratch}
	li %r5, 0
	addi %r3, %r31, 0
	li %r4, 136
	addi %r6, %r28, 2336
	li %r7, 32
	addi %r8, %r31, 200
	bl {vg_keccak_squeeze_scratch}
	addi %r3, %r30, 32
	addi %r9, %r28, 2368
	li %r5, 4
214:
	ld %r0, 0(%r3)
	std %r0, 0(%r9)
	addi %r3, %r3, 8
	addi %r9, %r9, 8
	addi %r5, %r5, -1
	cmpldi %cr0, %r5, 0
	bne %cr0, 214b
	addi %r3, %r24, 0
	ld %r0, 904(%r31)
	mtlr %r0
	ld %r24, 840(%r31)
	ld %r25, 848(%r31)
	ld %r26, 856(%r31)
	ld %r27, 864(%r31)
	ld %r28, 872(%r31)
	ld %r29, 880(%r31)
	ld %r30, 888(%r31)
	ld %r31, 896(%r31)
	blr
	.p2align 6
