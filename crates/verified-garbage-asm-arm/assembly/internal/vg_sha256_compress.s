// The functions of `src/internal/vg_sha256_compress.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha256_compress:
	str r4, [r3, #68]
	str r5, [r3, #72]
	str r6, [r3, #76]
	str r7, [r3, #80]
	str r8, [r3, #84]
	str r9, [r3, #88]
	str r10, [r3, #92]
	str lr, [r3, #96]
	cmp r2, #0
	beq 20f
	str r2, [r3, #108]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr lr, [r0, #28]
21:
	str r1, [r3, #104]
	eor r2, r5, r6
	ldr r12, [r1, #0]
	rev r12, r12
	str r12, [r3, #0]
	add lr, lr, r12
	movw r12, #12184
	movt r12, #17034
	add lr, lr, r12
	eor r12, r9, r10
	and r12, r12, r8
	eor r12, r12, r10
	add lr, lr, r12
	eor r12, r8, r8, ror #5
	eor r12, r12, r8, ror #19
	add lr, lr, r12, ror #6
	add r7, r7, lr
	eor r12, r4, r4, ror #11
	eor r12, r12, r4, ror #20
	add lr, lr, r12, ror #2
	eor r12, r4, r5
	and r2, r2, r12
	eor r2, r2, r5
	add lr, lr, r2
	ldr r2, [r1, #4]
	rev r2, r2
	str r2, [r3, #4]
	add r10, r10, r2
	movw r2, #17553
	movt r2, #28983
	add r10, r10, r2
	eor r2, r8, r9
	and r2, r2, r7
	eor r2, r2, r9
	add r10, r10, r2
	eor r2, r7, r7, ror #5
	eor r2, r2, r7, ror #19
	add r10, r10, r2, ror #6
	add r6, r6, r10
	eor r2, lr, lr, ror #11
	eor r2, r2, lr, ror #20
	add r10, r10, r2, ror #2
	eor r2, lr, r4
	and r12, r12, r2
	eor r12, r12, r4
	add r10, r10, r12
	ldr r12, [r1, #8]
	rev r12, r12
	str r12, [r3, #8]
	add r9, r9, r12
	movw r12, #64463
	movt r12, #46528
	add r9, r9, r12
	eor r12, r7, r8
	and r12, r12, r6
	eor r12, r12, r8
	add r9, r9, r12
	eor r12, r6, r6, ror #5
	eor r12, r12, r6, ror #19
	add r9, r9, r12, ror #6
	add r5, r5, r9
	eor r12, r10, r10, ror #11
	eor r12, r12, r10, ror #20
	add r9, r9, r12, ror #2
	eor r12, r10, lr
	and r2, r2, r12
	eor r2, r2, lr
	add r9, r9, r2
	ldr r2, [r1, #12]
	rev r2, r2
	str r2, [r3, #12]
	add r8, r8, r2
	movw r2, #56229
	movt r2, #59829
	add r8, r8, r2
	eor r2, r6, r7
	and r2, r2, r5
	eor r2, r2, r7
	add r8, r8, r2
	eor r2, r5, r5, ror #5
	eor r2, r2, r5, ror #19
	add r8, r8, r2, ror #6
	add r4, r4, r8
	eor r2, r9, r9, ror #11
	eor r2, r2, r9, ror #20
	add r8, r8, r2, ror #2
	eor r2, r9, r10
	and r12, r12, r2
	eor r12, r12, r10
	add r8, r8, r12
	ldr r12, [r1, #16]
	rev r12, r12
	str r12, [r3, #16]
	add r7, r7, r12
	movw r12, #49755
	movt r12, #14678
	add r7, r7, r12
	eor r12, r5, r6
	and r12, r12, r4
	eor r12, r12, r6
	add r7, r7, r12
	eor r12, r4, r4, ror #5
	eor r12, r12, r4, ror #19
	add r7, r7, r12, ror #6
	add lr, lr, r7
	eor r12, r8, r8, ror #11
	eor r12, r12, r8, ror #20
	add r7, r7, r12, ror #2
	eor r12, r8, r9
	and r2, r2, r12
	eor r2, r2, r9
	add r7, r7, r2
	ldr r2, [r1, #20]
	rev r2, r2
	str r2, [r3, #20]
	add r6, r6, r2
	movw r2, #4593
	movt r2, #23025
	add r6, r6, r2
	eor r2, r4, r5
	and r2, r2, lr
	eor r2, r2, r5
	add r6, r6, r2
	eor r2, lr, lr, ror #5
	eor r2, r2, lr, ror #19
	add r6, r6, r2, ror #6
	add r10, r10, r6
	eor r2, r7, r7, ror #11
	eor r2, r2, r7, ror #20
	add r6, r6, r2, ror #2
	eor r2, r7, r8
	and r12, r12, r2
	eor r12, r12, r8
	add r6, r6, r12
	ldr r12, [r1, #24]
	rev r12, r12
	str r12, [r3, #24]
	add r5, r5, r12
	movw r12, #33444
	movt r12, #37439
	add r5, r5, r12
	eor r12, lr, r4
	and r12, r12, r10
	eor r12, r12, r4
	add r5, r5, r12
	eor r12, r10, r10, ror #5
	eor r12, r12, r10, ror #19
	add r5, r5, r12, ror #6
	add r9, r9, r5
	eor r12, r6, r6, ror #11
	eor r12, r12, r6, ror #20
	add r5, r5, r12, ror #2
	eor r12, r6, r7
	and r2, r2, r12
	eor r2, r2, r7
	add r5, r5, r2
	ldr r2, [r1, #28]
	rev r2, r2
	str r2, [r3, #28]
	add r4, r4, r2
	movw r2, #24277
	movt r2, #43804
	add r4, r4, r2
	eor r2, r10, lr
	and r2, r2, r9
	eor r2, r2, lr
	add r4, r4, r2
	eor r2, r9, r9, ror #5
	eor r2, r2, r9, ror #19
	add r4, r4, r2, ror #6
	add r8, r8, r4
	eor r2, r5, r5, ror #11
	eor r2, r2, r5, ror #20
	add r4, r4, r2, ror #2
	eor r2, r5, r6
	and r12, r12, r2
	eor r12, r12, r6
	add r4, r4, r12
	ldr r12, [r1, #32]
	rev r12, r12
	str r12, [r3, #32]
	add lr, lr, r12
	movw r12, #43672
	movt r12, #55303
	add lr, lr, r12
	eor r12, r9, r10
	and r12, r12, r8
	eor r12, r12, r10
	add lr, lr, r12
	eor r12, r8, r8, ror #5
	eor r12, r12, r8, ror #19
	add lr, lr, r12, ror #6
	add r7, r7, lr
	eor r12, r4, r4, ror #11
	eor r12, r12, r4, ror #20
	add lr, lr, r12, ror #2
	eor r12, r4, r5
	and r2, r2, r12
	eor r2, r2, r5
	add lr, lr, r2
	ldr r2, [r1, #36]
	rev r2, r2
	str r2, [r3, #36]
	add r10, r10, r2
	movw r2, #23297
	movt r2, #4739
	add r10, r10, r2
	eor r2, r8, r9
	and r2, r2, r7
	eor r2, r2, r9
	add r10, r10, r2
	eor r2, r7, r7, ror #5
	eor r2, r2, r7, ror #19
	add r10, r10, r2, ror #6
	add r6, r6, r10
	eor r2, lr, lr, ror #11
	eor r2, r2, lr, ror #20
	add r10, r10, r2, ror #2
	eor r2, lr, r4
	and r12, r12, r2
	eor r12, r12, r4
	add r10, r10, r12
	ldr r12, [r1, #40]
	rev r12, r12
	str r12, [r3, #40]
	add r9, r9, r12
	movw r12, #34238
	movt r12, #9265
	add r9, r9, r12
	eor r12, r7, r8
	and r12, r12, r6
	eor r12, r12, r8
	add r9, r9, r12
	eor r12, r6, r6, ror #5
	eor r12, r12, r6, ror #19
	add r9, r9, r12, ror #6
	add r5, r5, r9
	eor r12, r10, r10, ror #11
	eor r12, r12, r10, ror #20
	add r9, r9, r12, ror #2
	eor r12, r10, lr
	and r2, r2, r12
	eor r2, r2, lr
	add r9, r9, r2
	ldr r2, [r1, #44]
	rev r2, r2
	str r2, [r3, #44]
	add r8, r8, r2
	movw r2, #32195
	movt r2, #21772
	add r8, r8, r2
	eor r2, r6, r7
	and r2, r2, r5
	eor r2, r2, r7
	add r8, r8, r2
	eor r2, r5, r5, ror #5
	eor r2, r2, r5, ror #19
	add r8, r8, r2, ror #6
	add r4, r4, r8
	eor r2, r9, r9, ror #11
	eor r2, r2, r9, ror #20
	add r8, r8, r2, ror #2
	eor r2, r9, r10
	and r12, r12, r2
	eor r12, r12, r10
	add r8, r8, r12
	ldr r12, [r1, #48]
	rev r12, r12
	str r12, [r3, #48]
	add r7, r7, r12
	movw r12, #23924
	movt r12, #29374
	add r7, r7, r12
	eor r12, r5, r6
	and r12, r12, r4
	eor r12, r12, r6
	add r7, r7, r12
	eor r12, r4, r4, ror #5
	eor r12, r12, r4, ror #19
	add r7, r7, r12, ror #6
	add lr, lr, r7
	eor r12, r8, r8, ror #11
	eor r12, r12, r8, ror #20
	add r7, r7, r12, ror #2
	eor r12, r8, r9
	and r2, r2, r12
	eor r2, r2, r9
	add r7, r7, r2
	ldr r2, [r1, #52]
	rev r2, r2
	str r2, [r3, #52]
	add r6, r6, r2
	movw r2, #45566
	movt r2, #32990
	add r6, r6, r2
	eor r2, r4, r5
	and r2, r2, lr
	eor r2, r2, r5
	add r6, r6, r2
	eor r2, lr, lr, ror #5
	eor r2, r2, lr, ror #19
	add r6, r6, r2, ror #6
	add r10, r10, r6
	eor r2, r7, r7, ror #11
	eor r2, r2, r7, ror #20
	add r6, r6, r2, ror #2
	eor r2, r7, r8
	and r12, r12, r2
	eor r12, r12, r8
	add r6, r6, r12
	ldr r12, [r1, #56]
	rev r12, r12
	str r12, [r3, #56]
	add r5, r5, r12
	movw r12, #1703
	movt r12, #39900
	add r5, r5, r12
	eor r12, lr, r4
	and r12, r12, r10
	eor r12, r12, r4
	add r5, r5, r12
	eor r12, r10, r10, ror #5
	eor r12, r12, r10, ror #19
	add r5, r5, r12, ror #6
	add r9, r9, r5
	eor r12, r6, r6, ror #11
	eor r12, r12, r6, ror #20
	add r5, r5, r12, ror #2
	eor r12, r6, r7
	and r2, r2, r12
	eor r2, r2, r7
	add r5, r5, r2
	ldr r2, [r1, #60]
	rev r2, r2
	str r2, [r3, #60]
	add r4, r4, r2
	movw r2, #61812
	movt r2, #49563
	add r4, r4, r2
	eor r2, r10, lr
	and r2, r2, r9
	eor r2, r2, lr
	add r4, r4, r2
	eor r2, r9, r9, ror #5
	eor r2, r2, r9, ror #19
	add r4, r4, r2, ror #6
	add r8, r8, r4
	eor r2, r5, r5, ror #11
	eor r2, r2, r5, ror #20
	add r4, r4, r2, ror #2
	eor r2, r5, r6
	and r12, r12, r2
	eor r12, r12, r6
	add r4, r4, r12
	ldr r1, [r3, #4]
	ldr r2, [r3, #56]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #36]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #0]
	add r12, r12, r2
	str r12, [r3, #0]
	eor r2, r5, r6
	add lr, lr, r12
	movw r12, #27073
	movt r12, #58523
	add lr, lr, r12
	eor r12, r9, r10
	and r12, r12, r8
	eor r12, r12, r10
	add lr, lr, r12
	eor r12, r8, r8, ror #5
	eor r12, r12, r8, ror #19
	add lr, lr, r12, ror #6
	add r7, r7, lr
	eor r12, r4, r4, ror #11
	eor r12, r12, r4, ror #20
	add lr, lr, r12, ror #2
	eor r12, r4, r5
	and r2, r2, r12
	eor r2, r2, r5
	add lr, lr, r2
	ldr r1, [r3, #8]
	ldr r12, [r3, #60]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #40]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #4]
	add r2, r2, r12
	str r2, [r3, #4]
	eor r12, r4, r5
	add r10, r10, r2
	movw r2, #18310
	movt r2, #61374
	add r10, r10, r2
	eor r2, r8, r9
	and r2, r2, r7
	eor r2, r2, r9
	add r10, r10, r2
	eor r2, r7, r7, ror #5
	eor r2, r2, r7, ror #19
	add r10, r10, r2, ror #6
	add r6, r6, r10
	eor r2, lr, lr, ror #11
	eor r2, r2, lr, ror #20
	add r10, r10, r2, ror #2
	eor r2, lr, r4
	and r12, r12, r2
	eor r12, r12, r4
	add r10, r10, r12
	ldr r1, [r3, #12]
	ldr r2, [r3, #0]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #44]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #8]
	add r12, r12, r2
	str r12, [r3, #8]
	eor r2, lr, r4
	add r9, r9, r12
	movw r12, #40390
	movt r12, #4033
	add r9, r9, r12
	eor r12, r7, r8
	and r12, r12, r6
	eor r12, r12, r8
	add r9, r9, r12
	eor r12, r6, r6, ror #5
	eor r12, r12, r6, ror #19
	add r9, r9, r12, ror #6
	add r5, r5, r9
	eor r12, r10, r10, ror #11
	eor r12, r12, r10, ror #20
	add r9, r9, r12, ror #2
	eor r12, r10, lr
	and r2, r2, r12
	eor r2, r2, lr
	add r9, r9, r2
	ldr r1, [r3, #16]
	ldr r12, [r3, #4]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #48]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #12]
	add r2, r2, r12
	str r2, [r3, #12]
	eor r12, r10, lr
	add r8, r8, r2
	movw r2, #41420
	movt r2, #9228
	add r8, r8, r2
	eor r2, r6, r7
	and r2, r2, r5
	eor r2, r2, r7
	add r8, r8, r2
	eor r2, r5, r5, ror #5
	eor r2, r2, r5, ror #19
	add r8, r8, r2, ror #6
	add r4, r4, r8
	eor r2, r9, r9, ror #11
	eor r2, r2, r9, ror #20
	add r8, r8, r2, ror #2
	eor r2, r9, r10
	and r12, r12, r2
	eor r12, r12, r10
	add r8, r8, r12
	ldr r1, [r3, #20]
	ldr r2, [r3, #8]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #52]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #16]
	add r12, r12, r2
	str r12, [r3, #16]
	eor r2, r9, r10
	add r7, r7, r12
	movw r12, #11375
	movt r12, #11753
	add r7, r7, r12
	eor r12, r5, r6
	and r12, r12, r4
	eor r12, r12, r6
	add r7, r7, r12
	eor r12, r4, r4, ror #5
	eor r12, r12, r4, ror #19
	add r7, r7, r12, ror #6
	add lr, lr, r7
	eor r12, r8, r8, ror #11
	eor r12, r12, r8, ror #20
	add r7, r7, r12, ror #2
	eor r12, r8, r9
	and r2, r2, r12
	eor r2, r2, r9
	add r7, r7, r2
	ldr r1, [r3, #24]
	ldr r12, [r3, #12]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #56]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #20]
	add r2, r2, r12
	str r2, [r3, #20]
	eor r12, r8, r9
	add r6, r6, r2
	movw r2, #33962
	movt r2, #19060
	add r6, r6, r2
	eor r2, r4, r5
	and r2, r2, lr
	eor r2, r2, r5
	add r6, r6, r2
	eor r2, lr, lr, ror #5
	eor r2, r2, lr, ror #19
	add r6, r6, r2, ror #6
	add r10, r10, r6
	eor r2, r7, r7, ror #11
	eor r2, r2, r7, ror #20
	add r6, r6, r2, ror #2
	eor r2, r7, r8
	and r12, r12, r2
	eor r12, r12, r8
	add r6, r6, r12
	ldr r1, [r3, #28]
	ldr r2, [r3, #16]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #60]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #24]
	add r12, r12, r2
	str r12, [r3, #24]
	eor r2, r7, r8
	add r5, r5, r12
	movw r12, #43484
	movt r12, #23728
	add r5, r5, r12
	eor r12, lr, r4
	and r12, r12, r10
	eor r12, r12, r4
	add r5, r5, r12
	eor r12, r10, r10, ror #5
	eor r12, r12, r10, ror #19
	add r5, r5, r12, ror #6
	add r9, r9, r5
	eor r12, r6, r6, ror #11
	eor r12, r12, r6, ror #20
	add r5, r5, r12, ror #2
	eor r12, r6, r7
	and r2, r2, r12
	eor r2, r2, r7
	add r5, r5, r2
	ldr r1, [r3, #32]
	ldr r12, [r3, #20]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #0]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #28]
	add r2, r2, r12
	str r2, [r3, #28]
	eor r12, r6, r7
	add r4, r4, r2
	movw r2, #35034
	movt r2, #30457
	add r4, r4, r2
	eor r2, r10, lr
	and r2, r2, r9
	eor r2, r2, lr
	add r4, r4, r2
	eor r2, r9, r9, ror #5
	eor r2, r2, r9, ror #19
	add r4, r4, r2, ror #6
	add r8, r8, r4
	eor r2, r5, r5, ror #11
	eor r2, r2, r5, ror #20
	add r4, r4, r2, ror #2
	eor r2, r5, r6
	and r12, r12, r2
	eor r12, r12, r6
	add r4, r4, r12
	ldr r1, [r3, #36]
	ldr r2, [r3, #24]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #4]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #32]
	add r12, r12, r2
	str r12, [r3, #32]
	eor r2, r5, r6
	add lr, lr, r12
	movw r12, #20818
	movt r12, #38974
	add lr, lr, r12
	eor r12, r9, r10
	and r12, r12, r8
	eor r12, r12, r10
	add lr, lr, r12
	eor r12, r8, r8, ror #5
	eor r12, r12, r8, ror #19
	add lr, lr, r12, ror #6
	add r7, r7, lr
	eor r12, r4, r4, ror #11
	eor r12, r12, r4, ror #20
	add lr, lr, r12, ror #2
	eor r12, r4, r5
	and r2, r2, r12
	eor r2, r2, r5
	add lr, lr, r2
	ldr r1, [r3, #40]
	ldr r12, [r3, #28]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #8]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #36]
	add r2, r2, r12
	str r2, [r3, #36]
	eor r12, r4, r5
	add r10, r10, r2
	movw r2, #50797
	movt r2, #43057
	add r10, r10, r2
	eor r2, r8, r9
	and r2, r2, r7
	eor r2, r2, r9
	add r10, r10, r2
	eor r2, r7, r7, ror #5
	eor r2, r2, r7, ror #19
	add r10, r10, r2, ror #6
	add r6, r6, r10
	eor r2, lr, lr, ror #11
	eor r2, r2, lr, ror #20
	add r10, r10, r2, ror #2
	eor r2, lr, r4
	and r12, r12, r2
	eor r12, r12, r4
	add r10, r10, r12
	ldr r1, [r3, #44]
	ldr r2, [r3, #32]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #12]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #40]
	add r12, r12, r2
	str r12, [r3, #40]
	eor r2, lr, r4
	add r9, r9, r12
	movw r12, #10184
	movt r12, #45059
	add r9, r9, r12
	eor r12, r7, r8
	and r12, r12, r6
	eor r12, r12, r8
	add r9, r9, r12
	eor r12, r6, r6, ror #5
	eor r12, r12, r6, ror #19
	add r9, r9, r12, ror #6
	add r5, r5, r9
	eor r12, r10, r10, ror #11
	eor r12, r12, r10, ror #20
	add r9, r9, r12, ror #2
	eor r12, r10, lr
	and r2, r2, r12
	eor r2, r2, lr
	add r9, r9, r2
	ldr r1, [r3, #48]
	ldr r12, [r3, #36]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #16]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #44]
	add r2, r2, r12
	str r2, [r3, #44]
	eor r12, r10, lr
	add r8, r8, r2
	movw r2, #32711
	movt r2, #48985
	add r8, r8, r2
	eor r2, r6, r7
	and r2, r2, r5
	eor r2, r2, r7
	add r8, r8, r2
	eor r2, r5, r5, ror #5
	eor r2, r2, r5, ror #19
	add r8, r8, r2, ror #6
	add r4, r4, r8
	eor r2, r9, r9, ror #11
	eor r2, r2, r9, ror #20
	add r8, r8, r2, ror #2
	eor r2, r9, r10
	and r12, r12, r2
	eor r12, r12, r10
	add r8, r8, r12
	ldr r1, [r3, #52]
	ldr r2, [r3, #40]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #20]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #48]
	add r12, r12, r2
	str r12, [r3, #48]
	eor r2, r9, r10
	add r7, r7, r12
	movw r12, #3059
	movt r12, #50912
	add r7, r7, r12
	eor r12, r5, r6
	and r12, r12, r4
	eor r12, r12, r6
	add r7, r7, r12
	eor r12, r4, r4, ror #5
	eor r12, r12, r4, ror #19
	add r7, r7, r12, ror #6
	add lr, lr, r7
	eor r12, r8, r8, ror #11
	eor r12, r12, r8, ror #20
	add r7, r7, r12, ror #2
	eor r12, r8, r9
	and r2, r2, r12
	eor r2, r2, r9
	add r7, r7, r2
	ldr r1, [r3, #56]
	ldr r12, [r3, #44]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #24]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #52]
	add r2, r2, r12
	str r2, [r3, #52]
	eor r12, r8, r9
	add r6, r6, r2
	movw r2, #37191
	movt r2, #54695
	add r6, r6, r2
	eor r2, r4, r5
	and r2, r2, lr
	eor r2, r2, r5
	add r6, r6, r2
	eor r2, lr, lr, ror #5
	eor r2, r2, lr, ror #19
	add r6, r6, r2, ror #6
	add r10, r10, r6
	eor r2, r7, r7, ror #11
	eor r2, r2, r7, ror #20
	add r6, r6, r2, ror #2
	eor r2, r7, r8
	and r12, r12, r2
	eor r12, r12, r8
	add r6, r6, r12
	ldr r1, [r3, #60]
	ldr r2, [r3, #48]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #28]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #56]
	add r12, r12, r2
	str r12, [r3, #56]
	eor r2, r7, r8
	add r5, r5, r12
	movw r12, #25425
	movt r12, #1738
	add r5, r5, r12
	eor r12, lr, r4
	and r12, r12, r10
	eor r12, r12, r4
	add r5, r5, r12
	eor r12, r10, r10, ror #5
	eor r12, r12, r10, ror #19
	add r5, r5, r12, ror #6
	add r9, r9, r5
	eor r12, r6, r6, ror #11
	eor r12, r12, r6, ror #20
	add r5, r5, r12, ror #2
	eor r12, r6, r7
	and r2, r2, r12
	eor r2, r2, r7
	add r5, r5, r2
	ldr r1, [r3, #0]
	ldr r12, [r3, #52]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #32]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #60]
	add r2, r2, r12
	str r2, [r3, #60]
	eor r12, r6, r7
	add r4, r4, r2
	movw r2, #10599
	movt r2, #5161
	add r4, r4, r2
	eor r2, r10, lr
	and r2, r2, r9
	eor r2, r2, lr
	add r4, r4, r2
	eor r2, r9, r9, ror #5
	eor r2, r2, r9, ror #19
	add r4, r4, r2, ror #6
	add r8, r8, r4
	eor r2, r5, r5, ror #11
	eor r2, r2, r5, ror #20
	add r4, r4, r2, ror #2
	eor r2, r5, r6
	and r12, r12, r2
	eor r12, r12, r6
	add r4, r4, r12
	ldr r1, [r3, #4]
	ldr r2, [r3, #56]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #36]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #0]
	add r12, r12, r2
	str r12, [r3, #0]
	eor r2, r5, r6
	add lr, lr, r12
	movw r12, #2693
	movt r12, #10167
	add lr, lr, r12
	eor r12, r9, r10
	and r12, r12, r8
	eor r12, r12, r10
	add lr, lr, r12
	eor r12, r8, r8, ror #5
	eor r12, r12, r8, ror #19
	add lr, lr, r12, ror #6
	add r7, r7, lr
	eor r12, r4, r4, ror #11
	eor r12, r12, r4, ror #20
	add lr, lr, r12, ror #2
	eor r12, r4, r5
	and r2, r2, r12
	eor r2, r2, r5
	add lr, lr, r2
	ldr r1, [r3, #8]
	ldr r12, [r3, #60]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #40]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #4]
	add r2, r2, r12
	str r2, [r3, #4]
	eor r12, r4, r5
	add r10, r10, r2
	movw r2, #8504
	movt r2, #11803
	add r10, r10, r2
	eor r2, r8, r9
	and r2, r2, r7
	eor r2, r2, r9
	add r10, r10, r2
	eor r2, r7, r7, ror #5
	eor r2, r2, r7, ror #19
	add r10, r10, r2, ror #6
	add r6, r6, r10
	eor r2, lr, lr, ror #11
	eor r2, r2, lr, ror #20
	add r10, r10, r2, ror #2
	eor r2, lr, r4
	and r12, r12, r2
	eor r12, r12, r4
	add r10, r10, r12
	ldr r1, [r3, #12]
	ldr r2, [r3, #0]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #44]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #8]
	add r12, r12, r2
	str r12, [r3, #8]
	eor r2, lr, r4
	add r9, r9, r12
	movw r12, #28156
	movt r12, #19756
	add r9, r9, r12
	eor r12, r7, r8
	and r12, r12, r6
	eor r12, r12, r8
	add r9, r9, r12
	eor r12, r6, r6, ror #5
	eor r12, r12, r6, ror #19
	add r9, r9, r12, ror #6
	add r5, r5, r9
	eor r12, r10, r10, ror #11
	eor r12, r12, r10, ror #20
	add r9, r9, r12, ror #2
	eor r12, r10, lr
	and r2, r2, r12
	eor r2, r2, lr
	add r9, r9, r2
	ldr r1, [r3, #16]
	ldr r12, [r3, #4]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #48]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #12]
	add r2, r2, r12
	str r2, [r3, #12]
	eor r12, r10, lr
	add r8, r8, r2
	movw r2, #3347
	movt r2, #21304
	add r8, r8, r2
	eor r2, r6, r7
	and r2, r2, r5
	eor r2, r2, r7
	add r8, r8, r2
	eor r2, r5, r5, ror #5
	eor r2, r2, r5, ror #19
	add r8, r8, r2, ror #6
	add r4, r4, r8
	eor r2, r9, r9, ror #11
	eor r2, r2, r9, ror #20
	add r8, r8, r2, ror #2
	eor r2, r9, r10
	and r12, r12, r2
	eor r12, r12, r10
	add r8, r8, r12
	ldr r1, [r3, #20]
	ldr r2, [r3, #8]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #52]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #16]
	add r12, r12, r2
	str r12, [r3, #16]
	eor r2, r9, r10
	add r7, r7, r12
	movw r12, #29524
	movt r12, #25866
	add r7, r7, r12
	eor r12, r5, r6
	and r12, r12, r4
	eor r12, r12, r6
	add r7, r7, r12
	eor r12, r4, r4, ror #5
	eor r12, r12, r4, ror #19
	add r7, r7, r12, ror #6
	add lr, lr, r7
	eor r12, r8, r8, ror #11
	eor r12, r12, r8, ror #20
	add r7, r7, r12, ror #2
	eor r12, r8, r9
	and r2, r2, r12
	eor r2, r2, r9
	add r7, r7, r2
	ldr r1, [r3, #24]
	ldr r12, [r3, #12]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #56]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #20]
	add r2, r2, r12
	str r2, [r3, #20]
	eor r12, r8, r9
	add r6, r6, r2
	movw r2, #2747
	movt r2, #30314
	add r6, r6, r2
	eor r2, r4, r5
	and r2, r2, lr
	eor r2, r2, r5
	add r6, r6, r2
	eor r2, lr, lr, ror #5
	eor r2, r2, lr, ror #19
	add r6, r6, r2, ror #6
	add r10, r10, r6
	eor r2, r7, r7, ror #11
	eor r2, r2, r7, ror #20
	add r6, r6, r2, ror #2
	eor r2, r7, r8
	and r12, r12, r2
	eor r12, r12, r8
	add r6, r6, r12
	ldr r1, [r3, #28]
	ldr r2, [r3, #16]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #60]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #24]
	add r12, r12, r2
	str r12, [r3, #24]
	eor r2, r7, r8
	add r5, r5, r12
	movw r12, #51502
	movt r12, #33218
	add r5, r5, r12
	eor r12, lr, r4
	and r12, r12, r10
	eor r12, r12, r4
	add r5, r5, r12
	eor r12, r10, r10, ror #5
	eor r12, r12, r10, ror #19
	add r5, r5, r12, ror #6
	add r9, r9, r5
	eor r12, r6, r6, ror #11
	eor r12, r12, r6, ror #20
	add r5, r5, r12, ror #2
	eor r12, r6, r7
	and r2, r2, r12
	eor r2, r2, r7
	add r5, r5, r2
	ldr r1, [r3, #32]
	ldr r12, [r3, #20]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #0]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #28]
	add r2, r2, r12
	str r2, [r3, #28]
	eor r12, r6, r7
	add r4, r4, r2
	movw r2, #11397
	movt r2, #37490
	add r4, r4, r2
	eor r2, r10, lr
	and r2, r2, r9
	eor r2, r2, lr
	add r4, r4, r2
	eor r2, r9, r9, ror #5
	eor r2, r2, r9, ror #19
	add r4, r4, r2, ror #6
	add r8, r8, r4
	eor r2, r5, r5, ror #11
	eor r2, r2, r5, ror #20
	add r4, r4, r2, ror #2
	eor r2, r5, r6
	and r12, r12, r2
	eor r12, r12, r6
	add r4, r4, r12
	ldr r1, [r3, #36]
	ldr r2, [r3, #24]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #4]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #32]
	add r12, r12, r2
	str r12, [r3, #32]
	eor r2, r5, r6
	add lr, lr, r12
	movw r12, #59553
	movt r12, #41663
	add lr, lr, r12
	eor r12, r9, r10
	and r12, r12, r8
	eor r12, r12, r10
	add lr, lr, r12
	eor r12, r8, r8, ror #5
	eor r12, r12, r8, ror #19
	add lr, lr, r12, ror #6
	add r7, r7, lr
	eor r12, r4, r4, ror #11
	eor r12, r12, r4, ror #20
	add lr, lr, r12, ror #2
	eor r12, r4, r5
	and r2, r2, r12
	eor r2, r2, r5
	add lr, lr, r2
	ldr r1, [r3, #40]
	ldr r12, [r3, #28]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #8]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #36]
	add r2, r2, r12
	str r2, [r3, #36]
	eor r12, r4, r5
	add r10, r10, r2
	movw r2, #26187
	movt r2, #43034
	add r10, r10, r2
	eor r2, r8, r9
	and r2, r2, r7
	eor r2, r2, r9
	add r10, r10, r2
	eor r2, r7, r7, ror #5
	eor r2, r2, r7, ror #19
	add r10, r10, r2, ror #6
	add r6, r6, r10
	eor r2, lr, lr, ror #11
	eor r2, r2, lr, ror #20
	add r10, r10, r2, ror #2
	eor r2, lr, r4
	and r12, r12, r2
	eor r12, r12, r4
	add r10, r10, r12
	ldr r1, [r3, #44]
	ldr r2, [r3, #32]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #12]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #40]
	add r12, r12, r2
	str r12, [r3, #40]
	eor r2, lr, r4
	add r9, r9, r12
	movw r12, #35696
	movt r12, #49739
	add r9, r9, r12
	eor r12, r7, r8
	and r12, r12, r6
	eor r12, r12, r8
	add r9, r9, r12
	eor r12, r6, r6, ror #5
	eor r12, r12, r6, ror #19
	add r9, r9, r12, ror #6
	add r5, r5, r9
	eor r12, r10, r10, ror #11
	eor r12, r12, r10, ror #20
	add r9, r9, r12, ror #2
	eor r12, r10, lr
	and r2, r2, r12
	eor r2, r2, lr
	add r9, r9, r2
	ldr r1, [r3, #48]
	ldr r12, [r3, #36]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #16]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #44]
	add r2, r2, r12
	str r2, [r3, #44]
	eor r12, r10, lr
	add r8, r8, r2
	movw r2, #20899
	movt r2, #51052
	add r8, r8, r2
	eor r2, r6, r7
	and r2, r2, r5
	eor r2, r2, r7
	add r8, r8, r2
	eor r2, r5, r5, ror #5
	eor r2, r2, r5, ror #19
	add r8, r8, r2, ror #6
	add r4, r4, r8
	eor r2, r9, r9, ror #11
	eor r2, r2, r9, ror #20
	add r8, r8, r2, ror #2
	eor r2, r9, r10
	and r12, r12, r2
	eor r12, r12, r10
	add r8, r8, r12
	ldr r1, [r3, #52]
	ldr r2, [r3, #40]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #20]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #48]
	add r12, r12, r2
	str r12, [r3, #48]
	eor r2, r9, r10
	add r7, r7, r12
	movw r12, #59417
	movt r12, #53650
	add r7, r7, r12
	eor r12, r5, r6
	and r12, r12, r4
	eor r12, r12, r6
	add r7, r7, r12
	eor r12, r4, r4, ror #5
	eor r12, r12, r4, ror #19
	add r7, r7, r12, ror #6
	add lr, lr, r7
	eor r12, r8, r8, ror #11
	eor r12, r12, r8, ror #20
	add r7, r7, r12, ror #2
	eor r12, r8, r9
	and r2, r2, r12
	eor r2, r2, r9
	add r7, r7, r2
	ldr r1, [r3, #56]
	ldr r12, [r3, #44]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #24]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #52]
	add r2, r2, r12
	str r2, [r3, #52]
	eor r12, r8, r9
	add r6, r6, r2
	movw r2, #1572
	movt r2, #54937
	add r6, r6, r2
	eor r2, r4, r5
	and r2, r2, lr
	eor r2, r2, r5
	add r6, r6, r2
	eor r2, lr, lr, ror #5
	eor r2, r2, lr, ror #19
	add r6, r6, r2, ror #6
	add r10, r10, r6
	eor r2, r7, r7, ror #11
	eor r2, r2, r7, ror #20
	add r6, r6, r2, ror #2
	eor r2, r7, r8
	and r12, r12, r2
	eor r12, r12, r8
	add r6, r6, r12
	ldr r1, [r3, #60]
	ldr r2, [r3, #48]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #28]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #56]
	add r12, r12, r2
	str r12, [r3, #56]
	eor r2, r7, r8
	add r5, r5, r12
	movw r12, #13701
	movt r12, #62478
	add r5, r5, r12
	eor r12, lr, r4
	and r12, r12, r10
	eor r12, r12, r4
	add r5, r5, r12
	eor r12, r10, r10, ror #5
	eor r12, r12, r10, ror #19
	add r5, r5, r12, ror #6
	add r9, r9, r5
	eor r12, r6, r6, ror #11
	eor r12, r12, r6, ror #20
	add r5, r5, r12, ror #2
	eor r12, r6, r7
	and r2, r2, r12
	eor r2, r2, r7
	add r5, r5, r2
	ldr r1, [r3, #0]
	ldr r12, [r3, #52]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #32]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #60]
	add r2, r2, r12
	str r2, [r3, #60]
	eor r12, r6, r7
	add r4, r4, r2
	movw r2, #41072
	movt r2, #4202
	add r4, r4, r2
	eor r2, r10, lr
	and r2, r2, r9
	eor r2, r2, lr
	add r4, r4, r2
	eor r2, r9, r9, ror #5
	eor r2, r2, r9, ror #19
	add r4, r4, r2, ror #6
	add r8, r8, r4
	eor r2, r5, r5, ror #11
	eor r2, r2, r5, ror #20
	add r4, r4, r2, ror #2
	eor r2, r5, r6
	and r12, r12, r2
	eor r12, r12, r6
	add r4, r4, r12
	ldr r1, [r3, #4]
	ldr r2, [r3, #56]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #36]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #0]
	add r12, r12, r2
	str r12, [r3, #0]
	eor r2, r5, r6
	add lr, lr, r12
	movw r12, #49430
	movt r12, #6564
	add lr, lr, r12
	eor r12, r9, r10
	and r12, r12, r8
	eor r12, r12, r10
	add lr, lr, r12
	eor r12, r8, r8, ror #5
	eor r12, r12, r8, ror #19
	add lr, lr, r12, ror #6
	add r7, r7, lr
	eor r12, r4, r4, ror #11
	eor r12, r12, r4, ror #20
	add lr, lr, r12, ror #2
	eor r12, r4, r5
	and r2, r2, r12
	eor r2, r2, r5
	add lr, lr, r2
	ldr r1, [r3, #8]
	ldr r12, [r3, #60]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #40]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #4]
	add r2, r2, r12
	str r2, [r3, #4]
	eor r12, r4, r5
	add r10, r10, r2
	movw r2, #27656
	movt r2, #7735
	add r10, r10, r2
	eor r2, r8, r9
	and r2, r2, r7
	eor r2, r2, r9
	add r10, r10, r2
	eor r2, r7, r7, ror #5
	eor r2, r2, r7, ror #19
	add r10, r10, r2, ror #6
	add r6, r6, r10
	eor r2, lr, lr, ror #11
	eor r2, r2, lr, ror #20
	add r10, r10, r2, ror #2
	eor r2, lr, r4
	and r12, r12, r2
	eor r12, r12, r4
	add r10, r10, r12
	ldr r1, [r3, #12]
	ldr r2, [r3, #0]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #44]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #8]
	add r12, r12, r2
	str r12, [r3, #8]
	eor r2, lr, r4
	add r9, r9, r12
	movw r12, #30540
	movt r12, #10056
	add r9, r9, r12
	eor r12, r7, r8
	and r12, r12, r6
	eor r12, r12, r8
	add r9, r9, r12
	eor r12, r6, r6, ror #5
	eor r12, r12, r6, ror #19
	add r9, r9, r12, ror #6
	add r5, r5, r9
	eor r12, r10, r10, ror #11
	eor r12, r12, r10, ror #20
	add r9, r9, r12, ror #2
	eor r12, r10, lr
	and r2, r2, r12
	eor r2, r2, lr
	add r9, r9, r2
	ldr r1, [r3, #16]
	ldr r12, [r3, #4]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #48]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #12]
	add r2, r2, r12
	str r2, [r3, #12]
	eor r12, r10, lr
	add r8, r8, r2
	movw r2, #48309
	movt r2, #13488
	add r8, r8, r2
	eor r2, r6, r7
	and r2, r2, r5
	eor r2, r2, r7
	add r8, r8, r2
	eor r2, r5, r5, ror #5
	eor r2, r2, r5, ror #19
	add r8, r8, r2, ror #6
	add r4, r4, r8
	eor r2, r9, r9, ror #11
	eor r2, r2, r9, ror #20
	add r8, r8, r2, ror #2
	eor r2, r9, r10
	and r12, r12, r2
	eor r12, r12, r10
	add r8, r8, r12
	ldr r1, [r3, #20]
	ldr r2, [r3, #8]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #52]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #16]
	add r12, r12, r2
	str r12, [r3, #16]
	eor r2, r9, r10
	add r7, r7, r12
	movw r12, #3251
	movt r12, #14620
	add r7, r7, r12
	eor r12, r5, r6
	and r12, r12, r4
	eor r12, r12, r6
	add r7, r7, r12
	eor r12, r4, r4, ror #5
	eor r12, r12, r4, ror #19
	add r7, r7, r12, ror #6
	add lr, lr, r7
	eor r12, r8, r8, ror #11
	eor r12, r12, r8, ror #20
	add r7, r7, r12, ror #2
	eor r12, r8, r9
	and r2, r2, r12
	eor r2, r2, r9
	add r7, r7, r2
	ldr r1, [r3, #24]
	ldr r12, [r3, #12]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #56]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #20]
	add r2, r2, r12
	str r2, [r3, #20]
	eor r12, r8, r9
	add r6, r6, r2
	movw r2, #43594
	movt r2, #20184
	add r6, r6, r2
	eor r2, r4, r5
	and r2, r2, lr
	eor r2, r2, r5
	add r6, r6, r2
	eor r2, lr, lr, ror #5
	eor r2, r2, lr, ror #19
	add r6, r6, r2, ror #6
	add r10, r10, r6
	eor r2, r7, r7, ror #11
	eor r2, r2, r7, ror #20
	add r6, r6, r2, ror #2
	eor r2, r7, r8
	and r12, r12, r2
	eor r12, r12, r8
	add r6, r6, r12
	ldr r1, [r3, #28]
	ldr r2, [r3, #16]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #60]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #24]
	add r12, r12, r2
	str r12, [r3, #24]
	eor r2, r7, r8
	add r5, r5, r12
	movw r12, #51791
	movt r12, #23452
	add r5, r5, r12
	eor r12, lr, r4
	and r12, r12, r10
	eor r12, r12, r4
	add r5, r5, r12
	eor r12, r10, r10, ror #5
	eor r12, r12, r10, ror #19
	add r5, r5, r12, ror #6
	add r9, r9, r5
	eor r12, r6, r6, ror #11
	eor r12, r12, r6, ror #20
	add r5, r5, r12, ror #2
	eor r12, r6, r7
	and r2, r2, r12
	eor r2, r2, r7
	add r5, r5, r2
	ldr r1, [r3, #32]
	ldr r12, [r3, #20]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #0]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #28]
	add r2, r2, r12
	str r2, [r3, #28]
	eor r12, r6, r7
	add r4, r4, r2
	movw r2, #28659
	movt r2, #26670
	add r4, r4, r2
	eor r2, r10, lr
	and r2, r2, r9
	eor r2, r2, lr
	add r4, r4, r2
	eor r2, r9, r9, ror #5
	eor r2, r2, r9, ror #19
	add r4, r4, r2, ror #6
	add r8, r8, r4
	eor r2, r5, r5, ror #11
	eor r2, r2, r5, ror #20
	add r4, r4, r2, ror #2
	eor r2, r5, r6
	and r12, r12, r2
	eor r12, r12, r6
	add r4, r4, r12
	ldr r1, [r3, #36]
	ldr r2, [r3, #24]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #4]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #32]
	add r12, r12, r2
	str r12, [r3, #32]
	eor r2, r5, r6
	add lr, lr, r12
	movw r12, #33518
	movt r12, #29839
	add lr, lr, r12
	eor r12, r9, r10
	and r12, r12, r8
	eor r12, r12, r10
	add lr, lr, r12
	eor r12, r8, r8, ror #5
	eor r12, r12, r8, ror #19
	add lr, lr, r12, ror #6
	add r7, r7, lr
	eor r12, r4, r4, ror #11
	eor r12, r12, r4, ror #20
	add lr, lr, r12, ror #2
	eor r12, r4, r5
	and r2, r2, r12
	eor r2, r2, r5
	add lr, lr, r2
	ldr r1, [r3, #40]
	ldr r12, [r3, #28]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #8]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #36]
	add r2, r2, r12
	str r2, [r3, #36]
	eor r12, r4, r5
	add r10, r10, r2
	movw r2, #25455
	movt r2, #30885
	add r10, r10, r2
	eor r2, r8, r9
	and r2, r2, r7
	eor r2, r2, r9
	add r10, r10, r2
	eor r2, r7, r7, ror #5
	eor r2, r2, r7, ror #19
	add r10, r10, r2, ror #6
	add r6, r6, r10
	eor r2, lr, lr, ror #11
	eor r2, r2, lr, ror #20
	add r10, r10, r2, ror #2
	eor r2, lr, r4
	and r12, r12, r2
	eor r12, r12, r4
	add r10, r10, r12
	ldr r1, [r3, #44]
	ldr r2, [r3, #32]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #12]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #40]
	add r12, r12, r2
	str r12, [r3, #40]
	eor r2, lr, r4
	add r9, r9, r12
	movw r12, #30740
	movt r12, #33992
	add r9, r9, r12
	eor r12, r7, r8
	and r12, r12, r6
	eor r12, r12, r8
	add r9, r9, r12
	eor r12, r6, r6, ror #5
	eor r12, r12, r6, ror #19
	add r9, r9, r12, ror #6
	add r5, r5, r9
	eor r12, r10, r10, ror #11
	eor r12, r12, r10, ror #20
	add r9, r9, r12, ror #2
	eor r12, r10, lr
	and r2, r2, r12
	eor r2, r2, lr
	add r9, r9, r2
	ldr r1, [r3, #48]
	ldr r12, [r3, #36]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #16]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #44]
	add r2, r2, r12
	str r2, [r3, #44]
	eor r12, r10, lr
	add r8, r8, r2
	movw r2, #520
	movt r2, #36039
	add r8, r8, r2
	eor r2, r6, r7
	and r2, r2, r5
	eor r2, r2, r7
	add r8, r8, r2
	eor r2, r5, r5, ror #5
	eor r2, r2, r5, ror #19
	add r8, r8, r2, ror #6
	add r4, r4, r8
	eor r2, r9, r9, ror #11
	eor r2, r2, r9, ror #20
	add r8, r8, r2, ror #2
	eor r2, r9, r10
	and r12, r12, r2
	eor r12, r12, r10
	add r8, r8, r12
	ldr r1, [r3, #52]
	ldr r2, [r3, #40]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #20]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #48]
	add r12, r12, r2
	str r12, [r3, #48]
	eor r2, r9, r10
	add r7, r7, r12
	movw r12, #65530
	movt r12, #37054
	add r7, r7, r12
	eor r12, r5, r6
	and r12, r12, r4
	eor r12, r12, r6
	add r7, r7, r12
	eor r12, r4, r4, ror #5
	eor r12, r12, r4, ror #19
	add r7, r7, r12, ror #6
	add lr, lr, r7
	eor r12, r8, r8, ror #11
	eor r12, r12, r8, ror #20
	add r7, r7, r12, ror #2
	eor r12, r8, r9
	and r2, r2, r12
	eor r2, r2, r9
	add r7, r7, r2
	ldr r1, [r3, #56]
	ldr r12, [r3, #44]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #24]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #52]
	add r2, r2, r12
	str r2, [r3, #52]
	eor r12, r8, r9
	add r6, r6, r2
	movw r2, #27883
	movt r2, #42064
	add r6, r6, r2
	eor r2, r4, r5
	and r2, r2, lr
	eor r2, r2, r5
	add r6, r6, r2
	eor r2, lr, lr, ror #5
	eor r2, r2, lr, ror #19
	add r6, r6, r2, ror #6
	add r10, r10, r6
	eor r2, r7, r7, ror #11
	eor r2, r2, r7, ror #20
	add r6, r6, r2, ror #2
	eor r2, r7, r8
	and r12, r12, r2
	eor r12, r12, r8
	add r6, r6, r12
	ldr r1, [r3, #60]
	ldr r2, [r3, #48]
	ror r12, r1, #7
	eor r12, r12, r1, ror #18
	eor r12, r12, r1, lsr #3
	ror r1, r2, #17
	eor r1, r1, r2, ror #19
	eor r1, r1, r2, lsr #10
	ldr r2, [r3, #28]
	add r1, r1, r2
	add r12, r1, r12
	ldr r2, [r3, #56]
	add r12, r12, r2
	str r12, [r3, #56]
	eor r2, r7, r8
	add r5, r5, r12
	movw r12, #41975
	movt r12, #48889
	add r5, r5, r12
	eor r12, lr, r4
	and r12, r12, r10
	eor r12, r12, r4
	add r5, r5, r12
	eor r12, r10, r10, ror #5
	eor r12, r12, r10, ror #19
	add r5, r5, r12, ror #6
	add r9, r9, r5
	eor r12, r6, r6, ror #11
	eor r12, r12, r6, ror #20
	add r5, r5, r12, ror #2
	eor r12, r6, r7
	and r2, r2, r12
	eor r2, r2, r7
	add r5, r5, r2
	ldr r1, [r3, #0]
	ldr r12, [r3, #52]
	ror r2, r1, #7
	eor r2, r2, r1, ror #18
	eor r2, r2, r1, lsr #3
	ror r1, r12, #17
	eor r1, r1, r12, ror #19
	eor r1, r1, r12, lsr #10
	ldr r12, [r3, #32]
	add r1, r1, r12
	add r2, r1, r2
	ldr r12, [r3, #60]
	add r2, r2, r12
	str r2, [r3, #60]
	eor r12, r6, r7
	add r4, r4, r2
	movw r2, #30962
	movt r2, #50801
	add r4, r4, r2
	eor r2, r10, lr
	and r2, r2, r9
	eor r2, r2, lr
	add r4, r4, r2
	eor r2, r9, r9, ror #5
	eor r2, r2, r9, ror #19
	add r4, r4, r2, ror #6
	add r8, r8, r4
	eor r2, r5, r5, ror #11
	eor r2, r2, r5, ror #20
	add r4, r4, r2, ror #2
	eor r2, r5, r6
	and r12, r12, r2
	eor r12, r12, r6
	add r4, r4, r12
	ldr r12, [r0, #0]
	add r4, r4, r12
	str r4, [r0, #0]
	ldr r12, [r0, #4]
	add r5, r5, r12
	str r5, [r0, #4]
	ldr r12, [r0, #8]
	add r6, r6, r12
	str r6, [r0, #8]
	ldr r12, [r0, #12]
	add r7, r7, r12
	str r7, [r0, #12]
	ldr r12, [r0, #16]
	add r8, r8, r12
	str r8, [r0, #16]
	ldr r12, [r0, #20]
	add r9, r9, r12
	str r9, [r0, #20]
	ldr r12, [r0, #24]
	add r10, r10, r12
	str r10, [r0, #24]
	ldr r12, [r0, #28]
	add lr, lr, r12
	str lr, [r0, #28]
	ldr r1, [r3, #104]
	add r1, r1, #64
	ldr r2, [r3, #108]
	subs r2, r2, #1
	str r2, [r3, #108]
	bne 21b
20:
	ldr r4, [r3, #68]
	ldr r5, [r3, #72]
	ldr r6, [r3, #76]
	ldr r7, [r3, #80]
	ldr r8, [r3, #84]
	ldr r9, [r3, #88]
	ldr r10, [r3, #92]
	ldr lr, [r3, #96]
	bx lr
	.p2align 6
