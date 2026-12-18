// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16:
	str r5, [r4, #880]
	str r6, [r4, #884]
	str r7, [r4, #888]
	str r8, [r4, #892]
	str r9, [r4, #896]
	str lr, [r4, #900]
	mov r5, r0
	mov r6, r1
	mov r7, r2
	add r8, r2, #46
	lsr r8, r8, #6
	mov r9, r3
	ldr r12, [r5, #0]
	str r12, [r4, #640]
	ldr r12, [r5, #4]
	str r12, [r4, #644]
	ldr r12, [r5, #8]
	str r12, [r4, #648]
	ldr r12, [r5, #12]
	str r12, [r4, #652]
	mov r12, #0
	str r12, [r4, #656]
	str r12, [r4, #660]
	str r12, [r4, #664]
	str r12, [r4, #668]
	str r12, [r4, #672]
	str r12, [r4, #676]
	str r12, [r4, #680]
	str r12, [r4, #684]
	str r12, [r4, #688]
	str r12, [r4, #692]
	str r12, [r4, #696]
	str r12, [r4, #700]
	movw r12, #58983
	movt r12, #27145
	str r12, [r4, #736]
	movw r12, #44677
	movt r12, #47975
	str r12, [r4, #740]
	movw r12, #62322
	movt r12, #15470
	str r12, [r4, #744]
	movw r12, #62778
	movt r12, #42319
	str r12, [r4, #748]
	movw r12, #21119
	movt r12, #20750
	str r12, [r4, #752]
	movw r12, #26764
	movt r12, #39685
	str r12, [r4, #756]
	movw r12, #55723
	movt r12, #8067
	str r12, [r4, #760]
	movw r12, #52505
	movt r12, #23520
	str r12, [r4, #764]
	add r0, r4, #736
	add r1, r4, #640
	mov r2, #1
	add r3, r4, #768
	bl {vg_sha256_compress}
	mov r12, #0
	mov r0, r4
	lsl r1, r8, #4
20:
	str r12, [r0, #0]
	add r0, r0, #4
	subs r1, r1, #1
	bne 20b
	add r0, r4, r7
	sub r0, r0, #26
	mov r12, #128
	strb r12, [r0, #0]
	add r0, r4, r8, lsl #6
	sub r0, r0, #4
	add r12, r7, #38
	lsl r12, r12, #3
	rev r12, r12
	str r12, [r0, #0]
21:
	ldr r12, [r4, #736]
	str r12, [r4, #704]
	ldr r12, [r4, #740]
	str r12, [r4, #708]
	ldr r12, [r4, #744]
	str r12, [r4, #712]
	ldr r12, [r4, #748]
	str r12, [r4, #716]
	ldr r12, [r4, #752]
	str r12, [r4, #720]
	ldr r12, [r4, #756]
	str r12, [r4, #724]
	ldr r12, [r4, #760]
	str r12, [r4, #728]
	ldr r12, [r4, #764]
	str r12, [r4, #732]
	ldrb r12, [r5, #19]
	strb r12, [r4, #0]
	ldrb r12, [r5, #24]
	strb r12, [r4, #1]
	ldrb r12, [r5, #25]
	strb r12, [r4, #2]
	ldrb r12, [r5, #26]
	strb r12, [r4, #3]
	ldrb r12, [r5, #27]
	strb r12, [r4, #4]
	ldrb r12, [r5, #28]
	strb r12, [r4, #5]
	ldrb r12, [r5, #29]
	strb r12, [r4, #6]
	ldrb r12, [r5, #30]
	strb r12, [r4, #7]
	ldrb r12, [r5, #31]
	strb r12, [r4, #8]
	ldrb r12, [r5, #35]
	strb r12, [r4, #9]
	ldrb r12, [r5, #36]
	strb r12, [r4, #10]
	ldrb r12, [r5, #37]
	strb r12, [r4, #11]
	ldrb r12, [r5, #38]
	strb r12, [r4, #12]
	ldrb r12, [r5, #39]
	strb r12, [r4, #13]
	ldrb r12, [r5, #40]
	strb r12, [r4, #14]
	ldrb r12, [r5, #41]
	strb r12, [r4, #15]
	ldrb r12, [r5, #42]
	strb r12, [r4, #16]
	ldrb r12, [r5, #43]
	strb r12, [r4, #17]
	ldrb r12, [r5, #44]
	strb r12, [r4, #18]
	ldrb r12, [r5, #45]
	strb r12, [r4, #19]
	ldrb r12, [r5, #46]
	strb r12, [r4, #20]
	ldrb r12, [r5, #47]
	strb r12, [r4, #21]
	sub r0, r7, #48
	lsr r0, r0, #2
	add r1, r5, #48
	add r2, r4, #22
22:
	ldr r12, [r1, #0]
	str r12, [r2, #0]
	add r1, r1, #4
	add r2, r2, #4
	subs r0, r0, #1
	bne 22b
	add r0, r4, #704
	mov r1, r4
	mov r2, r8
	add r3, r4, #768
	bl {vg_sha256_compress}
	ldr r12, [r4, #704]
	rev r12, r12
	str r12, [r5, #48]
	ldr r12, [r4, #708]
	rev r12, r12
	str r12, [r5, #52]
	ldr r12, [r4, #712]
	rev r12, r12
	str r12, [r5, #56]
	ldr r12, [r4, #716]
	rev r12, r12
	str r12, [r5, #60]
	add r5, r5, r6
	subs r9, r9, #1
	bne 21b
	ldr r5, [r4, #880]
	ldr r6, [r4, #884]
	ldr r7, [r4, #888]
	ldr r8, [r4, #892]
	ldr r9, [r4, #896]
	ldr lr, [r4, #900]
	bx lr
	.p2align 6
