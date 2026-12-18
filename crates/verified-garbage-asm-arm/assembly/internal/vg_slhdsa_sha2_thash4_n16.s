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
	ldr r12, [r4, #928]
	str r12, [r4, #704]
	ldr r12, [r4, #932]
	str r12, [r4, #708]
	ldr r12, [r4, #936]
	str r12, [r4, #712]
	ldr r12, [r4, #940]
	str r12, [r4, #716]
	ldr r12, [r4, #944]
	str r12, [r4, #720]
	ldr r12, [r4, #948]
	str r12, [r4, #724]
	ldr r12, [r4, #952]
	str r12, [r4, #728]
	ldr r12, [r4, #956]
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
