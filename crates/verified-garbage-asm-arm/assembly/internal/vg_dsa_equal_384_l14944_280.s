// The functions of `src/internal/vg_dsa_equal_384_l14944_280.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_equal_384_l14944_280:
	mov r12, r0
	movw r11, #14944
	add r11, r12, r11
	movw r8, #380
	add r8, r11, r8
	movw r10, #3392
	add r10, r12, r10
	movw r9, #3776
	add r9, r12, r9
20:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 20b
	ldr r11, [r12, #76]
	movw r8, #380
	add r8, r11, r8
	movw r10, #4568
	add r10, r12, r10
	movw r9, #4952
	add r9, r12, r9
21:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 21b
	movw r6, #65535
	mov r3, #1
	movw r10, #3392
	add r10, r12, r10
	movw r1, #4568
	add r1, r12, r1
	movw r9, #3776
	add r9, r12, r9
22:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 22b
	sub r2, r3, #1
	mov r8, r2
	movw r6, #65535
	mov r3, #1
	movw r10, #4568
	add r10, r12, r10
	movw r1, #3392
	add r1, r12, r1
	movw r9, #4952
	add r9, r12, r9
23:
	ldr r7, [r10, #0]
	ldr r5, [r1, #0]
	and r4, r7, r6
	add r4, r4, r6
	and r0, r5, r6
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	lsr r4, r7, #16
	add r4, r4, r6
	lsr r0, r5, #16
	sub r4, r4, r0
	add r4, r4, r3
	lsr r3, r4, #16
	add r10, r10, #4
	add r1, r1, #4
	cmp r10, r9
	bne 23b
	sub r2, r3, #1
	orr r2, r2, r8
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	bx lr
	.p2align 6
