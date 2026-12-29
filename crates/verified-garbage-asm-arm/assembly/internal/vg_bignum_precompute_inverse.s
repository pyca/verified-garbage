// The functions of `src/internal/vg_bignum_precompute_inverse.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_bignum_precompute_inverse:
	mov r12, r0
	ldr r0, [r0, #64]
	ldr r2, [r0, #0]
	ldr r5, [r0, #4]
	mov r1, r2
	mov r10, r5
	ldr r2, [r0, #0]
	ldr r5, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r8, #0
	adc r8, r8, #0
	eor r8, r8, #1
	mov r5, #0
	sub r5, r5, r4
	sub r5, r5, r8
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	ldr r2, [r0, #0]
	ldr r5, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r8, #0
	adc r8, r8, #0
	eor r8, r8, #1
	mov r5, #0
	sub r5, r5, r4
	sub r5, r5, r8
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	ldr r2, [r0, #0]
	ldr r5, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r8, #0
	adc r8, r8, #0
	eor r8, r8, #1
	mov r5, #0
	sub r5, r5, r4
	sub r5, r5, r8
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	ldr r2, [r0, #0]
	ldr r5, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r8, #0
	adc r8, r8, #0
	eor r8, r8, #1
	mov r5, #0
	sub r5, r5, r4
	sub r5, r5, r8
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	ldr r2, [r0, #0]
	ldr r5, [r0, #4]
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r6, #2
	subs r2, r6, r3
	mov r8, #0
	adc r8, r8, #0
	eor r8, r8, #1
	mov r5, #0
	sub r5, r5, r4
	sub r5, r5, r8
	movw r9, #65535
	and r3, r1, r9
	lsr r4, r1, #16
	and r8, r2, r9
	lsr r6, r2, #16
	mul r7, r3, r8
	mul r8, r4, r8
	add r8, r8, r7, lsr #16
	mul r4, r4, r6
	add r4, r4, r8, lsr #16
	and r8, r8, r9
	mul r3, r3, r6
	add r3, r3, r8
	add r4, r4, r3, lsr #16
	and r7, r7, r9
	add r3, r7, r3, lsl #16
	mul r8, r1, r5
	mul r6, r2, r10
	add r4, r4, r8
	add r4, r4, r6
	mov r1, r3
	mov r10, r4
	mov r3, r1
	mov r4, r10
	mov r6, #0
	subs r2, r6, r3
	mov r8, #0
	adc r8, r8, #0
	eor r8, r8, #1
	mov r5, #0
	sub r5, r5, r4
	sub r5, r5, r8
	str r2, [r12, #56]
	str r5, [r12, #60]
	mov r0, r12
	bx lr
	.p2align 6
