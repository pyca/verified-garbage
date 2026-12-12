// The functions of `src/internal/vg_mlkem_compress_encode.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_compress_encode:
	cmp r1, #1
	beq 20f
	cmp r1, #4
	beq 22f
	mov r3, #64
24:
	ldr r1, [r0, #0]
	movw r12, #30199
	movt r12, #2
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #22
	lsr r1, r1, #22
	strb r1, [r2, #0]
	lsr r1, r1, #8
	strb r1, [r2, #1]
	ldr r1, [r0, #4]
	movw r12, #30199
	movt r12, #2
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #22
	lsr r1, r1, #22
	ldrb r12, [r2, #1]
	add r12, r12, r1, lsl #2
	strb r12, [r2, #1]
	lsr r1, r1, #6
	strb r1, [r2, #2]
	ldr r1, [r0, #8]
	movw r12, #30199
	movt r12, #2
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #22
	lsr r1, r1, #22
	ldrb r12, [r2, #2]
	add r12, r12, r1, lsl #4
	strb r12, [r2, #2]
	lsr r1, r1, #4
	strb r1, [r2, #3]
	ldr r1, [r0, #12]
	movw r12, #30199
	movt r12, #2
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #22
	lsr r1, r1, #22
	ldrb r12, [r2, #3]
	add r12, r12, r1, lsl #6
	strb r12, [r2, #3]
	lsr r1, r1, #2
	strb r1, [r2, #4]
	add r0, r0, #16
	add r2, r2, #5
	subs r3, r3, #1
	bne 24b
	b 23f
22:
	mov r3, #128
25:
	ldr r1, [r0, #0]
	movw r12, #2520
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #28
	lsr r1, r1, #28
	strb r1, [r2, #0]
	ldr r1, [r0, #4]
	movw r12, #2520
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #28
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #24
	strb r12, [r2, #0]
	add r0, r0, #8
	add r2, r2, #1
	subs r3, r3, #1
	bne 25b
23:
	b 21f
20:
	mov r3, #32
26:
	mov r12, #0
	strb r12, [r2, #0]
	ldr r1, [r0, #0]
	movw r12, #315
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #31
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #31
	strb r12, [r2, #0]
	ldr r1, [r0, #4]
	movw r12, #315
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #31
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #30
	strb r12, [r2, #0]
	ldr r1, [r0, #8]
	movw r12, #315
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #31
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #29
	strb r12, [r2, #0]
	ldr r1, [r0, #12]
	movw r12, #315
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #31
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #28
	strb r12, [r2, #0]
	ldr r1, [r0, #16]
	movw r12, #315
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #31
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #27
	strb r12, [r2, #0]
	ldr r1, [r0, #20]
	movw r12, #315
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #31
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #26
	strb r12, [r2, #0]
	ldr r1, [r0, #24]
	movw r12, #315
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #31
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #25
	strb r12, [r2, #0]
	ldr r1, [r0, #28]
	movw r12, #315
	mul r1, r1, r12
	add r1, r1, #262144
	sub r1, r1, #64
	lsr r1, r1, #19
	lsl r1, r1, #31
	ldrb r12, [r2, #0]
	add r12, r12, r1, lsr #24
	strb r12, [r2, #0]
	add r0, r0, #32
	add r2, r2, #1
	subs r3, r3, #1
	bne 26b
21:
	bx lr
	.p2align 5
