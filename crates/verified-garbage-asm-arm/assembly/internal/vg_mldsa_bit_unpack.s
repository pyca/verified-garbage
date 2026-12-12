// The functions of `src/internal/vg_mldsa_bit_unpack.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bit_unpack:
	ldr r12, [sp, #0]
	push {r4}
	mov r1, r12
	cmp r3, #2
	beq 20f
	cmp r3, #4
	beq 22f
	cmp r3, #4096
	beq 24f
	cmp r3, #131072
	beq 26f
	mov r2, #128
28:
	mov r3, #0
	ldrb r12, [r0, #0]
	add r3, r3, r12
	ldrb r12, [r0, #1]
	add r3, r3, r12, lsl #8
	ldrb r12, [r0, #2]
	add r3, r3, r12, lsl #16
	lsl r12, r3, #12
	lsr r12, r12, #12
	lsr r3, r3, #20
	mov r4, #524288
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #0]
	ldrb r12, [r0, #3]
	add r3, r3, r12, lsl #4
	ldrb r12, [r0, #4]
	add r3, r3, r12, lsl #12
	lsl r12, r3, #12
	lsr r12, r12, #12
	lsr r3, r3, #20
	mov r4, #524288
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #4]
	add r0, r0, #5
	add r1, r1, #8
	subs r2, r2, #1
	bne 28b
	b 27f
26:
	mov r2, #64
29:
	mov r3, #0
	ldrb r12, [r0, #0]
	add r3, r3, r12
	ldrb r12, [r0, #1]
	add r3, r3, r12, lsl #8
	ldrb r12, [r0, #2]
	add r3, r3, r12, lsl #16
	lsl r12, r3, #14
	lsr r12, r12, #14
	lsr r3, r3, #18
	mov r4, #131072
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #0]
	ldrb r12, [r0, #3]
	add r3, r3, r12, lsl #6
	ldrb r12, [r0, #4]
	add r3, r3, r12, lsl #14
	lsl r12, r3, #14
	lsr r12, r12, #14
	lsr r3, r3, #18
	mov r4, #131072
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #4]
	ldrb r12, [r0, #5]
	add r3, r3, r12, lsl #4
	ldrb r12, [r0, #6]
	add r3, r3, r12, lsl #12
	lsl r12, r3, #14
	lsr r12, r12, #14
	lsr r3, r3, #18
	mov r4, #131072
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #8]
	ldrb r12, [r0, #7]
	add r3, r3, r12, lsl #2
	ldrb r12, [r0, #8]
	add r3, r3, r12, lsl #10
	lsl r12, r3, #14
	lsr r12, r12, #14
	lsr r3, r3, #18
	mov r4, #131072
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #12]
	add r0, r0, #9
	add r1, r1, #16
	subs r2, r2, #1
	bne 29b
27:
	b 25f
24:
	mov r2, #32
210:
	mov r3, #0
	ldrb r12, [r0, #0]
	add r3, r3, r12
	ldrb r12, [r0, #1]
	add r3, r3, r12, lsl #8
	lsl r12, r3, #19
	lsr r12, r12, #19
	lsr r3, r3, #13
	mov r4, #4096
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #0]
	ldrb r12, [r0, #2]
	add r3, r3, r12, lsl #3
	ldrb r12, [r0, #3]
	add r3, r3, r12, lsl #11
	lsl r12, r3, #19
	lsr r12, r12, #19
	lsr r3, r3, #13
	mov r4, #4096
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #4]
	ldrb r12, [r0, #4]
	add r3, r3, r12, lsl #6
	lsl r12, r3, #19
	lsr r12, r12, #19
	lsr r3, r3, #13
	mov r4, #4096
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #8]
	ldrb r12, [r0, #5]
	add r3, r3, r12, lsl #1
	ldrb r12, [r0, #6]
	add r3, r3, r12, lsl #9
	lsl r12, r3, #19
	lsr r12, r12, #19
	lsr r3, r3, #13
	mov r4, #4096
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #12]
	ldrb r12, [r0, #7]
	add r3, r3, r12, lsl #4
	ldrb r12, [r0, #8]
	add r3, r3, r12, lsl #12
	lsl r12, r3, #19
	lsr r12, r12, #19
	lsr r3, r3, #13
	mov r4, #4096
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #16]
	ldrb r12, [r0, #9]
	add r3, r3, r12, lsl #7
	lsl r12, r3, #19
	lsr r12, r12, #19
	lsr r3, r3, #13
	mov r4, #4096
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #20]
	ldrb r12, [r0, #10]
	add r3, r3, r12, lsl #2
	ldrb r12, [r0, #11]
	add r3, r3, r12, lsl #10
	lsl r12, r3, #19
	lsr r12, r12, #19
	lsr r3, r3, #13
	mov r4, #4096
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #24]
	ldrb r12, [r0, #12]
	add r3, r3, r12, lsl #5
	lsl r12, r3, #19
	lsr r12, r12, #19
	lsr r3, r3, #13
	mov r4, #4096
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #28]
	add r0, r0, #13
	add r1, r1, #32
	subs r2, r2, #1
	bne 210b
25:
	b 23f
22:
	mov r2, #128
211:
	mov r3, #0
	ldrb r12, [r0, #0]
	add r3, r3, r12
	lsl r12, r3, #28
	lsr r12, r12, #28
	lsr r3, r3, #4
	mov r4, #4
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #0]
	lsl r12, r3, #28
	lsr r12, r12, #28
	lsr r3, r3, #4
	mov r4, #4
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #4]
	add r0, r0, #1
	add r1, r1, #8
	subs r2, r2, #1
	bne 211b
23:
	b 21f
20:
	mov r2, #32
212:
	mov r3, #0
	ldrb r12, [r0, #0]
	add r3, r3, r12
	lsl r12, r3, #29
	lsr r12, r12, #29
	lsr r3, r3, #3
	mov r4, #2
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #0]
	lsl r12, r3, #29
	lsr r12, r12, #29
	lsr r3, r3, #3
	mov r4, #2
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #4]
	ldrb r12, [r0, #1]
	add r3, r3, r12, lsl #2
	lsl r12, r3, #29
	lsr r12, r12, #29
	lsr r3, r3, #3
	mov r4, #2
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #8]
	lsl r12, r3, #29
	lsr r12, r12, #29
	lsr r3, r3, #3
	mov r4, #2
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #12]
	lsl r12, r3, #29
	lsr r12, r12, #29
	lsr r3, r3, #3
	mov r4, #2
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #16]
	ldrb r12, [r0, #2]
	add r3, r3, r12, lsl #1
	lsl r12, r3, #29
	lsr r12, r12, #29
	lsr r3, r3, #3
	mov r4, #2
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #20]
	lsl r12, r3, #29
	lsr r12, r12, #29
	lsr r3, r3, #3
	mov r4, #2
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #24]
	lsl r12, r3, #29
	lsr r12, r12, #29
	lsr r3, r3, #3
	mov r4, #2
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #28]
	add r0, r0, #3
	add r1, r1, #32
	subs r2, r2, #1
	bne 212b
21:
	ldr r4, [sp], #4
	bx lr
	.p2align 5
