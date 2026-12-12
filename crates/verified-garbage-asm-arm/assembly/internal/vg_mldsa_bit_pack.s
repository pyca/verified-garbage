// The functions of `src/internal/vg_mldsa_bit_pack.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bit_pack:
	push {r4}
	mov r12, r2
	mov r2, r3
	cmp r12, #2
	beq 20f
	cmp r12, #4
	beq 22f
	cmp r12, #4096
	beq 24f
	cmp r12, #131072
	beq 26f
	mov r1, #128
28:
	mov r3, #0
	ldr r4, [r0, #0]
	mov r12, #524288
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12
	strb r3, [r2, #0]
	lsr r3, r3, #8
	strb r3, [r2, #1]
	lsr r3, r3, #8
	ldr r4, [r0, #4]
	mov r12, #524288
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #4
	strb r3, [r2, #2]
	lsr r3, r3, #8
	strb r3, [r2, #3]
	lsr r3, r3, #8
	strb r3, [r2, #4]
	lsr r3, r3, #8
	add r0, r0, #8
	add r2, r2, #5
	subs r1, r1, #1
	bne 28b
	b 27f
26:
	mov r1, #64
29:
	mov r3, #0
	ldr r4, [r0, #0]
	mov r12, #131072
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12
	strb r3, [r2, #0]
	lsr r3, r3, #8
	strb r3, [r2, #1]
	lsr r3, r3, #8
	ldr r4, [r0, #4]
	mov r12, #131072
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #2
	strb r3, [r2, #2]
	lsr r3, r3, #8
	strb r3, [r2, #3]
	lsr r3, r3, #8
	ldr r4, [r0, #8]
	mov r12, #131072
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #4
	strb r3, [r2, #4]
	lsr r3, r3, #8
	strb r3, [r2, #5]
	lsr r3, r3, #8
	ldr r4, [r0, #12]
	mov r12, #131072
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #6
	strb r3, [r2, #6]
	lsr r3, r3, #8
	strb r3, [r2, #7]
	lsr r3, r3, #8
	strb r3, [r2, #8]
	lsr r3, r3, #8
	add r0, r0, #16
	add r2, r2, #9
	subs r1, r1, #1
	bne 29b
27:
	b 25f
24:
	mov r1, #32
210:
	mov r3, #0
	ldr r4, [r0, #0]
	mov r12, #4096
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12
	strb r3, [r2, #0]
	lsr r3, r3, #8
	ldr r4, [r0, #4]
	mov r12, #4096
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #5
	strb r3, [r2, #1]
	lsr r3, r3, #8
	strb r3, [r2, #2]
	lsr r3, r3, #8
	ldr r4, [r0, #8]
	mov r12, #4096
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #2
	strb r3, [r2, #3]
	lsr r3, r3, #8
	ldr r4, [r0, #12]
	mov r12, #4096
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #7
	strb r3, [r2, #4]
	lsr r3, r3, #8
	strb r3, [r2, #5]
	lsr r3, r3, #8
	ldr r4, [r0, #16]
	mov r12, #4096
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #4
	strb r3, [r2, #6]
	lsr r3, r3, #8
	strb r3, [r2, #7]
	lsr r3, r3, #8
	ldr r4, [r0, #20]
	mov r12, #4096
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #1
	strb r3, [r2, #8]
	lsr r3, r3, #8
	ldr r4, [r0, #24]
	mov r12, #4096
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #6
	strb r3, [r2, #9]
	lsr r3, r3, #8
	strb r3, [r2, #10]
	lsr r3, r3, #8
	ldr r4, [r0, #28]
	mov r12, #4096
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #3
	strb r3, [r2, #11]
	lsr r3, r3, #8
	strb r3, [r2, #12]
	lsr r3, r3, #8
	add r0, r0, #32
	add r2, r2, #13
	subs r1, r1, #1
	bne 210b
25:
	b 23f
22:
	mov r1, #128
211:
	mov r3, #0
	ldr r4, [r0, #0]
	mov r12, #4
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12
	ldr r4, [r0, #4]
	mov r12, #4
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #4
	strb r3, [r2, #0]
	lsr r3, r3, #8
	add r0, r0, #8
	add r2, r2, #1
	subs r1, r1, #1
	bne 211b
23:
	b 21f
20:
	mov r1, #32
212:
	mov r3, #0
	ldr r4, [r0, #0]
	mov r12, #2
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12
	ldr r4, [r0, #4]
	mov r12, #2
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #3
	ldr r4, [r0, #8]
	mov r12, #2
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #6
	strb r3, [r2, #0]
	lsr r3, r3, #8
	ldr r4, [r0, #12]
	mov r12, #2
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #1
	ldr r4, [r0, #16]
	mov r12, #2
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #4
	ldr r4, [r0, #20]
	mov r12, #2
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #7
	strb r3, [r2, #1]
	lsr r3, r3, #8
	ldr r4, [r0, #24]
	mov r12, #2
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #2
	ldr r4, [r0, #28]
	mov r12, #2
	sub r12, r12, r4
	lsr r4, r12, #31
	add r12, r12, r4
	add r12, r12, r4, lsl #23
	sub r12, r12, r4, lsl #13
	add r3, r3, r12, lsl #5
	strb r3, [r2, #2]
	lsr r3, r3, #8
	add r0, r0, #32
	add r2, r2, #3
	subs r1, r1, #1
	bne 212b
21:
	ldr r4, [sp], #4
	bx lr
	.p2align 5
