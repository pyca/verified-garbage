// The functions of `src/internal/vg_brainpoolp512r1_bit_tables.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_bit_tables:
	mov r12, r8
	mov r11, #64
20:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #2048]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #0]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #2]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #3]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #4]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #5]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #6]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #7]
	cmp r11, #0
	bne 20b
	mov r11, #64
21:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #832]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #512]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #513]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #514]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #515]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #516]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #517]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #518]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #519]
	cmp r11, #0
	bne 21b
	mov r11, #64
22:
	sub r11, r11, #1
	add r4, r12, r11
	ldrb r4, [r4, #896]
	add r5, r12, r11, lsl #3
	add r5, r5, #4096
	and r7, r4, #1
	strb r7, [r5, #1024]
	lsr r7, r4, #1
	and r7, r7, #1
	strb r7, [r5, #1025]
	lsr r7, r4, #2
	and r7, r7, #1
	strb r7, [r5, #1026]
	lsr r7, r4, #3
	and r7, r7, #1
	strb r7, [r5, #1027]
	lsr r7, r4, #4
	and r7, r7, #1
	strb r7, [r5, #1028]
	lsr r7, r4, #5
	and r7, r7, #1
	strb r7, [r5, #1029]
	lsr r7, r4, #6
	and r7, r7, #1
	strb r7, [r5, #1030]
	lsr r7, r4, #7
	and r7, r7, #1
	strb r7, [r5, #1031]
	cmp r11, #0
	bne 22b
	bx lr
	.p2align 6
