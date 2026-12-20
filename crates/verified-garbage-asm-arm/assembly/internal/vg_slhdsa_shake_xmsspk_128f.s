// The functions of `src/internal/vg_slhdsa_shake_xmsspk_128f.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmsspk_128f:
	str r4, [r0, #1088]
	str r5, [r0, #1092]
	str r6, [r0, #1096]
	str r7, [r0, #1100]
	str r8, [r0, #1104]
	str r9, [r0, #1108]
	str r10, [r0, #1112]
	str r11, [r0, #1116]
	str lr, [r0, #1120]
	mov r4, r0
	mov r5, r1
	mov r6, r2
	mov r2, #0
	add r3, r4, #1664
	add r12, r4, #1536
20:
	ldrb r0, [r3, #0]
	lsr r1, r0, #4
	and r0, r0, #15
	strb r1, [r12, #0]
	strb r0, [r12, #1]
	add r2, r2, r1
	add r2, r2, r0
	add r3, r3, #1
	add r12, r12, #2
	sub r1, r3, r12
	cmp r1, #112
	bne 20b
	mov r3, #480
	sub r3, r3, r2
	lsr r1, r3, #8
	and r1, r1, #15
	strb r1, [r4, #1568]
	lsr r1, r3, #4
	and r1, r1, #15
	strb r1, [r4, #1569]
	and r1, r3, #15
	strb r1, [r4, #1570]
	mov r7, #0
	mov r9, r6
21:
	mov r12, #0
	str r12, [r4, #2784]
	rev r12, r5
	str r12, [r4, #2788]
	rev r12, r7
	str r12, [r4, #2792]
	ldr r12, [r9, #0]
	str r12, [r4, #2800]
	ldr r12, [r9, #4]
	str r12, [r4, #2804]
	ldr r12, [r9, #8]
	str r12, [r4, #2808]
	ldr r12, [r9, #12]
	str r12, [r4, #2812]
	add r0, r4, r7
	ldrb r8, [r0, #1536]
	cmp r8, #15
	beq 22f
23:
	rev r12, r8
	str r12, [r4, #2796]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #64
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n16}
	add r8, r8, #1
	cmp r8, #15
	bne 23b
22:
	mov r0, r7
	lsl r0, r0, #4
	add r0, r0, r4
	add r0, r0, #3312
	ldr r12, [r4, #2800]
	str r12, [r0, #0]
	ldr r12, [r4, #2804]
	str r12, [r0, #4]
	ldr r12, [r4, #2808]
	str r12, [r0, #8]
	ldr r12, [r4, #2812]
	str r12, [r0, #12]
	add r9, r9, #16
	add r7, r7, #1
	cmp r7, #35
	bne 21b
	add r1, r4, #3264
	mov r12, #16777216
	str r12, [r1, #32]
	rev r12, r5
	str r12, [r1, #36]
	mov r12, #0
	str r12, [r1, #40]
	mov r12, #0
	str r12, [r1, #44]
	add r0, r4, #3264
	mov r1, #2208
	mov r2, #608
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n16}
	add r0, r4, #3312
	ldr r12, [r0, #0]
	str r12, [r4, #2800]
	ldr r12, [r0, #4]
	str r12, [r4, #2804]
	ldr r12, [r0, #8]
	str r12, [r4, #2808]
	ldr r12, [r0, #12]
	str r12, [r4, #2812]
	mov r10, #0
	mov r11, r5
24:
	mov r2, r10
	lsl r2, r2, #4
	add r2, r2, r6
	add r2, r2, #560
	and r0, r11, #1
	cmp r0, #0
	beq 25f
	ldr r12, [r4, #2800]
	str r12, [r4, #2816]
	ldr r12, [r4, #2804]
	str r12, [r4, #2820]
	ldr r12, [r4, #2808]
	str r12, [r4, #2824]
	ldr r12, [r4, #2812]
	str r12, [r4, #2828]
	ldr r12, [r2, #0]
	str r12, [r4, #2800]
	ldr r12, [r2, #4]
	str r12, [r4, #2804]
	ldr r12, [r2, #8]
	str r12, [r4, #2808]
	ldr r12, [r2, #12]
	str r12, [r4, #2812]
	b 26f
25:
	ldr r12, [r2, #0]
	str r12, [r4, #2816]
	ldr r12, [r2, #4]
	str r12, [r4, #2820]
	ldr r12, [r2, #8]
	str r12, [r4, #2824]
	ldr r12, [r2, #12]
	str r12, [r4, #2828]
26:
	mov r12, #33554432
	str r12, [r4, #2784]
	mov r12, #0
	str r12, [r4, #2788]
	add r0, r10, #1
	rev r12, r0
	str r12, [r4, #2792]
	lsr r11, r11, #1
	rev r12, r11
	str r12, [r4, #2796]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #80
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n16}
	add r10, r10, #1
	cmp r10, #3
	bne 24b
	ldr r12, [r4, #2800]
	str r12, [r4, #1664]
	ldr r12, [r4, #2804]
	str r12, [r4, #1668]
	ldr r12, [r4, #2808]
	str r12, [r4, #1672]
	ldr r12, [r4, #2812]
	str r12, [r4, #1676]
	ldr r5, [r4, #1092]
	ldr r6, [r4, #1096]
	ldr r7, [r4, #1100]
	ldr r8, [r4, #1104]
	ldr r9, [r4, #1108]
	ldr r10, [r4, #1112]
	ldr r11, [r4, #1116]
	ldr lr, [r4, #1120]
	ldr r4, [r4, #1088]
	bx lr
	.p2align 6
