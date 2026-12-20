// The functions of `src/internal/vg_slhdsa_shake_xmsspk_256s.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_xmsspk_256s:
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
	cmp r1, #96
	bne 20b
	mov r3, #960
	sub r3, r3, r2
	lsr r1, r3, #8
	and r1, r1, #15
	strb r1, [r4, #1600]
	lsr r1, r3, #4
	and r1, r1, #15
	strb r1, [r4, #1601]
	and r1, r3, #15
	strb r1, [r4, #1602]
	mov r7, #0
	mov r9, r6
21:
	mov r12, #0
	str r12, [r4, #2800]
	rev r12, r5
	str r12, [r4, #2804]
	rev r12, r7
	str r12, [r4, #2808]
	ldr r12, [r9, #0]
	str r12, [r4, #2816]
	ldr r12, [r9, #4]
	str r12, [r4, #2820]
	ldr r12, [r9, #8]
	str r12, [r4, #2824]
	ldr r12, [r9, #12]
	str r12, [r4, #2828]
	ldr r12, [r9, #16]
	str r12, [r4, #2832]
	ldr r12, [r9, #20]
	str r12, [r4, #2836]
	ldr r12, [r9, #24]
	str r12, [r4, #2840]
	ldr r12, [r9, #28]
	str r12, [r4, #2844]
	add r0, r4, r7
	ldrb r8, [r0, #1536]
	cmp r8, #15
	beq 22f
23:
	rev r12, r8
	str r12, [r4, #2812]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #96
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n32}
	add r8, r8, #1
	cmp r8, #15
	bne 23b
22:
	mov r0, r7
	lsl r0, r0, #5
	add r0, r0, r4
	add r0, r0, #3328
	ldr r12, [r4, #2816]
	str r12, [r0, #0]
	ldr r12, [r4, #2820]
	str r12, [r0, #4]
	ldr r12, [r4, #2824]
	str r12, [r0, #8]
	ldr r12, [r4, #2828]
	str r12, [r0, #12]
	ldr r12, [r4, #2832]
	str r12, [r0, #16]
	ldr r12, [r4, #2836]
	str r12, [r0, #20]
	ldr r12, [r4, #2840]
	str r12, [r0, #24]
	ldr r12, [r4, #2844]
	str r12, [r0, #28]
	add r9, r9, #32
	add r7, r7, #1
	cmp r7, #67
	bne 21b
	add r1, r4, #3264
	mov r12, #16777216
	str r12, [r1, #48]
	rev r12, r5
	str r12, [r1, #52]
	mov r12, #0
	str r12, [r1, #56]
	mov r12, #0
	str r12, [r1, #60]
	add r0, r4, #3264
	mov r1, #2208
	mov r2, #2208
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n32}
	add r0, r4, #3328
	ldr r12, [r0, #0]
	str r12, [r4, #2816]
	ldr r12, [r0, #4]
	str r12, [r4, #2820]
	ldr r12, [r0, #8]
	str r12, [r4, #2824]
	ldr r12, [r0, #12]
	str r12, [r4, #2828]
	ldr r12, [r0, #16]
	str r12, [r4, #2832]
	ldr r12, [r0, #20]
	str r12, [r4, #2836]
	ldr r12, [r0, #24]
	str r12, [r4, #2840]
	ldr r12, [r0, #28]
	str r12, [r4, #2844]
	mov r10, #0
	mov r11, r5
24:
	mov r2, r10
	lsl r2, r2, #5
	add r2, r2, r6
	add r2, r2, #2144
	and r0, r11, #1
	cmp r0, #0
	beq 25f
	ldr r12, [r4, #2816]
	str r12, [r4, #2848]
	ldr r12, [r4, #2820]
	str r12, [r4, #2852]
	ldr r12, [r4, #2824]
	str r12, [r4, #2856]
	ldr r12, [r4, #2828]
	str r12, [r4, #2860]
	ldr r12, [r4, #2832]
	str r12, [r4, #2864]
	ldr r12, [r4, #2836]
	str r12, [r4, #2868]
	ldr r12, [r4, #2840]
	str r12, [r4, #2872]
	ldr r12, [r4, #2844]
	str r12, [r4, #2876]
	ldr r12, [r2, #0]
	str r12, [r4, #2816]
	ldr r12, [r2, #4]
	str r12, [r4, #2820]
	ldr r12, [r2, #8]
	str r12, [r4, #2824]
	ldr r12, [r2, #12]
	str r12, [r4, #2828]
	ldr r12, [r2, #16]
	str r12, [r4, #2832]
	ldr r12, [r2, #20]
	str r12, [r4, #2836]
	ldr r12, [r2, #24]
	str r12, [r4, #2840]
	ldr r12, [r2, #28]
	str r12, [r4, #2844]
	b 26f
25:
	ldr r12, [r2, #0]
	str r12, [r4, #2848]
	ldr r12, [r2, #4]
	str r12, [r4, #2852]
	ldr r12, [r2, #8]
	str r12, [r4, #2856]
	ldr r12, [r2, #12]
	str r12, [r4, #2860]
	ldr r12, [r2, #16]
	str r12, [r4, #2864]
	ldr r12, [r2, #20]
	str r12, [r4, #2868]
	ldr r12, [r2, #24]
	str r12, [r4, #2872]
	ldr r12, [r2, #28]
	str r12, [r4, #2876]
26:
	mov r12, #33554432
	str r12, [r4, #2800]
	mov r12, #0
	str r12, [r4, #2804]
	add r0, r10, #1
	rev r12, r0
	str r12, [r4, #2808]
	lsr r11, r11, #1
	rev r12, r11
	str r12, [r4, #2812]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #128
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n32}
	add r10, r10, #1
	cmp r10, #8
	bne 24b
	ldr r12, [r4, #2816]
	str r12, [r4, #1664]
	ldr r12, [r4, #2820]
	str r12, [r4, #1668]
	ldr r12, [r4, #2824]
	str r12, [r4, #1672]
	ldr r12, [r4, #2828]
	str r12, [r4, #1676]
	ldr r12, [r4, #2832]
	str r12, [r4, #1680]
	ldr r12, [r4, #2836]
	str r12, [r4, #1684]
	ldr r12, [r4, #2840]
	str r12, [r4, #1688]
	ldr r12, [r4, #2844]
	str r12, [r4, #1692]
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
