// The functions of `src/internal/vg_slhdsa_shake_forspk_256s.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_forspk_256s:
	str r4, [r0, #1152]
	str r5, [r0, #1156]
	str r6, [r0, #1160]
	str r7, [r0, #1164]
	str r8, [r0, #1168]
	str r9, [r0, #1172]
	str r10, [r0, #1176]
	str lr, [r0, #1180]
	mov r4, r0
	mov r6, r1
	mov r5, r2
	add r2, r4, #1472
	add r3, r4, #1728
	mov r12, #6
20:
	ldrb r0, [r2, #0]
	ldrb r1, [r2, #1]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #2]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #18
	str r0, [r3, #0]
	ldrb r0, [r2, #1]
	ldrb r1, [r2, #2]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #3]
	orr r0, r0, r1
	lsl r0, r0, #14
	lsr r0, r0, #18
	str r0, [r3, #4]
	ldrb r0, [r2, #3]
	ldrb r1, [r2, #4]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #5]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #18
	str r0, [r3, #8]
	ldrb r0, [r2, #5]
	ldrb r1, [r2, #6]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #7]
	orr r0, r0, r1
	lsl r0, r0, #10
	lsr r0, r0, #18
	str r0, [r3, #12]
	add r2, r2, #7
	add r3, r3, #16
	subs r12, r12, #1
	bne 20b
	mov r7, #0
	mov r10, #0
21:
	add r0, r4, r7, lsl #2
	ldr r9, [r0, #1728]
	add r9, r9, r10
	mov r12, #50331648
	str r12, [r4, #2800]
	rev r12, r5
	str r12, [r4, #2804]
	mov r12, #0
	str r12, [r4, #2808]
	rev r12, r9
	str r12, [r4, #2812]
	ldr r12, [r6, #0]
	str r12, [r4, #2816]
	ldr r12, [r6, #4]
	str r12, [r4, #2820]
	ldr r12, [r6, #8]
	str r12, [r4, #2824]
	ldr r12, [r6, #12]
	str r12, [r4, #2828]
	ldr r12, [r6, #16]
	str r12, [r4, #2832]
	ldr r12, [r6, #20]
	str r12, [r4, #2836]
	ldr r12, [r6, #24]
	str r12, [r4, #2840]
	ldr r12, [r6, #28]
	str r12, [r4, #2844]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #96
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n32}
	mov r8, #0
22:
	mov r2, r8
	lsl r2, r2, #5
	add r2, r2, r6
	add r2, r2, #32
	and r0, r9, #1
	cmp r0, #0
	beq 23f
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
	b 24f
23:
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
24:
	lsr r9, r9, #1
	add r0, r8, #1
	rev r12, r0
	str r12, [r4, #2808]
	rev r12, r9
	str r12, [r4, #2812]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #128
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n32}
	add r8, r8, #1
	cmp r8, #14
	bne 22b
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
	add r6, r6, #480
	add r10, r10, #16384
	add r7, r7, #1
	cmp r7, #22
	bne 21b
	add r1, r4, #3264
	mov r12, #67108864
	str r12, [r1, #48]
	rev r12, r5
	str r12, [r1, #52]
	mov r12, #0
	str r12, [r1, #56]
	mov r12, #0
	str r12, [r1, #60]
	add r0, r4, #3264
	mov r1, #2208
	mov r2, #768
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n32}
	add r0, r4, #3328
	ldr r12, [r0, #0]
	str r12, [r4, #1664]
	ldr r12, [r0, #4]
	str r12, [r4, #1668]
	ldr r12, [r0, #8]
	str r12, [r4, #1672]
	ldr r12, [r0, #12]
	str r12, [r4, #1676]
	ldr r12, [r0, #16]
	str r12, [r4, #1680]
	ldr r12, [r0, #20]
	str r12, [r4, #1684]
	ldr r12, [r0, #24]
	str r12, [r4, #1688]
	ldr r12, [r0, #28]
	str r12, [r4, #1692]
	ldr r5, [r4, #1156]
	ldr r6, [r4, #1160]
	ldr r7, [r4, #1164]
	ldr r8, [r4, #1168]
	ldr r9, [r4, #1172]
	ldr r10, [r4, #1176]
	ldr lr, [r4, #1180]
	ldr r4, [r4, #1152]
	bx lr
	.p2align 6
