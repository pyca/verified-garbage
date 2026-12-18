// The functions of `src/internal/vg_slhdsa_shake_levels_n16.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_levels_n16:
	str r4, [r0, #1216]
	str r5, [r0, #1220]
	str r6, [r0, #1224]
	str r7, [r0, #1228]
	str r8, [r0, #1232]
	str r9, [r0, #1236]
	str r10, [r0, #1240]
	str r11, [r0, #1244]
	str lr, [r0, #1248]
	mov r4, r0
	add r5, r4, #12096
	mov r8, r1
	mov r7, r2
	mov r6, r3
	ldr r10, [r4, #1272]
	ldr r11, [r4, #1256]
	ldr r0, [r4, #1260]
	lsr r0, r0, #1
	str r0, [r4, #1276]
	cmp r7, #0
	beq 20f
	mov r0, r7
21:
	lsr r10, r10, #1
	lsr r11, r11, #1
	ldr r1, [r4, #1276]
	lsr r1, r1, #1
	str r1, [r4, #1276]
	subs r0, r0, #1
	bne 21b
20:
22:
	eor r3, r10, #1
	mov r9, #0
	mov r0, r5
23:
	add r1, r11, r9
	eor r1, r1, r3
	sub r1, r1, #1
	lsr r1, r1, #31
	sub r1, r1, #1
	mvn r1, r1
	ldr r2, [r0, #0]
	and r2, r2, r1
	ldr r12, [r6, #0]
	eor r12, r12, r2
	str r12, [r6, #0]
	ldr r2, [r0, #4]
	and r2, r2, r1
	ldr r12, [r6, #4]
	eor r12, r12, r2
	str r12, [r6, #4]
	ldr r2, [r0, #8]
	and r2, r2, r1
	ldr r12, [r6, #8]
	eor r12, r12, r2
	str r12, [r6, #8]
	ldr r2, [r0, #12]
	and r2, r2, r1
	ldr r12, [r6, #12]
	eor r12, r12, r2
	str r12, [r6, #12]
	add r0, r0, #16
	add r9, r9, #1
	cmp r9, r8
	bne 23b
	lsr r8, r8, #1
	mov r9, #0
24:
	add r0, r7, #1
	ldr r1, [r4, #1276]
	add r1, r1, r9
	mov r2, r9
	lsl r2, r2, #4
	add r2, r5, r2, lsl #1
	ldr r3, [r4, #1264]
	rev r12, r3
	str r12, [r4, #2784]
	ldr r3, [r4, #1268]
	rev r12, r3
	str r12, [r4, #2788]
	rev r12, r0
	str r12, [r4, #2792]
	add r3, r1, #0
	rev r12, r3
	str r12, [r4, #2796]
	ldr r12, [r2, #0]
	str r12, [r4, #2800]
	ldr r12, [r2, #4]
	str r12, [r4, #2804]
	ldr r12, [r2, #8]
	str r12, [r4, #2808]
	ldr r12, [r2, #12]
	str r12, [r4, #2812]
	ldr r12, [r2, #16]
	str r12, [r4, #2816]
	ldr r12, [r2, #20]
	str r12, [r4, #2820]
	ldr r12, [r2, #24]
	str r12, [r4, #2824]
	ldr r12, [r2, #28]
	str r12, [r4, #2828]
	ldr r3, [r4, #1264]
	rev r12, r3
	str r12, [r4, #2912]
	ldr r3, [r4, #1268]
	rev r12, r3
	str r12, [r4, #2916]
	rev r12, r0
	str r12, [r4, #2920]
	add r3, r1, #1
	rev r12, r3
	str r12, [r4, #2924]
	ldr r12, [r2, #32]
	str r12, [r4, #2928]
	ldr r12, [r2, #36]
	str r12, [r4, #2932]
	ldr r12, [r2, #40]
	str r12, [r4, #2936]
	ldr r12, [r2, #44]
	str r12, [r4, #2940]
	ldr r12, [r2, #48]
	str r12, [r4, #2944]
	ldr r12, [r2, #52]
	str r12, [r4, #2948]
	ldr r12, [r2, #56]
	str r12, [r4, #2952]
	ldr r12, [r2, #60]
	str r12, [r4, #2956]
	ldr r3, [r4, #1264]
	rev r12, r3
	str r12, [r4, #3040]
	ldr r3, [r4, #1268]
	rev r12, r3
	str r12, [r4, #3044]
	rev r12, r0
	str r12, [r4, #3048]
	add r3, r1, #2
	rev r12, r3
	str r12, [r4, #3052]
	ldr r12, [r2, #64]
	str r12, [r4, #3056]
	ldr r12, [r2, #68]
	str r12, [r4, #3060]
	ldr r12, [r2, #72]
	str r12, [r4, #3064]
	ldr r12, [r2, #76]
	str r12, [r4, #3068]
	ldr r12, [r2, #80]
	str r12, [r4, #3072]
	ldr r12, [r2, #84]
	str r12, [r4, #3076]
	ldr r12, [r2, #88]
	str r12, [r4, #3080]
	ldr r12, [r2, #92]
	str r12, [r4, #3084]
	ldr r3, [r4, #1264]
	rev r12, r3
	str r12, [r4, #3168]
	ldr r3, [r4, #1268]
	rev r12, r3
	str r12, [r4, #3172]
	rev r12, r0
	str r12, [r4, #3176]
	add r3, r1, #3
	rev r12, r3
	str r12, [r4, #3180]
	ldr r12, [r2, #96]
	str r12, [r4, #3184]
	ldr r12, [r2, #100]
	str r12, [r4, #3188]
	ldr r12, [r2, #104]
	str r12, [r4, #3192]
	ldr r12, [r2, #108]
	str r12, [r4, #3196]
	ldr r12, [r2, #112]
	str r12, [r4, #3200]
	ldr r12, [r2, #116]
	str r12, [r4, #3204]
	ldr r12, [r2, #120]
	str r12, [r4, #3208]
	ldr r12, [r2, #124]
	str r12, [r4, #3212]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #80
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	mov r0, r9
	lsl r0, r0, #4
	add r0, r0, r5
	ldr r12, [r4, #2800]
	str r12, [r0, #0]
	ldr r12, [r4, #2804]
	str r12, [r0, #4]
	ldr r12, [r4, #2808]
	str r12, [r0, #8]
	ldr r12, [r4, #2812]
	str r12, [r0, #12]
	ldr r12, [r4, #2928]
	str r12, [r0, #16]
	ldr r12, [r4, #2932]
	str r12, [r0, #20]
	ldr r12, [r4, #2936]
	str r12, [r0, #24]
	ldr r12, [r4, #2940]
	str r12, [r0, #28]
	ldr r12, [r4, #3056]
	str r12, [r0, #32]
	ldr r12, [r4, #3060]
	str r12, [r0, #36]
	ldr r12, [r4, #3064]
	str r12, [r0, #40]
	ldr r12, [r4, #3068]
	str r12, [r0, #44]
	ldr r12, [r4, #3184]
	str r12, [r0, #48]
	ldr r12, [r4, #3188]
	str r12, [r0, #52]
	ldr r12, [r4, #3192]
	str r12, [r0, #56]
	ldr r12, [r4, #3196]
	str r12, [r0, #60]
	add r9, r9, #4
	sub r0, r9, r8
	lsr r0, r0, #31
	cmp r0, #0
	bne 24b
	add r6, r6, #16
	add r7, r7, #1
	lsr r10, r10, #1
	lsr r11, r11, #1
	ldr r1, [r4, #1276]
	lsr r1, r1, #1
	str r1, [r4, #1276]
	cmp r8, #1
	bne 22b
	ldr r5, [r4, #1220]
	ldr r6, [r4, #1224]
	ldr r7, [r4, #1228]
	ldr r8, [r4, #1232]
	ldr r9, [r4, #1236]
	ldr r10, [r4, #1240]
	ldr r11, [r4, #1244]
	ldr lr, [r4, #1248]
	ldr r4, [r4, #1216]
	bx lr
	.p2align 6
