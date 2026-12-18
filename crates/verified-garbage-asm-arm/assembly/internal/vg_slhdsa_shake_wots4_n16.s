// The functions of `src/internal/vg_slhdsa_shake_wots4_n16.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_wots4_n16:
	str r4, [r0, #1024]
	str r5, [r0, #1028]
	str r6, [r0, #1032]
	str r7, [r0, #1036]
	str r8, [r0, #1040]
	str r9, [r0, #1044]
	str lr, [r0, #1048]
	mov r4, r0
	mov r5, r1
	mov r8, r2
	mov r9, r3
	add r0, r5, #0
	add r1, r4, #3264
	rev r12, r0
	str r12, [r4, #2788]
	rev r12, r0
	str r12, [r1, #36]
	mov r12, #16777216
	str r12, [r1, #32]
	mov r12, #0
	str r12, [r1, #40]
	mov r12, #0
	str r12, [r1, #44]
	add r0, r5, #1
	movw r1, #5472
	add r1, r4, r1
	rev r12, r0
	str r12, [r4, #2916]
	rev r12, r0
	str r12, [r1, #36]
	mov r12, #16777216
	str r12, [r1, #32]
	mov r12, #0
	str r12, [r1, #40]
	mov r12, #0
	str r12, [r1, #44]
	add r0, r5, #2
	add r1, r4, #7680
	rev r12, r0
	str r12, [r4, #3044]
	rev r12, r0
	str r12, [r1, #36]
	mov r12, #16777216
	str r12, [r1, #32]
	mov r12, #0
	str r12, [r1, #40]
	mov r12, #0
	str r12, [r1, #44]
	add r0, r5, #3
	movw r1, #9888
	add r1, r4, r1
	rev r12, r0
	str r12, [r4, #3172]
	rev r12, r0
	str r12, [r1, #36]
	mov r12, #16777216
	str r12, [r1, #32]
	mov r12, #0
	str r12, [r1, #40]
	mov r12, #0
	str r12, [r1, #44]
	mov r6, #0
20:
	mov r12, #83886080
	str r12, [r4, #2784]
	rev r12, r6
	str r12, [r4, #2792]
	mov r12, #0
	str r12, [r4, #2796]
	ldr r12, [r4, #1344]
	str r12, [r4, #2800]
	ldr r12, [r4, #1348]
	str r12, [r4, #2804]
	ldr r12, [r4, #1352]
	str r12, [r4, #2808]
	ldr r12, [r4, #1356]
	str r12, [r4, #2812]
	mov r12, #83886080
	str r12, [r4, #2912]
	rev r12, r6
	str r12, [r4, #2920]
	mov r12, #0
	str r12, [r4, #2924]
	ldr r12, [r4, #1344]
	str r12, [r4, #2928]
	ldr r12, [r4, #1348]
	str r12, [r4, #2932]
	ldr r12, [r4, #1352]
	str r12, [r4, #2936]
	ldr r12, [r4, #1356]
	str r12, [r4, #2940]
	mov r12, #83886080
	str r12, [r4, #3040]
	rev r12, r6
	str r12, [r4, #3048]
	mov r12, #0
	str r12, [r4, #3052]
	ldr r12, [r4, #1344]
	str r12, [r4, #3056]
	ldr r12, [r4, #1348]
	str r12, [r4, #3060]
	ldr r12, [r4, #1352]
	str r12, [r4, #3064]
	ldr r12, [r4, #1356]
	str r12, [r4, #3068]
	mov r12, #83886080
	str r12, [r4, #3168]
	rev r12, r6
	str r12, [r4, #3176]
	mov r12, #0
	str r12, [r4, #3180]
	ldr r12, [r4, #1344]
	str r12, [r4, #3184]
	ldr r12, [r4, #1348]
	str r12, [r4, #3188]
	ldr r12, [r4, #1352]
	str r12, [r4, #3192]
	ldr r12, [r4, #1356]
	str r12, [r4, #3196]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #64
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	mov r12, #0
	str r12, [r4, #2784]
	mov r12, #0
	str r12, [r4, #2912]
	mov r12, #0
	str r12, [r4, #3040]
	mov r12, #0
	str r12, [r4, #3168]
	mov r7, #0
21:
	add r12, r4, r6
	ldrb r12, [r12, #1536]
	eor r0, r7, r12
	mov r1, r6
	lsl r1, r1, #4
	add r1, r1, r9
	add r2, r5, #0
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [r4, #2800]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [r4, #2804]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r4, #2808]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [r4, #2812]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	add r2, r5, #1
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [r4, #2928]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [r4, #2932]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r4, #2936]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [r4, #2940]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	add r2, r5, #2
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [r4, #3056]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [r4, #3060]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r4, #3064]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [r4, #3068]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	add r2, r5, #3
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [r4, #3184]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [r4, #3188]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r4, #3192]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [r4, #3196]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	rev r12, r7
	str r12, [r4, #2796]
	rev r12, r7
	str r12, [r4, #2924]
	rev r12, r7
	str r12, [r4, #3052]
	rev r12, r7
	str r12, [r4, #3180]
	add r0, r4, #2752
	mov r1, #128
	mov r2, #64
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	add r7, r7, #1
	cmp r7, #15
	bne 21b
	add r12, r4, r6
	ldrb r12, [r12, #1536]
	eor r0, r7, r12
	mov r1, r6
	lsl r1, r1, #4
	add r1, r1, r9
	add r2, r5, #0
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [r4, #2800]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [r4, #2804]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r4, #2808]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [r4, #2812]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	add r2, r5, #1
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [r4, #2928]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [r4, #2932]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r4, #2936]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [r4, #2940]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	add r2, r5, #2
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [r4, #3056]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [r4, #3060]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r4, #3064]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [r4, #3068]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	add r2, r5, #3
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [r4, #3184]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [r4, #3188]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [r4, #3192]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [r4, #3196]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	mov r0, r6
	lsl r0, r0, #4
	add r0, r0, r4
	add r1, r0, #3312
	ldr r12, [r4, #2800]
	str r12, [r1, #0]
	ldr r12, [r4, #2804]
	str r12, [r1, #4]
	ldr r12, [r4, #2808]
	str r12, [r1, #8]
	ldr r12, [r4, #2812]
	str r12, [r1, #12]
	movw r1, #5520
	add r1, r0, r1
	ldr r12, [r4, #2928]
	str r12, [r1, #0]
	ldr r12, [r4, #2932]
	str r12, [r1, #4]
	ldr r12, [r4, #2936]
	str r12, [r1, #8]
	ldr r12, [r4, #2940]
	str r12, [r1, #12]
	movw r1, #7728
	add r1, r0, r1
	ldr r12, [r4, #3056]
	str r12, [r1, #0]
	ldr r12, [r4, #3060]
	str r12, [r1, #4]
	ldr r12, [r4, #3064]
	str r12, [r1, #8]
	ldr r12, [r4, #3068]
	str r12, [r1, #12]
	movw r1, #9936
	add r1, r0, r1
	ldr r12, [r4, #3184]
	str r12, [r1, #0]
	ldr r12, [r4, #3188]
	str r12, [r1, #4]
	ldr r12, [r4, #3192]
	str r12, [r1, #8]
	ldr r12, [r4, #3196]
	str r12, [r1, #12]
	add r6, r6, #1
	cmp r6, #35
	bne 20b
	add r0, r4, #3264
	mov r1, #2208
	mov r2, #608
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	mov r0, r5
	lsl r0, r0, #4
	add r0, r0, r4
	add r0, r0, #12096
	add r1, r4, #3312
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	movw r1, #5520
	add r1, r4, r1
	ldr r12, [r1, #0]
	str r12, [r0, #16]
	ldr r12, [r1, #4]
	str r12, [r0, #20]
	ldr r12, [r1, #8]
	str r12, [r0, #24]
	ldr r12, [r1, #12]
	str r12, [r0, #28]
	movw r1, #7728
	add r1, r4, r1
	ldr r12, [r1, #0]
	str r12, [r0, #32]
	ldr r12, [r1, #4]
	str r12, [r0, #36]
	ldr r12, [r1, #8]
	str r12, [r0, #40]
	ldr r12, [r1, #12]
	str r12, [r0, #44]
	movw r1, #9936
	add r1, r4, r1
	ldr r12, [r1, #0]
	str r12, [r0, #48]
	ldr r12, [r1, #4]
	str r12, [r0, #52]
	ldr r12, [r1, #8]
	str r12, [r0, #56]
	ldr r12, [r1, #12]
	str r12, [r0, #60]
	ldr r5, [r4, #1028]
	ldr r6, [r4, #1032]
	ldr r7, [r4, #1036]
	ldr r8, [r4, #1040]
	ldr r9, [r4, #1044]
	ldr lr, [r4, #1048]
	ldr r4, [r4, #1024]
	bx lr
	.p2align 6
