// The functions of `src/internal/vg_argon2_compress.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_argon2_compress:
	str r4, [r3, #2048]
	str r5, [r3, #2052]
	str r6, [r3, #2056]
	str r7, [r3, #2060]
	str r8, [r3, #2064]
	str r9, [r3, #2068]
	str r10, [r3, #2072]
	str lr, [r3, #2076]
	str r2, [r3, #2084]
	mov r6, #16
20:
	ldr r4, [r0, #0]
	ldr r5, [r1, #0]
	eor r4, r4, r5
	str r4, [r3, #0]
	str r4, [r3, #1024]
	ldr r4, [r0, #4]
	ldr r5, [r1, #4]
	eor r4, r4, r5
	str r4, [r3, #4]
	str r4, [r3, #1028]
	ldr r4, [r0, #8]
	ldr r5, [r1, #8]
	eor r4, r4, r5
	str r4, [r3, #8]
	str r4, [r3, #1032]
	ldr r4, [r0, #12]
	ldr r5, [r1, #12]
	eor r4, r4, r5
	str r4, [r3, #12]
	str r4, [r3, #1036]
	ldr r4, [r0, #16]
	ldr r5, [r1, #16]
	eor r4, r4, r5
	str r4, [r3, #16]
	str r4, [r3, #1040]
	ldr r4, [r0, #20]
	ldr r5, [r1, #20]
	eor r4, r4, r5
	str r4, [r3, #20]
	str r4, [r3, #1044]
	ldr r4, [r0, #24]
	ldr r5, [r1, #24]
	eor r4, r4, r5
	str r4, [r3, #24]
	str r4, [r3, #1048]
	ldr r4, [r0, #28]
	ldr r5, [r1, #28]
	eor r4, r4, r5
	str r4, [r3, #28]
	str r4, [r3, #1052]
	ldr r4, [r0, #32]
	ldr r5, [r1, #32]
	eor r4, r4, r5
	str r4, [r3, #32]
	str r4, [r3, #1056]
	ldr r4, [r0, #36]
	ldr r5, [r1, #36]
	eor r4, r4, r5
	str r4, [r3, #36]
	str r4, [r3, #1060]
	ldr r4, [r0, #40]
	ldr r5, [r1, #40]
	eor r4, r4, r5
	str r4, [r3, #40]
	str r4, [r3, #1064]
	ldr r4, [r0, #44]
	ldr r5, [r1, #44]
	eor r4, r4, r5
	str r4, [r3, #44]
	str r4, [r3, #1068]
	ldr r4, [r0, #48]
	ldr r5, [r1, #48]
	eor r4, r4, r5
	str r4, [r3, #48]
	str r4, [r3, #1072]
	ldr r4, [r0, #52]
	ldr r5, [r1, #52]
	eor r4, r4, r5
	str r4, [r3, #52]
	str r4, [r3, #1076]
	ldr r4, [r0, #56]
	ldr r5, [r1, #56]
	eor r4, r4, r5
	str r4, [r3, #56]
	str r4, [r3, #1080]
	ldr r4, [r0, #60]
	ldr r5, [r1, #60]
	eor r4, r4, r5
	str r4, [r3, #60]
	str r4, [r3, #1084]
	add r0, r0, #64
	add r1, r1, #64
	add r3, r3, #64
	subs r6, r6, #1
	bne 20b
	sub r3, r3, #1024
	mov r0, #8
	str r0, [r3, #2088]
21:
	ldr r4, [r3, #1024]
	ldr r5, [r3, #1028]
	ldr r6, [r3, #1056]
	ldr r7, [r3, #1060]
	ldr r8, [r3, #1088]
	ldr r9, [r3, #1092]
	ldr r10, [r3, #1120]
	ldr r12, [r3, #1124]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1024]
	str r5, [r3, #1028]
	str r12, [r3, #1056]
	str r7, [r3, #1060]
	str r8, [r3, #1088]
	str r9, [r3, #1092]
	str r6, [r3, #1120]
	str r10, [r3, #1124]
	ldr r4, [r3, #1032]
	ldr r5, [r3, #1036]
	ldr r6, [r3, #1064]
	ldr r7, [r3, #1068]
	ldr r8, [r3, #1096]
	ldr r9, [r3, #1100]
	ldr r10, [r3, #1128]
	ldr r12, [r3, #1132]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1032]
	str r5, [r3, #1036]
	str r12, [r3, #1064]
	str r7, [r3, #1068]
	str r8, [r3, #1096]
	str r9, [r3, #1100]
	str r6, [r3, #1128]
	str r10, [r3, #1132]
	ldr r4, [r3, #1040]
	ldr r5, [r3, #1044]
	ldr r6, [r3, #1072]
	ldr r7, [r3, #1076]
	ldr r8, [r3, #1104]
	ldr r9, [r3, #1108]
	ldr r10, [r3, #1136]
	ldr r12, [r3, #1140]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1040]
	str r5, [r3, #1044]
	str r12, [r3, #1072]
	str r7, [r3, #1076]
	str r8, [r3, #1104]
	str r9, [r3, #1108]
	str r6, [r3, #1136]
	str r10, [r3, #1140]
	ldr r4, [r3, #1048]
	ldr r5, [r3, #1052]
	ldr r6, [r3, #1080]
	ldr r7, [r3, #1084]
	ldr r8, [r3, #1112]
	ldr r9, [r3, #1116]
	ldr r10, [r3, #1144]
	ldr r12, [r3, #1148]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1048]
	str r5, [r3, #1052]
	str r12, [r3, #1080]
	str r7, [r3, #1084]
	str r8, [r3, #1112]
	str r9, [r3, #1116]
	str r6, [r3, #1144]
	str r10, [r3, #1148]
	ldr r4, [r3, #1024]
	ldr r5, [r3, #1028]
	ldr r6, [r3, #1064]
	ldr r7, [r3, #1068]
	ldr r8, [r3, #1104]
	ldr r9, [r3, #1108]
	ldr r10, [r3, #1144]
	ldr r12, [r3, #1148]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1024]
	str r5, [r3, #1028]
	str r12, [r3, #1064]
	str r7, [r3, #1068]
	str r8, [r3, #1104]
	str r9, [r3, #1108]
	str r6, [r3, #1144]
	str r10, [r3, #1148]
	ldr r4, [r3, #1032]
	ldr r5, [r3, #1036]
	ldr r6, [r3, #1072]
	ldr r7, [r3, #1076]
	ldr r8, [r3, #1112]
	ldr r9, [r3, #1116]
	ldr r10, [r3, #1120]
	ldr r12, [r3, #1124]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1032]
	str r5, [r3, #1036]
	str r12, [r3, #1072]
	str r7, [r3, #1076]
	str r8, [r3, #1112]
	str r9, [r3, #1116]
	str r6, [r3, #1120]
	str r10, [r3, #1124]
	ldr r4, [r3, #1040]
	ldr r5, [r3, #1044]
	ldr r6, [r3, #1080]
	ldr r7, [r3, #1084]
	ldr r8, [r3, #1088]
	ldr r9, [r3, #1092]
	ldr r10, [r3, #1128]
	ldr r12, [r3, #1132]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1040]
	str r5, [r3, #1044]
	str r12, [r3, #1080]
	str r7, [r3, #1084]
	str r8, [r3, #1088]
	str r9, [r3, #1092]
	str r6, [r3, #1128]
	str r10, [r3, #1132]
	ldr r4, [r3, #1048]
	ldr r5, [r3, #1052]
	ldr r6, [r3, #1056]
	ldr r7, [r3, #1060]
	ldr r8, [r3, #1096]
	ldr r9, [r3, #1100]
	ldr r10, [r3, #1136]
	ldr r12, [r3, #1140]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1048]
	str r5, [r3, #1052]
	str r12, [r3, #1056]
	str r7, [r3, #1060]
	str r8, [r3, #1096]
	str r9, [r3, #1100]
	str r6, [r3, #1136]
	str r10, [r3, #1140]
	ldr r0, [r3, #2088]
	sub r0, r0, #1
	add r3, r3, #128
	str r0, [r3, #2088]
	cmp r0, #0
	bne 21b
	sub r3, r3, #1024
	mov r0, #8
	str r0, [r3, #2088]
22:
	ldr r4, [r3, #1024]
	ldr r5, [r3, #1028]
	ldr r6, [r3, #1280]
	ldr r7, [r3, #1284]
	ldr r8, [r3, #1536]
	ldr r9, [r3, #1540]
	ldr r10, [r3, #1792]
	ldr r12, [r3, #1796]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1024]
	str r5, [r3, #1028]
	str r12, [r3, #1280]
	str r7, [r3, #1284]
	str r8, [r3, #1536]
	str r9, [r3, #1540]
	str r6, [r3, #1792]
	str r10, [r3, #1796]
	ldr r4, [r3, #1032]
	ldr r5, [r3, #1036]
	ldr r6, [r3, #1288]
	ldr r7, [r3, #1292]
	ldr r8, [r3, #1544]
	ldr r9, [r3, #1548]
	ldr r10, [r3, #1800]
	ldr r12, [r3, #1804]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1032]
	str r5, [r3, #1036]
	str r12, [r3, #1288]
	str r7, [r3, #1292]
	str r8, [r3, #1544]
	str r9, [r3, #1548]
	str r6, [r3, #1800]
	str r10, [r3, #1804]
	ldr r4, [r3, #1152]
	ldr r5, [r3, #1156]
	ldr r6, [r3, #1408]
	ldr r7, [r3, #1412]
	ldr r8, [r3, #1664]
	ldr r9, [r3, #1668]
	ldr r10, [r3, #1920]
	ldr r12, [r3, #1924]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1152]
	str r5, [r3, #1156]
	str r12, [r3, #1408]
	str r7, [r3, #1412]
	str r8, [r3, #1664]
	str r9, [r3, #1668]
	str r6, [r3, #1920]
	str r10, [r3, #1924]
	ldr r4, [r3, #1160]
	ldr r5, [r3, #1164]
	ldr r6, [r3, #1416]
	ldr r7, [r3, #1420]
	ldr r8, [r3, #1672]
	ldr r9, [r3, #1676]
	ldr r10, [r3, #1928]
	ldr r12, [r3, #1932]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1160]
	str r5, [r3, #1164]
	str r12, [r3, #1416]
	str r7, [r3, #1420]
	str r8, [r3, #1672]
	str r9, [r3, #1676]
	str r6, [r3, #1928]
	str r10, [r3, #1932]
	ldr r4, [r3, #1024]
	ldr r5, [r3, #1028]
	ldr r6, [r3, #1288]
	ldr r7, [r3, #1292]
	ldr r8, [r3, #1664]
	ldr r9, [r3, #1668]
	ldr r10, [r3, #1928]
	ldr r12, [r3, #1932]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1024]
	str r5, [r3, #1028]
	str r12, [r3, #1288]
	str r7, [r3, #1292]
	str r8, [r3, #1664]
	str r9, [r3, #1668]
	str r6, [r3, #1928]
	str r10, [r3, #1932]
	ldr r4, [r3, #1032]
	ldr r5, [r3, #1036]
	ldr r6, [r3, #1408]
	ldr r7, [r3, #1412]
	ldr r8, [r3, #1672]
	ldr r9, [r3, #1676]
	ldr r10, [r3, #1792]
	ldr r12, [r3, #1796]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1032]
	str r5, [r3, #1036]
	str r12, [r3, #1408]
	str r7, [r3, #1412]
	str r8, [r3, #1672]
	str r9, [r3, #1676]
	str r6, [r3, #1792]
	str r10, [r3, #1796]
	ldr r4, [r3, #1152]
	ldr r5, [r3, #1156]
	ldr r6, [r3, #1416]
	ldr r7, [r3, #1420]
	ldr r8, [r3, #1536]
	ldr r9, [r3, #1540]
	ldr r10, [r3, #1800]
	ldr r12, [r3, #1804]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1152]
	str r5, [r3, #1156]
	str r12, [r3, #1416]
	str r7, [r3, #1420]
	str r8, [r3, #1536]
	str r9, [r3, #1540]
	str r6, [r3, #1800]
	str r10, [r3, #1804]
	ldr r4, [r3, #1160]
	ldr r5, [r3, #1164]
	ldr r6, [r3, #1280]
	ldr r7, [r3, #1284]
	ldr r8, [r3, #1544]
	ldr r9, [r3, #1548]
	ldr r10, [r3, #1920]
	ldr r12, [r3, #1924]
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r6, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, r6
	adc r5, r5, r7
	eor r10, r10, r4
	eor r12, r12, r5
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r12, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr lr, r12, #16
	mul r0, r0, lr
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, lr
	lsl lr, r0, #16
	add r1, r1, lr, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r12
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r12
	adc r9, r9, r10
	eor r6, r6, r8
	eor r7, r7, r9
	lsr lr, r6, #24
	eor lr, lr, r7, lsl #8
	lsr r7, r7, #24
	eor r7, r7, r6, lsl #8
	lsl r0, r4, #16
	lsr r0, r0, #16
	lsl r1, lr, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r6, lr, #16
	mul r0, r0, r6
	add r0, r0, r2, lsr #16
	lsr r2, r4, #16
	mul r1, r2, r1
	mul r2, r2, r6
	lsl r6, r0, #16
	add r1, r1, r6, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r4, lr
	adds r0, r0, r0
	adc r2, r2, r2
	adds r4, r4, r0
	adc r5, r5, r2
	adds r4, r4, lr
	adc r5, r5, r7
	eor r12, r12, r4
	eor r10, r10, r5
	lsr r6, r12, #16
	eor r6, r6, r10, lsl #16
	lsr r10, r10, #16
	eor r10, r10, r12, lsl #16
	lsl r0, r8, #16
	lsr r0, r0, #16
	lsl r1, r6, #16
	lsr r1, r1, #16
	mul r2, r0, r1
	lsr r12, r6, #16
	mul r0, r0, r12
	add r0, r0, r2, lsr #16
	lsr r2, r8, #16
	mul r1, r2, r1
	mul r2, r2, r12
	lsl r12, r0, #16
	add r1, r1, r12, lsr #16
	add r2, r2, r0, lsr #16
	add r2, r2, r1, lsr #16
	mul r0, r8, r6
	adds r0, r0, r0
	adc r2, r2, r2
	adds r8, r8, r0
	adc r9, r9, r2
	adds r8, r8, r6
	adc r9, r9, r10
	eor lr, lr, r8
	eor r7, r7, r9
	lsr r12, r7, #31
	eor r12, r12, lr, lsl #1
	lsl r7, r7, #1
	eor r7, r7, lr, lsr #31
	str r4, [r3, #1160]
	str r5, [r3, #1164]
	str r12, [r3, #1280]
	str r7, [r3, #1284]
	str r8, [r3, #1544]
	str r9, [r3, #1548]
	str r6, [r3, #1920]
	str r10, [r3, #1924]
	ldr r0, [r3, #2088]
	sub r0, r0, #1
	add r3, r3, #16
	str r0, [r3, #2088]
	cmp r0, #0
	bne 22b
	sub r3, r3, #128
	ldr r2, [r3, #2084]
	mov r6, #16
23:
	ldr r4, [r3, #1024]
	ldr r5, [r3, #0]
	eor r4, r4, r5
	str r4, [r2, #0]
	ldr r4, [r3, #1028]
	ldr r5, [r3, #4]
	eor r4, r4, r5
	str r4, [r2, #4]
	ldr r4, [r3, #1032]
	ldr r5, [r3, #8]
	eor r4, r4, r5
	str r4, [r2, #8]
	ldr r4, [r3, #1036]
	ldr r5, [r3, #12]
	eor r4, r4, r5
	str r4, [r2, #12]
	ldr r4, [r3, #1040]
	ldr r5, [r3, #16]
	eor r4, r4, r5
	str r4, [r2, #16]
	ldr r4, [r3, #1044]
	ldr r5, [r3, #20]
	eor r4, r4, r5
	str r4, [r2, #20]
	ldr r4, [r3, #1048]
	ldr r5, [r3, #24]
	eor r4, r4, r5
	str r4, [r2, #24]
	ldr r4, [r3, #1052]
	ldr r5, [r3, #28]
	eor r4, r4, r5
	str r4, [r2, #28]
	ldr r4, [r3, #1056]
	ldr r5, [r3, #32]
	eor r4, r4, r5
	str r4, [r2, #32]
	ldr r4, [r3, #1060]
	ldr r5, [r3, #36]
	eor r4, r4, r5
	str r4, [r2, #36]
	ldr r4, [r3, #1064]
	ldr r5, [r3, #40]
	eor r4, r4, r5
	str r4, [r2, #40]
	ldr r4, [r3, #1068]
	ldr r5, [r3, #44]
	eor r4, r4, r5
	str r4, [r2, #44]
	ldr r4, [r3, #1072]
	ldr r5, [r3, #48]
	eor r4, r4, r5
	str r4, [r2, #48]
	ldr r4, [r3, #1076]
	ldr r5, [r3, #52]
	eor r4, r4, r5
	str r4, [r2, #52]
	ldr r4, [r3, #1080]
	ldr r5, [r3, #56]
	eor r4, r4, r5
	str r4, [r2, #56]
	ldr r4, [r3, #1084]
	ldr r5, [r3, #60]
	eor r4, r4, r5
	str r4, [r2, #60]
	add r2, r2, #64
	add r3, r3, #64
	subs r6, r6, #1
	bne 23b
	sub r3, r3, #1024
	ldr r4, [r3, #2048]
	ldr r5, [r3, #2052]
	ldr r6, [r3, #2056]
	ldr r7, [r3, #2060]
	ldr r8, [r3, #2064]
	ldr r9, [r3, #2068]
	ldr r10, [r3, #2072]
	ldr lr, [r3, #2076]
	bx lr
	.p2align 6
