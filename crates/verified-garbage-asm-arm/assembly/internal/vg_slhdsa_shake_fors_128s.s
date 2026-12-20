// The functions of `src/internal/vg_slhdsa_shake_fors_128s.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_fors_128s:
	str r4, [r0, #1152]
	str r5, [r0, #1156]
	str r6, [r0, #1160]
	str r7, [r0, #1164]
	str r8, [r0, #1168]
	str r9, [r0, #1172]
	str r10, [r0, #1176]
	str r11, [r0, #1180]
	str lr, [r0, #1184]
	mov r4, r0
	mov r8, r1
	mov r5, r2
	add r2, r4, #1472
	add r3, r4, #1728
	mov r12, #7
20:
	ldrb r0, [r2, #0]
	ldrb r1, [r2, #1]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #2]
	orr r0, r0, r1
	lsl r0, r0, #8
	lsr r0, r0, #20
	str r0, [r3, #0]
	ldrb r0, [r2, #1]
	ldrb r1, [r2, #2]
	lsl r0, r0, #16
	orr r0, r0, r1, lsl #8
	ldrb r1, [r2, #3]
	orr r0, r0, r1
	lsl r0, r0, #12
	lsr r0, r0, #20
	str r0, [r3, #4]
	add r2, r2, #3
	add r3, r3, #8
	subs r12, r12, #1
	bne 20b
	mov r7, #0
	mov r11, #0
21:
	add r0, r4, r7, lsl #2
	ldr r6, [r0, #1728]
	mov r0, r8
	mov r12, #0
	mov r1, #13
22:
	str r12, [r0, #0]
	str r12, [r0, #4]
	str r12, [r0, #8]
	str r12, [r0, #12]
	add r0, r0, #16
	subs r1, r1, #1
	bne 22b
	mov r9, #0
23:
	mov r10, #0
24:
	add r0, r11, r9
	add r0, r0, r10
	add r2, r4, #2752
	mov r3, #4
25:
	mov r12, #100663296
	str r12, [r2, #32]
	rev r12, r5
	str r12, [r2, #36]
	mov r12, #0
	str r12, [r2, #40]
	rev r12, r0
	str r12, [r2, #44]
	ldr r12, [r4, #1344]
	str r12, [r2, #48]
	ldr r12, [r4, #1348]
	str r12, [r2, #52]
	ldr r12, [r4, #1352]
	str r12, [r2, #56]
	ldr r12, [r4, #1356]
	str r12, [r2, #60]
	add r0, r0, #1
	add r2, r2, #128
	subs r3, r3, #1
	bne 25b
	add r0, r4, #2752
	mov r1, #128
	mov r2, #64
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	add r1, r9, r10
	add lr, r4, #2752
	mov r0, #4
26:
	eor r2, r1, r6
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [lr, #48]
	and r3, r3, r2
	ldr r12, [r8, #0]
	eor r12, r12, r3
	str r12, [r8, #0]
	ldr r3, [lr, #52]
	and r3, r3, r2
	ldr r12, [r8, #4]
	eor r12, r12, r3
	str r12, [r8, #4]
	ldr r3, [lr, #56]
	and r3, r3, r2
	ldr r12, [r8, #8]
	eor r12, r12, r3
	str r12, [r8, #8]
	ldr r3, [lr, #60]
	and r3, r3, r2
	ldr r12, [r8, #12]
	eor r12, r12, r3
	str r12, [r8, #12]
	mov r12, #50331648
	str r12, [lr, #32]
	add r1, r1, #1
	add lr, lr, #128
	subs r0, r0, #1
	bne 26b
	add r0, r4, #2752
	mov r1, #128
	mov r2, #64
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	mov r0, r10
	lsl r0, r0, #4
	add r0, r0, r4
	add r0, r0, #12096
	add r1, r4, #2800
	mov r2, #4
27:
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	add r0, r0, #16
	add r1, r1, #128
	subs r2, r2, #1
	bne 27b
	add r10, r10, #4
	subs r1, r10, #512
	bne 24b
	add r3, r8, #16
	add r0, r11, r9
	str r9, [r4, #1256]
	str r0, [r4, #1260]
	mov r12, #3
	str r12, [r4, #1264]
	str r5, [r4, #1268]
	str r6, [r4, #1272]
	mov r0, r4
	mov r1, #512
	mov r2, #0
	bl {vg_slhdsa_shake_levels_n16}
	lsr r0, r9, #9
	lsl r0, r0, #4
	add r0, r0, r4
	movw r1, #28736
	add r0, r0, r1
	add r1, r4, #12096
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	add r9, r9, #512
	subs r0, r9, #4096
	bne 23b
	movw r0, #28736
	add r0, r4, r0
	add r1, r4, #12096
	mov r3, #32
28:
	ldr r12, [r0, #0]
	str r12, [r1, #0]
	add r0, r0, #4
	add r1, r1, #4
	subs r3, r3, #1
	bne 28b
	mov r3, r8
	add r3, r3, #160
	mov r12, #0
	str r12, [r4, #1256]
	str r11, [r4, #1260]
	mov r12, #3
	str r12, [r4, #1264]
	str r5, [r4, #1268]
	str r6, [r4, #1272]
	mov r0, r4
	mov r1, #8
	mov r2, #9
	bl {vg_slhdsa_shake_levels_n16}
	mov r0, r7
	lsl r0, r0, #4
	add r0, r0, r4
	add r0, r0, #3312
	add r1, r4, #12096
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	add r8, r8, #208
	add r11, r11, #4096
	add r7, r7, #1
	cmp r7, #14
	bne 21b
	add r1, r4, #3264
	mov r12, #67108864
	str r12, [r1, #32]
	rev r12, r5
	str r12, [r1, #36]
	mov r12, #0
	str r12, [r1, #40]
	mov r12, #0
	str r12, [r1, #44]
	add r0, r4, #3264
	mov r1, #2208
	mov r2, #272
	mov r3, #1
	bl {vg_slhdsa_shake_thash4_n16}
	add r0, r4, #3312
	ldr r12, [r0, #0]
	str r12, [r4, #1664]
	ldr r12, [r0, #4]
	str r12, [r4, #1668]
	ldr r12, [r0, #8]
	str r12, [r4, #1672]
	ldr r12, [r0, #12]
	str r12, [r4, #1676]
	ldr r5, [r4, #1156]
	ldr r6, [r4, #1160]
	ldr r7, [r4, #1164]
	ldr r8, [r4, #1168]
	ldr r9, [r4, #1172]
	ldr r10, [r4, #1176]
	ldr r11, [r4, #1180]
	ldr lr, [r4, #1184]
	ldr r4, [r4, #1152]
	bx lr
	.p2align 6
