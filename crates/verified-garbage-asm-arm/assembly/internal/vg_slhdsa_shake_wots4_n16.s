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
	mov r0, r5
	add r1, r4, #3264
	add r2, r4, #2752
	mov r3, #4
20:
	rev r12, r0
	str r12, [r2, #36]
	rev r12, r0
	str r12, [r1, #36]
	mov r12, #16777216
	str r12, [r1, #32]
	mov r12, #0
	str r12, [r1, #40]
	mov r12, #0
	str r12, [r1, #44]
	add r0, r0, #1
	add r1, r1, #2208
	add r2, r2, #128
	subs r3, r3, #1
	bne 20b
	mov r6, #0
21:
	add r0, r4, #2752
	mov r1, #4
22:
	mov r12, #83886080
	str r12, [r0, #32]
	rev r12, r6
	str r12, [r0, #40]
	mov r12, #0
	str r12, [r0, #44]
	ldr r12, [r4, #1344]
	str r12, [r0, #48]
	ldr r12, [r4, #1348]
	str r12, [r0, #52]
	ldr r12, [r4, #1352]
	str r12, [r0, #56]
	ldr r12, [r4, #1356]
	str r12, [r0, #60]
	add r0, r0, #128
	subs r1, r1, #1
	bne 22b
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
23:
	add r12, r4, r6
	ldrb r12, [r12, #1536]
	eor r0, r7, r12
	mov r1, r6
	lsl r1, r1, #4
	add r1, r1, r9
	add lr, r4, #2800
	mov r2, #21
24:
	add r2, r2, r5
	sub r2, r2, #21
	eor r2, r2, r8
	orr r2, r2, r0
	sub r2, r2, #1
	lsr r2, r2, #31
	sub r2, r2, #1
	mvn r2, r2
	ldr r3, [r1, #0]
	ldr r12, [lr, #0]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #0]
	ldr r3, [r1, #4]
	ldr r12, [lr, #4]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #4]
	ldr r3, [r1, #8]
	ldr r12, [lr, #8]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #8]
	ldr r3, [r1, #12]
	ldr r12, [lr, #12]
	eor r12, r12, r3
	and r12, r12, r2
	eor r3, r3, r12
	str r3, [r1, #12]
	add lr, lr, #128
	sub r2, lr, r4
	lsr r2, r2, #7
	cmp r2, #25
	bne 24b
	cmp r7, #15
	bne 25f
	b 26f
25:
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
26:
	add r7, r7, #1
	cmp r7, #16
	bne 23b
	mov r0, r6
	lsl r0, r0, #4
	add r0, r0, r4
	add r1, r0, #3312
	add r2, r4, #2800
	mov r3, #4
27:
	ldr r12, [r2, #0]
	str r12, [r1, #0]
	ldr r12, [r2, #4]
	str r12, [r1, #4]
	ldr r12, [r2, #8]
	str r12, [r1, #8]
	ldr r12, [r2, #12]
	str r12, [r1, #12]
	add r1, r1, #2208
	add r2, r2, #128
	subs r3, r3, #1
	bne 27b
	add r6, r6, #1
	cmp r6, #35
	bne 21b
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
	mov r2, #4
28:
	ldr r12, [r1, #0]
	str r12, [r0, #0]
	ldr r12, [r1, #4]
	str r12, [r0, #4]
	ldr r12, [r1, #8]
	str r12, [r0, #8]
	ldr r12, [r1, #12]
	str r12, [r0, #12]
	add r0, r0, #16
	add r1, r1, #2208
	subs r2, r2, #1
	bne 28b
	ldr r5, [r4, #1028]
	ldr r6, [r4, #1032]
	ldr r7, [r4, #1036]
	ldr r8, [r4, #1040]
	ldr r9, [r4, #1044]
	ldr lr, [r4, #1048]
	ldr r4, [r4, #1024]
	bx lr
	.p2align 6
