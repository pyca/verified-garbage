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
	mov r8, r1
	mov r7, r2
	mov r6, r3
	ldr r10, [r4, #1272]
	ldr r5, [r4, #1256]
	ldr r0, [r4, #1260]
	lsr r0, r0, #1
	str r0, [r4, #1276]
	cmp r7, #0
	beq 20f
	mov r0, r7
21:
	lsr r10, r10, #1
	lsr r5, r5, #1
	ldr r1, [r4, #1276]
	lsr r1, r1, #1
	str r1, [r4, #1276]
	subs r0, r0, #1
	bne 21b
20:
22:
	eor r3, r10, #1
	mov r9, #0
	add r0, r4, #12096
23:
	add r1, r5, r9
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
	add r2, r4, r2, lsl #1
	add r2, r2, #12096
	add lr, r4, #2752
	mov r3, #4
25:
	ldr r12, [r4, #1264]
	rev r12, r12
	str r12, [lr, #32]
	ldr r12, [r4, #1268]
	rev r12, r12
	str r12, [lr, #36]
	rev r12, r0
	str r12, [lr, #40]
	rev r12, r1
	str r12, [lr, #44]
	ldr r12, [r2, #0]
	str r12, [lr, #48]
	ldr r12, [r2, #4]
	str r12, [lr, #52]
	ldr r12, [r2, #8]
	str r12, [lr, #56]
	ldr r12, [r2, #12]
	str r12, [lr, #60]
	ldr r12, [r2, #16]
	str r12, [lr, #64]
	ldr r12, [r2, #20]
	str r12, [lr, #68]
	ldr r12, [r2, #24]
	str r12, [lr, #72]
	ldr r12, [r2, #28]
	str r12, [lr, #76]
	add r1, r1, #1
	add r2, r2, #32
	add lr, lr, #128
	subs r3, r3, #1
	bne 25b
	add r0, r4, #2752
	mov r1, #128
	mov r2, #80
	mov r3, #4
	bl {vg_slhdsa_shake_thash4_n16}
	mov r0, r9
	lsl r0, r0, #4
	add r0, r0, r4
	add r0, r0, #12096
	add r1, r4, #2800
	mov r2, #4
26:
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
	bne 26b
	add r9, r9, #4
	sub r0, r9, r8
	lsr r0, r0, #31
	cmp r0, #0
	bne 24b
	add r6, r6, #16
	add r7, r7, #1
	lsr r10, r10, #1
	lsr r5, r5, #1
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
