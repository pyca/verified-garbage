// The functions of `src/internal/vg_sha512_finalize_scratch.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha512_finalize_scratch:
	ldr r12, [sp, #4]
	str r4, [r12, #224]
	str r5, [r12, #228]
	str r6, [r12, #232]
	str r7, [r12, #236]
	str r8, [r12, #240]
	str r9, [r12, #244]
	str r10, [r12, #248]
	str r11, [r12, #252]
	str lr, [r12, #256]
	mov r4, r2
	mov r5, r3
	mov r3, r12
	ldr r6, [sp, #0]
	and r7, r4, #127
	mov r12, #128
	add r1, r0, r7
	strb r12, [r1, #64]
	add r7, r7, #1
	add r8, r7, #15
	lsr r8, r8, #7
20:
	mov r9, #128
	cmp r8, #0
	beq 21f
	b 22f
21:
	mov r9, #112
22:
	mov r12, #0
	subs r9, r9, r7
	beq 23f
24:
	add r1, r0, r7
	strb r12, [r1, #64]
	add r7, r7, #1
	subs r9, r9, #1
	bne 24b
23:
	cmp r8, #0
	beq 25f
	b 26f
25:
	mov r9, #0
	str r9, [r0, #176]
	lsr r9, r5, #29
	rev r9, r9
	str r9, [r0, #180]
	lsl r9, r5, #3
	orr r9, r9, r4, lsr #29
	rev r9, r9
	str r9, [r0, #184]
	lsl r9, r4, #3
	rev r9, r9
	str r9, [r0, #188]
26:
	add r1, r0, #64
	mov r2, #1
	bl {vg_sha512_compress}
	mov r7, #0
	subs r8, r8, #1
	beq 20b
	ldr r9, [r0, #0]
	ldr r10, [r0, #4]
	rev r10, r10
	rev r9, r9
	str r10, [r6, #0]
	str r9, [r6, #4]
	ldr r9, [r0, #8]
	ldr r10, [r0, #12]
	rev r10, r10
	rev r9, r9
	str r10, [r6, #8]
	str r9, [r6, #12]
	ldr r9, [r0, #16]
	ldr r10, [r0, #20]
	rev r10, r10
	rev r9, r9
	str r10, [r6, #16]
	str r9, [r6, #20]
	ldr r9, [r0, #24]
	ldr r10, [r0, #28]
	rev r10, r10
	rev r9, r9
	str r10, [r6, #24]
	str r9, [r6, #28]
	ldr r9, [r0, #32]
	ldr r10, [r0, #36]
	rev r10, r10
	rev r9, r9
	str r10, [r6, #32]
	str r9, [r6, #36]
	ldr r9, [r0, #40]
	ldr r10, [r0, #44]
	rev r10, r10
	rev r9, r9
	str r10, [r6, #40]
	str r9, [r6, #44]
	ldr r9, [r0, #48]
	ldr r10, [r0, #52]
	rev r10, r10
	rev r9, r9
	str r10, [r6, #48]
	str r9, [r6, #52]
	ldr r9, [r0, #56]
	ldr r10, [r0, #60]
	rev r10, r10
	rev r9, r9
	str r10, [r6, #56]
	str r9, [r6, #60]
	ldr r4, [r3, #224]
	ldr r5, [r3, #228]
	ldr r6, [r3, #232]
	ldr r7, [r3, #236]
	ldr r8, [r3, #240]
	ldr r9, [r3, #244]
	ldr r10, [r3, #248]
	ldr r11, [r3, #252]
	ldr lr, [r3, #256]
	bx lr
	.p2align 5
