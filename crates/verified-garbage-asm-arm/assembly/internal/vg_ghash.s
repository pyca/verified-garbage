// The functions of `src/internal/vg_ghash.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ghash:
	ldr r12, [sp, #0]
	str r4, [r12, #200]
	str r5, [r12, #204]
	str r6, [r12, #208]
	str r7, [r12, #212]
	str r8, [r12, #216]
	str r9, [r12, #220]
	str r10, [r12, #224]
	str lr, [r12, #228]
	str r1, [r12, #232]
	str r2, [r12, #236]
	str r3, [r12, #240]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	rev r4, r4
	rev r5, r5
	rev r6, r6
	rev r7, r7
	lsr r8, r4, #31
	lsl r4, r4, #1
	eor r4, r4, r5, lsr #31
	lsl r5, r5, #1
	eor r5, r5, r6, lsr #31
	lsl r6, r6, #1
	eor r6, r6, r7, lsr #31
	lsl r7, r7, #1
	eor r7, r7, r8
	eor r4, r4, r8, lsl #31
	eor r4, r4, r8, lsl #30
	eor r4, r4, r8, lsl #25
	lsl r9, r7, #16
	lsr r9, r9, #16
	str r9, [r12, #0]
	lsr r10, r7, #16
	str r10, [r12, #4]
	eor r9, r9, r10
	str r9, [r12, #8]
	lsl r9, r6, #16
	lsr r9, r9, #16
	str r9, [r12, #12]
	lsr r10, r6, #16
	str r10, [r12, #16]
	eor r9, r9, r10
	str r9, [r12, #20]
	eor r8, r7, r6
	lsl r9, r8, #16
	lsr r9, r9, #16
	str r9, [r12, #24]
	lsr r10, r8, #16
	str r10, [r12, #28]
	eor r9, r9, r10
	str r9, [r12, #32]
	lsl r9, r5, #16
	lsr r9, r9, #16
	str r9, [r12, #36]
	lsr r10, r5, #16
	str r10, [r12, #40]
	eor r9, r9, r10
	str r9, [r12, #44]
	lsl r9, r4, #16
	lsr r9, r9, #16
	str r9, [r12, #48]
	lsr r10, r4, #16
	str r10, [r12, #52]
	eor r9, r9, r10
	str r9, [r12, #56]
	eor r8, r5, r4
	lsl r9, r8, #16
	lsr r9, r9, #16
	str r9, [r12, #60]
	lsr r10, r8, #16
	str r10, [r12, #64]
	eor r9, r9, r10
	str r9, [r12, #68]
	eor r7, r7, r5
	lsl r9, r7, #16
	lsr r9, r9, #16
	str r9, [r12, #72]
	lsr r10, r7, #16
	str r10, [r12, #76]
	eor r9, r9, r10
	str r9, [r12, #80]
	eor r6, r6, r4
	lsl r9, r6, #16
	lsr r9, r9, #16
	str r9, [r12, #84]
	lsr r10, r6, #16
	str r10, [r12, #88]
	eor r9, r9, r10
	str r9, [r12, #92]
	eor r8, r7, r6
	lsl r9, r8, #16
	lsr r9, r9, #16
	str r9, [r12, #96]
	lsr r10, r8, #16
	str r10, [r12, #100]
	eor r9, r9, r10
	str r9, [r12, #104]
	ldr r4, [r1, #0]
	ldr r5, [r1, #4]
	ldr r6, [r1, #8]
	ldr r7, [r1, #12]
	rev r4, r4
	rev r5, r5
	rev r6, r6
	rev r7, r7
	mov r2, r4
	mov r10, r5
	mov lr, r6
	mov r0, r7
	movw r1, #37449
	movt r1, #18724
	movw r3, #18724
	movt r3, #9362
	ldr r4, [r12, #240]
	cmp r4, #0
	beq 20f
21:
	ldr r8, [r12, #236]
	ldr r4, [r8, #0]
	ldr r5, [r8, #4]
	ldr r6, [r8, #8]
	ldr r7, [r8, #12]
	add r8, r8, #16
	str r8, [r12, #236]
	rev r4, r4
	rev r5, r5
	rev r6, r6
	rev r7, r7
	eor r4, r4, r2
	eor r5, r5, r10
	eor r6, r6, lr
	eor r7, r7, r0
	str r4, [r12, #124]
	str r5, [r12, #120]
	str r6, [r12, #112]
	str r7, [r12, #108]
	eor r8, r7, r6
	str r8, [r12, #116]
	eor r8, r5, r4
	str r8, [r12, #128]
	eor r8, r7, r5
	str r8, [r12, #132]
	eor r9, r6, r4
	str r9, [r12, #136]
	eor r8, r8, r9
	str r8, [r12, #140]
	ldr lr, [r12, #108]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #0]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #8]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #4]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	str r4, [r12, #144]
	str r5, [r12, #148]
	ldr lr, [r12, #112]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #12]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #20]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #16]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	str r4, [r12, #152]
	str r5, [r12, #156]
	ldr lr, [r12, #116]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #24]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #32]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #28]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	ldr r6, [r12, #144]
	ldr r7, [r12, #148]
	ldr r8, [r12, #152]
	ldr r9, [r12, #156]
	eor r4, r4, r6
	eor r4, r4, r8
	eor r5, r5, r7
	eor r5, r5, r9
	eor r7, r7, r4
	eor r8, r8, r5
	str r7, [r12, #148]
	str r8, [r12, #152]
	ldr lr, [r12, #120]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #36]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #44]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #40]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	str r4, [r12, #160]
	str r5, [r12, #164]
	ldr lr, [r12, #124]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #48]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #56]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #52]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	str r4, [r12, #168]
	str r5, [r12, #172]
	ldr lr, [r12, #128]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #60]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #68]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #64]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	ldr r6, [r12, #160]
	ldr r7, [r12, #164]
	ldr r8, [r12, #168]
	ldr r9, [r12, #172]
	eor r4, r4, r6
	eor r4, r4, r8
	eor r5, r5, r7
	eor r5, r5, r9
	eor r7, r7, r4
	eor r8, r8, r5
	str r7, [r12, #164]
	str r8, [r12, #168]
	ldr lr, [r12, #132]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #72]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #80]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #76]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	str r4, [r12, #176]
	str r5, [r12, #180]
	ldr lr, [r12, #136]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #84]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #92]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #88]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	str r4, [r12, #184]
	str r5, [r12, #188]
	ldr lr, [r12, #140]
	lsl r2, lr, #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #96]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	str r0, [r12, #192]
	eor r2, lr, lr, lsl #16
	and r4, r1, r2, lsr #16
	and r5, r1, r2, lsr #17
	and r6, r3, r2, lsr #16
	ldr r2, [r12, #104]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul r0, r4, r7
	mul r2, r5, r9
	eor r0, r0, r2, lsl #1
	mul r2, r6, r8
	eor r0, r0, r2
	and r0, r0, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor r0, r0, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor r0, r0, r10
	and r4, r1, lr, lsr #16
	and r5, r1, lr, lsr #17
	and r6, r3, lr, lsr #16
	ldr r2, [r12, #100]
	and r7, r2, r1
	and r8, r2, r1, lsl #1
	and r9, r2, r3
	mul lr, r4, r7
	mul r2, r5, r9
	eor lr, lr, r2, lsl #1
	mul r2, r6, r8
	eor lr, lr, r2
	and lr, lr, r1
	mul r10, r4, r8
	mul r2, r5, r7
	eor r10, r10, r2, lsl #1
	mul r2, r6, r9
	eor r10, r10, r2
	and r10, r10, r1, lsl #1
	eor lr, lr, r10
	mul r10, r4, r9
	mul r2, r5, r8
	eor r10, r10, r2, lsl #1
	mul r2, r6, r7
	eor r10, r10, r2
	and r10, r10, r3
	eor lr, lr, r10
	ldr r4, [r12, #192]
	eor r0, r0, r4
	eor r0, r0, lr
	eor r4, r4, r0, lsl #16
	eor r5, lr, r0, lsr #16
	ldr r6, [r12, #176]
	ldr r7, [r12, #180]
	ldr r8, [r12, #184]
	ldr r9, [r12, #188]
	eor r4, r4, r6
	eor r4, r4, r8
	eor r5, r5, r7
	eor r5, r5, r9
	eor r7, r7, r4
	eor r8, r8, r5
	ldr r4, [r12, #144]
	ldr r5, [r12, #148]
	ldr r10, [r12, #152]
	ldr r2, [r12, #156]
	ldr r0, [r12, #160]
	ldr lr, [r12, #164]
	eor r6, r6, r4
	eor r6, r6, r0
	eor r6, r6, r10
	eor r7, r7, r5
	eor r7, r7, lr
	eor r7, r7, r2
	eor r7, r7, r4, lsl #31
	eor r7, r7, r4, lsl #30
	eor r7, r7, r4, lsl #25
	eor r8, r8, r10
	ldr r10, [r12, #168]
	eor r8, r8, r10
	eor r0, r0, r8
	eor r0, r0, r4
	eor r0, r0, r4, lsr #1
	eor r0, r0, r4, lsr #2
	eor r0, r0, r4, lsr #7
	eor r0, r0, r5, lsl #31
	eor r0, r0, r5, lsl #30
	eor r0, r0, r5, lsl #25
	eor r9, r9, r2
	ldr r2, [r12, #172]
	eor r9, r9, r2
	eor lr, lr, r9
	eor lr, lr, r5
	eor lr, lr, r5, lsr #1
	eor lr, lr, r5, lsr #2
	eor lr, lr, r5, lsr #7
	eor lr, lr, r6, lsl #31
	eor lr, lr, r6, lsl #30
	eor lr, lr, r6, lsl #25
	eor r10, r10, r6
	eor r10, r10, r6, lsr #1
	eor r10, r10, r6, lsr #2
	eor r10, r10, r6, lsr #7
	eor r10, r10, r7, lsl #31
	eor r10, r10, r7, lsl #30
	eor r10, r10, r7, lsl #25
	eor r2, r2, r7
	eor r2, r2, r7, lsr #1
	eor r2, r2, r7, lsr #2
	eor r2, r2, r7, lsr #7
	ldr r4, [r12, #240]
	sub r4, r4, #1
	str r4, [r12, #240]
	cmp r4, #0
	bne 21b
20:
	rev r3, r0
	rev r0, r2
	rev r2, lr
	rev r1, r10
	ldr r4, [r12, #200]
	ldr r5, [r12, #204]
	ldr r6, [r12, #208]
	ldr r7, [r12, #212]
	ldr r8, [r12, #216]
	ldr r9, [r12, #220]
	ldr r10, [r12, #224]
	ldr lr, [r12, #228]
	ldr r12, [r12, #232]
	str r0, [r12, #0]
	str r1, [r12, #4]
	str r2, [r12, #8]
	str r3, [r12, #12]
	bx lr
	.p2align 6
