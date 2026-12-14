// The functions of `src/internal/vg_ed448_scalar_reduce.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed448_scalar_reduce:
	str r4, [r2, #0]
	str r5, [r2, #4]
	str r6, [r2, #8]
	str r7, [r2, #12]
	str r8, [r2, #16]
	str r9, [r2, #20]
	str r10, [r2, #24]
	str r11, [r2, #28]
	str r0, [r2, #32]
	mov r0, r2
	mov r7, r1
	movw r6, #65535
	mov r8, lr
	mov r3, #0
	str r3, [r0, #192]
	str r3, [r0, #196]
	str r3, [r0, #200]
	str r3, [r0, #204]
	str r3, [r0, #208]
	str r3, [r0, #212]
	str r3, [r0, #216]
	str r3, [r0, #220]
	str r3, [r0, #224]
	str r3, [r0, #228]
	str r3, [r0, #232]
	str r3, [r0, #236]
	str r3, [r0, #240]
	str r3, [r0, #244]
	str r3, [r0, #248]
	str r3, [r0, #252]
	str r3, [r0, #256]
	str r3, [r0, #260]
	str r3, [r0, #264]
	str r3, [r0, #268]
	str r3, [r0, #272]
	str r3, [r0, #276]
	str r3, [r0, #280]
	str r3, [r0, #284]
	str r3, [r0, #288]
	str r3, [r0, #292]
	str r3, [r0, #296]
	str r3, [r0, #300]
	mov r10, #114
20:
	sub r10, r10, #2
	add r2, r7, r10
	ldrb r11, [r2, #0]
	ldrb r3, [r2, #1]
	add r11, r11, r3, lsl #8
	bl {vg_ed448_scalar_step}
	cmp r10, #0
	bne 20b
	mov lr, r8
	ldr r12, [r0, #32]
	ldr r3, [r0, #192]
	strb r3, [r12, #0]
	lsr r3, r3, #8
	strb r3, [r12, #1]
	ldr r3, [r0, #196]
	strb r3, [r12, #2]
	lsr r3, r3, #8
	strb r3, [r12, #3]
	ldr r3, [r0, #200]
	strb r3, [r12, #4]
	lsr r3, r3, #8
	strb r3, [r12, #5]
	ldr r3, [r0, #204]
	strb r3, [r12, #6]
	lsr r3, r3, #8
	strb r3, [r12, #7]
	ldr r3, [r0, #208]
	strb r3, [r12, #8]
	lsr r3, r3, #8
	strb r3, [r12, #9]
	ldr r3, [r0, #212]
	strb r3, [r12, #10]
	lsr r3, r3, #8
	strb r3, [r12, #11]
	ldr r3, [r0, #216]
	strb r3, [r12, #12]
	lsr r3, r3, #8
	strb r3, [r12, #13]
	ldr r3, [r0, #220]
	strb r3, [r12, #14]
	lsr r3, r3, #8
	strb r3, [r12, #15]
	ldr r3, [r0, #224]
	strb r3, [r12, #16]
	lsr r3, r3, #8
	strb r3, [r12, #17]
	ldr r3, [r0, #228]
	strb r3, [r12, #18]
	lsr r3, r3, #8
	strb r3, [r12, #19]
	ldr r3, [r0, #232]
	strb r3, [r12, #20]
	lsr r3, r3, #8
	strb r3, [r12, #21]
	ldr r3, [r0, #236]
	strb r3, [r12, #22]
	lsr r3, r3, #8
	strb r3, [r12, #23]
	ldr r3, [r0, #240]
	strb r3, [r12, #24]
	lsr r3, r3, #8
	strb r3, [r12, #25]
	ldr r3, [r0, #244]
	strb r3, [r12, #26]
	lsr r3, r3, #8
	strb r3, [r12, #27]
	ldr r3, [r0, #248]
	strb r3, [r12, #28]
	lsr r3, r3, #8
	strb r3, [r12, #29]
	ldr r3, [r0, #252]
	strb r3, [r12, #30]
	lsr r3, r3, #8
	strb r3, [r12, #31]
	ldr r3, [r0, #256]
	strb r3, [r12, #32]
	lsr r3, r3, #8
	strb r3, [r12, #33]
	ldr r3, [r0, #260]
	strb r3, [r12, #34]
	lsr r3, r3, #8
	strb r3, [r12, #35]
	ldr r3, [r0, #264]
	strb r3, [r12, #36]
	lsr r3, r3, #8
	strb r3, [r12, #37]
	ldr r3, [r0, #268]
	strb r3, [r12, #38]
	lsr r3, r3, #8
	strb r3, [r12, #39]
	ldr r3, [r0, #272]
	strb r3, [r12, #40]
	lsr r3, r3, #8
	strb r3, [r12, #41]
	ldr r3, [r0, #276]
	strb r3, [r12, #42]
	lsr r3, r3, #8
	strb r3, [r12, #43]
	ldr r3, [r0, #280]
	strb r3, [r12, #44]
	lsr r3, r3, #8
	strb r3, [r12, #45]
	ldr r3, [r0, #284]
	strb r3, [r12, #46]
	lsr r3, r3, #8
	strb r3, [r12, #47]
	ldr r3, [r0, #288]
	strb r3, [r12, #48]
	lsr r3, r3, #8
	strb r3, [r12, #49]
	ldr r3, [r0, #292]
	strb r3, [r12, #50]
	lsr r3, r3, #8
	strb r3, [r12, #51]
	ldr r3, [r0, #296]
	strb r3, [r12, #52]
	lsr r3, r3, #8
	strb r3, [r12, #53]
	ldr r3, [r0, #300]
	strb r3, [r12, #54]
	lsr r3, r3, #8
	strb r3, [r12, #55]
	mov r3, #0
	strb r3, [r12, #56]
	ldr r4, [r0, #0]
	ldr r5, [r0, #4]
	ldr r6, [r0, #8]
	ldr r7, [r0, #12]
	ldr r8, [r0, #16]
	ldr r9, [r0, #20]
	ldr r10, [r0, #24]
	ldr r11, [r0, #28]
	bx lr
	.p2align 6
