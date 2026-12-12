// The functions of `src/internal/vg_pbkdf2_hmac_sha512_iterate.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha512_iterate:
	ldr r12, [sp, #0]
	str r4, [r12, #272]
	str r5, [r12, #276]
	str r6, [r12, #280]
	str r7, [r12, #284]
	str r8, [r12, #288]
	str r9, [r12, #292]
	str r10, [r12, #296]
	str lr, [r12, #300]
	str r11, [r12, #304]
	mov r11, r12
	mov r7, r3
	mov r3, r12
	mov r4, r0
	mov r5, r2
	movw r12, #308
	add r0, r11, r12
	movw r12, #372
	add r6, r11, r12
	ldr r12, [r1, #0]
	str r12, [r6, #0]
	ldr r12, [r1, #4]
	str r12, [r6, #4]
	ldr r12, [r1, #8]
	str r12, [r6, #8]
	ldr r12, [r1, #12]
	str r12, [r6, #12]
	ldr r12, [r1, #16]
	str r12, [r6, #16]
	ldr r12, [r1, #20]
	str r12, [r6, #20]
	ldr r12, [r1, #24]
	str r12, [r6, #24]
	ldr r12, [r1, #28]
	str r12, [r6, #28]
	ldr r12, [r1, #32]
	str r12, [r6, #32]
	ldr r12, [r1, #36]
	str r12, [r6, #36]
	ldr r12, [r1, #40]
	str r12, [r6, #40]
	ldr r12, [r1, #44]
	str r12, [r6, #44]
	ldr r12, [r1, #48]
	str r12, [r6, #48]
	ldr r12, [r1, #52]
	str r12, [r6, #52]
	ldr r12, [r1, #56]
	str r12, [r6, #56]
	ldr r12, [r1, #60]
	str r12, [r6, #60]
	mov r12, #128
	str r12, [r6, #64]
	mov r12, #0
	str r12, [r6, #68]
	str r12, [r6, #72]
	str r12, [r6, #76]
	str r12, [r6, #80]
	str r12, [r6, #84]
	str r12, [r6, #88]
	str r12, [r6, #92]
	str r12, [r6, #96]
	str r12, [r6, #100]
	str r12, [r6, #104]
	str r12, [r6, #108]
	movw r12, #0
	movt r12, #0
	str r12, [r6, #112]
	movw r12, #0
	movt r12, #0
	str r12, [r6, #116]
	movw r12, #0
	movt r12, #0
	str r12, [r6, #120]
	movw r12, #0
	movt r12, #6
	str r12, [r6, #124]
	cmp r5, #0
	beq 20f
21:
	ldr r12, [r4, #0]
	str r12, [r0, #0]
	ldr r12, [r4, #4]
	str r12, [r0, #4]
	ldr r12, [r4, #8]
	str r12, [r0, #8]
	ldr r12, [r4, #12]
	str r12, [r0, #12]
	ldr r12, [r4, #16]
	str r12, [r0, #16]
	ldr r12, [r4, #20]
	str r12, [r0, #20]
	ldr r12, [r4, #24]
	str r12, [r0, #24]
	ldr r12, [r4, #28]
	str r12, [r0, #28]
	ldr r12, [r4, #32]
	str r12, [r0, #32]
	ldr r12, [r4, #36]
	str r12, [r0, #36]
	ldr r12, [r4, #40]
	str r12, [r0, #40]
	ldr r12, [r4, #44]
	str r12, [r0, #44]
	ldr r12, [r4, #48]
	str r12, [r0, #48]
	ldr r12, [r4, #52]
	str r12, [r0, #52]
	ldr r12, [r4, #56]
	str r12, [r0, #56]
	ldr r12, [r4, #60]
	str r12, [r0, #60]
	mov r1, r6
	mov r2, #1
	bl {vg_sha512_compress}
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
	ldr r12, [r4, #192]
	str r12, [r0, #0]
	ldr r12, [r4, #196]
	str r12, [r0, #4]
	ldr r12, [r4, #200]
	str r12, [r0, #8]
	ldr r12, [r4, #204]
	str r12, [r0, #12]
	ldr r12, [r4, #208]
	str r12, [r0, #16]
	ldr r12, [r4, #212]
	str r12, [r0, #20]
	ldr r12, [r4, #216]
	str r12, [r0, #24]
	ldr r12, [r4, #220]
	str r12, [r0, #28]
	ldr r12, [r4, #224]
	str r12, [r0, #32]
	ldr r12, [r4, #228]
	str r12, [r0, #36]
	ldr r12, [r4, #232]
	str r12, [r0, #40]
	ldr r12, [r4, #236]
	str r12, [r0, #44]
	ldr r12, [r4, #240]
	str r12, [r0, #48]
	ldr r12, [r4, #244]
	str r12, [r0, #52]
	ldr r12, [r4, #248]
	str r12, [r0, #56]
	ldr r12, [r4, #252]
	str r12, [r0, #60]
	mov r1, r6
	mov r2, #1
	bl {vg_sha512_compress}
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
	ldr r12, [r6, #0]
	ldr r1, [r7, #0]
	eor r12, r12, r1
	str r12, [r7, #0]
	ldr r12, [r6, #4]
	ldr r1, [r7, #4]
	eor r12, r12, r1
	str r12, [r7, #4]
	ldr r12, [r6, #8]
	ldr r1, [r7, #8]
	eor r12, r12, r1
	str r12, [r7, #8]
	ldr r12, [r6, #12]
	ldr r1, [r7, #12]
	eor r12, r12, r1
	str r12, [r7, #12]
	ldr r12, [r6, #16]
	ldr r1, [r7, #16]
	eor r12, r12, r1
	str r12, [r7, #16]
	ldr r12, [r6, #20]
	ldr r1, [r7, #20]
	eor r12, r12, r1
	str r12, [r7, #20]
	ldr r12, [r6, #24]
	ldr r1, [r7, #24]
	eor r12, r12, r1
	str r12, [r7, #24]
	ldr r12, [r6, #28]
	ldr r1, [r7, #28]
	eor r12, r12, r1
	str r12, [r7, #28]
	ldr r12, [r6, #32]
	ldr r1, [r7, #32]
	eor r12, r12, r1
	str r12, [r7, #32]
	ldr r12, [r6, #36]
	ldr r1, [r7, #36]
	eor r12, r12, r1
	str r12, [r7, #36]
	ldr r12, [r6, #40]
	ldr r1, [r7, #40]
	eor r12, r12, r1
	str r12, [r7, #40]
	ldr r12, [r6, #44]
	ldr r1, [r7, #44]
	eor r12, r12, r1
	str r12, [r7, #44]
	ldr r12, [r6, #48]
	ldr r1, [r7, #48]
	eor r12, r12, r1
	str r12, [r7, #48]
	ldr r12, [r6, #52]
	ldr r1, [r7, #52]
	eor r12, r12, r1
	str r12, [r7, #52]
	ldr r12, [r6, #56]
	ldr r1, [r7, #56]
	eor r12, r12, r1
	str r12, [r7, #56]
	ldr r12, [r6, #60]
	ldr r1, [r7, #60]
	eor r12, r12, r1
	str r12, [r7, #60]
	subs r5, r5, #1
	bne 21b
20:
	ldr r4, [r11, #272]
	ldr r5, [r11, #276]
	ldr r6, [r11, #280]
	ldr r7, [r11, #284]
	ldr r8, [r11, #288]
	ldr r9, [r11, #292]
	ldr r10, [r11, #296]
	ldr lr, [r11, #300]
	ldr r11, [r11, #304]
	bx lr
	.p2align 5
