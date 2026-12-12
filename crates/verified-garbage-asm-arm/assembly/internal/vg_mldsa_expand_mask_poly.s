// The functions of `src/internal/vg_mldsa_expand_mask_poly.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_expand_mask_poly:
	str r4, [r3, #2012]
	str r5, [r3, #2016]
	str r6, [r3, #2020]
	str r7, [r3, #2024]
	str r8, [r3, #2028]
	str r9, [r3, #2032]
	str r10, [r3, #2036]
	str r11, [r3, #2040]
	str lr, [r3, #2044]
	mov r5, r2
	mov r6, r3
	mov r7, r1
	mov r8, r0
	mov r9, #66
	mov r12, #0
	str r12, [r6, #0]
	str r12, [r6, #4]
	str r12, [r6, #8]
	str r12, [r6, #12]
	str r12, [r6, #16]
	str r12, [r6, #20]
	str r12, [r6, #24]
	str r12, [r6, #28]
	str r12, [r6, #32]
	str r12, [r6, #36]
	str r12, [r6, #40]
	str r12, [r6, #44]
	str r12, [r6, #48]
	str r12, [r6, #52]
	str r12, [r6, #56]
	str r12, [r6, #60]
	str r12, [r6, #64]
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
	str r12, [r6, #112]
	str r12, [r6, #116]
	str r12, [r6, #120]
	str r12, [r6, #124]
	str r12, [r6, #128]
	str r12, [r6, #132]
	str r12, [r6, #136]
	str r12, [r6, #140]
	str r12, [r6, #144]
	str r12, [r6, #148]
	str r12, [r6, #152]
	str r12, [r6, #156]
	str r12, [r6, #160]
	str r12, [r6, #164]
	str r12, [r6, #168]
	str r12, [r6, #172]
	str r12, [r6, #176]
	str r12, [r6, #180]
	str r12, [r6, #184]
	str r12, [r6, #188]
	str r12, [r6, #192]
	str r12, [r6, #196]
	mov r0, r6
	mov r1, #136
	mov r2, #0
	mov r3, r8
	mov r12, r9
	add lr, r6, #200
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	mov r0, r6
	mov r1, #136
	mov r3, #31
	add lr, r6, #200
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	mov r0, r6
	mov r1, #136
	mov r2, #0
	add r3, r6, #840
	mov r12, #640
	add lr, r6, #200
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	cmp r7, #131072
	beq 20f
	add r0, r6, #840
	mov r1, r5
	mov r2, #128
22:
	mov r3, #0
	ldrb r12, [r0, #0]
	add r3, r3, r12
	ldrb r12, [r0, #1]
	add r3, r3, r12, lsl #8
	ldrb r12, [r0, #2]
	add r3, r3, r12, lsl #16
	lsl r12, r3, #12
	lsr r12, r12, #12
	lsr r3, r3, #20
	mov r4, #524288
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #0]
	ldrb r12, [r0, #3]
	add r3, r3, r12, lsl #4
	ldrb r12, [r0, #4]
	add r3, r3, r12, lsl #12
	lsl r12, r3, #12
	lsr r12, r12, #12
	lsr r3, r3, #20
	mov r4, #524288
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #4]
	add r0, r0, #5
	add r1, r1, #8
	subs r2, r2, #1
	bne 22b
	b 21f
20:
	add r0, r6, #840
	mov r1, r5
	mov r2, #64
23:
	mov r3, #0
	ldrb r12, [r0, #0]
	add r3, r3, r12
	ldrb r12, [r0, #1]
	add r3, r3, r12, lsl #8
	ldrb r12, [r0, #2]
	add r3, r3, r12, lsl #16
	lsl r12, r3, #14
	lsr r12, r12, #14
	lsr r3, r3, #18
	mov r4, #131072
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #0]
	ldrb r12, [r0, #3]
	add r3, r3, r12, lsl #6
	ldrb r12, [r0, #4]
	add r3, r3, r12, lsl #14
	lsl r12, r3, #14
	lsr r12, r12, #14
	lsr r3, r3, #18
	mov r4, #131072
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #4]
	ldrb r12, [r0, #5]
	add r3, r3, r12, lsl #4
	ldrb r12, [r0, #6]
	add r3, r3, r12, lsl #12
	lsl r12, r3, #14
	lsr r12, r12, #14
	lsr r3, r3, #18
	mov r4, #131072
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #8]
	ldrb r12, [r0, #7]
	add r3, r3, r12, lsl #2
	ldrb r12, [r0, #8]
	add r3, r3, r12, lsl #10
	lsl r12, r3, #14
	lsr r12, r12, #14
	lsr r3, r3, #18
	mov r4, #131072
	sub r4, r4, r12
	lsr r12, r4, #31
	add r4, r4, r12
	add r4, r4, r12, lsl #23
	sub r4, r4, r12, lsl #13
	str r4, [r1, #12]
	add r0, r0, #9
	add r1, r1, #16
	subs r2, r2, #1
	bne 23b
21:
	mov r3, r6
	ldr r4, [r3, #2012]
	ldr r5, [r3, #2016]
	ldr r6, [r3, #2020]
	ldr r7, [r3, #2024]
	ldr r8, [r3, #2028]
	ldr r9, [r3, #2032]
	ldr r10, [r3, #2036]
	ldr r11, [r3, #2040]
	ldr lr, [r3, #2044]
	bx lr
	.p2align 5
