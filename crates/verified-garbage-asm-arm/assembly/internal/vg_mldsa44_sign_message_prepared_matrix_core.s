// The functions of `src/internal/vg_mldsa44_sign_message_prepared_matrix_core.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa44_sign_message_prepared_matrix_core:
	ldr r12, [sp, #0]
	lsr r12, r12, #8
	cmp r12, #0
	bne 20f
	ldr r12, [sp, #12]
	str r7, [r12, #0]
	movw r7, #63488
	movt r7, #0
	add r7, r12, r7
	ldr r12, [r12, #0]
	str r12, [r7, #904]
	str lr, [r7, #908]
	str r0, [r7, #912]
	str r1, [r7, #916]
	str r2, [r7, #920]
	str r3, [r7, #924]
	ldr r0, [sp, #0]
	ldr r1, [sp, #4]
	ldr r2, [sp, #8]
	ldr r3, [sp, #12]
	str r0, [r7, #928]
	str r1, [r7, #932]
	str r2, [r7, #936]
	str r3, [r7, #940]
	mov r12, #0
	strb r12, [r7, #944]
	strb r0, [r7, #945]
	mov r12, #0
	str r12, [r7, #0]
	str r12, [r7, #4]
	str r12, [r7, #8]
	str r12, [r7, #12]
	str r12, [r7, #16]
	str r12, [r7, #20]
	str r12, [r7, #24]
	str r12, [r7, #28]
	str r12, [r7, #32]
	str r12, [r7, #36]
	str r12, [r7, #40]
	str r12, [r7, #44]
	str r12, [r7, #48]
	str r12, [r7, #52]
	str r12, [r7, #56]
	str r12, [r7, #60]
	str r12, [r7, #64]
	str r12, [r7, #68]
	str r12, [r7, #72]
	str r12, [r7, #76]
	str r12, [r7, #80]
	str r12, [r7, #84]
	str r12, [r7, #88]
	str r12, [r7, #92]
	str r12, [r7, #96]
	str r12, [r7, #100]
	str r12, [r7, #104]
	str r12, [r7, #108]
	str r12, [r7, #112]
	str r12, [r7, #116]
	str r12, [r7, #120]
	str r12, [r7, #124]
	str r12, [r7, #128]
	str r12, [r7, #132]
	str r12, [r7, #136]
	str r12, [r7, #140]
	str r12, [r7, #144]
	str r12, [r7, #148]
	str r12, [r7, #152]
	str r12, [r7, #156]
	str r12, [r7, #160]
	str r12, [r7, #164]
	str r12, [r7, #168]
	str r12, [r7, #172]
	str r12, [r7, #176]
	str r12, [r7, #180]
	str r12, [r7, #184]
	str r12, [r7, #188]
	str r12, [r7, #192]
	str r12, [r7, #196]
	movw r2, #0
	movw r0, #0
	add r0, r7, r0
	movw r1, #136
	ldr r3, [r7, #912]
	add r3, r3, #64
	movw r12, #64
	movw lr, #200
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	movw r2, #64
	movw r0, #0
	add r0, r7, r0
	movw r1, #136
	movw r3, #944
	add r3, r7, r3
	movw r12, #2
	movw lr, #200
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	movw r2, #66
	movw r0, #0
	add r0, r7, r0
	movw r1, #136
	ldr r3, [r7, #924]
	ldr r12, [r7, #928]
	movw lr, #200
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	movw r0, #0
	add r0, r7, r0
	movw r1, #136
	ldr r3, [r7, #916]
	ldr r12, [r7, #920]
	movw lr, #200
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_absorb_scratch}
	ldr r12, [sp], #8
	mov r2, r0
	movw r0, #0
	add r0, r7, r0
	movw r1, #136
	movw r3, #31
	movw lr, #200
	add lr, r7, lr
	push {lr}
	bl {vg_keccak_pad_scratch}
	ldr r12, [sp], #4
	movw r0, #0
	add r0, r7, r0
	movw r1, #136
	movw r2, #0
	movw r3, #840
	add r3, r7, r3
	movw r12, #64
	movw lr, #200
	add lr, r7, lr
	push {r12, lr}
	bl {vg_keccak_squeeze_scratch}
	ldr r12, [sp], #8
	ldr r0, [r7, #912]
	movw r1, #840
	add r1, r7, r1
	ldr r2, [r7, #932]
	ldr r3, [r7, #936]
	ldr r12, [r7, #940]
	push {r12, lr}
	bl {vg_mldsa44_sign_prepared_matrix_entry}
	ldr r12, [sp], #8
	ldr lr, [r7, #908]
	ldr r7, [r7, #904]
	b 21f
20:
	mov r0, #2
21:
	bx lr
	.p2align 6
