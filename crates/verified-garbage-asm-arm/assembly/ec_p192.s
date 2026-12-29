// The functions of `src/ec_p192.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_p192_public_key:
	push {r11, lr}
	add r11, sp, #0
	mov r12, r2
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	str r0, [r12, #36]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #808]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #812]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #816]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #820]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #824]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #828]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #832]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #836]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #840]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #844]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #848]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #852]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #856]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #860]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #864]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #868]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #872]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #876]
	movw lr, #:lower16:({VG_P192_FRAME_CONSTS}
	movt lr, #:upper16:({VG_P192_FRAME_CONSTS}
2:
	add lr, pc
3:
	mov r9, r12
	mov r10, #17
20:
	sub r10, r10, #1
	ldr r4, [lr, #0]
	ldr r5, [lr, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [lr, #8]
	ldr r5, [lr, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [lr, #16]
	ldr r5, [lr, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	add lr, lr, #24
	add r9, r9, #24
	cmp r10, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1120]
	mov r8, r12
	bl {vg_ec192_bit_tables}
	mov r0, r12
	bl {vg_p192_mul_g}
	mov r0, r12
	bl {vg_p192_inv_mod_p}
	mov r0, r12
	movw r1, #880
	movw r2, #400
	movw r3, #760
	bl {vg_p192_mul_mod_p}
	mov r0, r12
	movw r1, #904
	movw r2, #880
	movw r3, #160
	bl {vg_p192_mul_mod_p}
	mov r0, r12
	movw r1, #976
	movw r2, #424
	movw r3, #760
	bl {vg_p192_mul_mod_p}
	mov r0, r12
	movw r1, #1096
	movw r2, #976
	movw r3, #160
	bl {vg_p192_mul_mod_p}
	mov r0, r12
	bl {vg_ec192_check_range_d}
	ldr r5, [r12, #448]
	ldr r4, [r12, #452]
	orr r5, r5, r4
	ldr r4, [r12, #456]
	orr r5, r5, r4
	ldr r4, [r12, #460]
	orr r5, r5, r4
	ldr r4, [r12, #464]
	orr r5, r5, r4
	ldr r4, [r12, #468]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr lr, [r12, #36]
	ldr r10, [r12, #1120]
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #904]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #908]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #912]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #916]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #920]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #924]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #1096]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #1100]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
	ldr r4, [r12, #1104]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #1108]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
	ldr r4, [r12, #1112]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1116]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6

vg_ec_p192_public_key_umaal:
	push {r11, lr}
	add r11, sp, #0
	mov r12, r2
	str r4, [r12, #0]
	str r5, [r12, #4]
	str r6, [r12, #8]
	str r7, [r12, #12]
	str r8, [r12, #16]
	str r9, [r12, #20]
	str r10, [r12, #24]
	str r11, [r12, #28]
	str lr, [r12, #32]
	str r0, [r12, #36]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #808]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #812]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #816]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #820]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #824]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #828]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #832]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #836]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #840]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #844]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #848]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #852]
	ldr r4, [r1, #20]
	rev r4, r4
	str r4, [r12, #856]
	ldr r4, [r1, #16]
	rev r4, r4
	str r4, [r12, #860]
	ldr r4, [r1, #12]
	rev r4, r4
	str r4, [r12, #864]
	ldr r4, [r1, #8]
	rev r4, r4
	str r4, [r12, #868]
	ldr r4, [r1, #4]
	rev r4, r4
	str r4, [r12, #872]
	ldr r4, [r1, #0]
	rev r4, r4
	str r4, [r12, #876]
	movw lr, #:lower16:({VG_P192_FRAME_CONSTS}
	movt lr, #:upper16:({VG_P192_FRAME_CONSTS}
2:
	add lr, pc
3:
	mov r9, r12
	mov r10, #17
20:
	sub r10, r10, #1
	ldr r4, [lr, #0]
	ldr r5, [lr, #4]
	str r4, [r9, #64]
	str r5, [r9, #68]
	ldr r4, [lr, #8]
	ldr r5, [lr, #12]
	str r4, [r9, #72]
	str r5, [r9, #76]
	ldr r4, [lr, #16]
	ldr r5, [lr, #20]
	str r4, [r9, #80]
	str r5, [r9, #84]
	add lr, lr, #24
	add r9, r9, #24
	cmp r10, #0
	bne 20b
	mov r4, #0
	sub r4, r4, #1
	str r4, [r12, #1120]
	mov r8, r12
	bl {vg_ec192_bit_tables}
	mov r0, r12
	bl {vg_p192_mul_g_umaal}
	mov r0, r12
	bl {vg_p192_inv_mod_p_umaal}
	mov r0, r12
	movw r1, #880
	movw r2, #400
	movw r3, #760
	bl {vg_p192_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #904
	movw r2, #880
	movw r3, #160
	bl {vg_p192_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #976
	movw r2, #424
	movw r3, #760
	bl {vg_p192_mul_mod_p_umaal}
	mov r0, r12
	movw r1, #1096
	movw r2, #976
	movw r3, #160
	bl {vg_p192_mul_mod_p_umaal}
	mov r0, r12
	bl {vg_ec192_check_range_d}
	ldr r5, [r12, #448]
	ldr r4, [r12, #452]
	orr r5, r5, r4
	ldr r4, [r12, #456]
	orr r5, r5, r4
	ldr r4, [r12, #460]
	orr r5, r5, r4
	ldr r4, [r12, #464]
	orr r5, r5, r4
	ldr r4, [r12, #468]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr lr, [r12, #36]
	ldr r10, [r12, #1120]
	mov r4, #4
	and r4, r4, r10
	strb r4, [lr, #0]
	ldr r4, [r12, #904]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #21]
	ldr r4, [r12, #908]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #17]
	ldr r4, [r12, #912]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #13]
	ldr r4, [r12, #916]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #9]
	ldr r4, [r12, #920]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #5]
	ldr r4, [r12, #924]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #1]
	ldr r4, [r12, #1096]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #45]
	ldr r4, [r12, #1100]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #41]
	ldr r4, [r12, #1104]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #37]
	ldr r4, [r12, #1108]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #33]
	ldr r4, [r12, #1112]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #29]
	ldr r4, [r12, #1116]
	and r4, r4, r10
	rev r4, r4
	str r4, [lr, #25]
	and r0, r10, #1
	ldr r4, [r12, #0]
	ldr r5, [r12, #4]
	ldr r6, [r12, #8]
	ldr r7, [r12, #12]
	ldr r8, [r12, #16]
	ldr r9, [r12, #20]
	ldr r10, [r12, #24]
	ldr r11, [r12, #28]
	ldr lr, [r12, #32]
	mov r1, #0
	mov r2, #0
	mov r3, #0
	mov r12, #0
	cmp r2, r2
	ldr r11, [sp], #8
	bx lr
	.p2align 6
