// The functions of `src/internal/vg_dsa_verify_scalars_20_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_verify_scalars_20_umaal:
	mov r12, r0
	str r4, [r12, #168]
	str r5, [r12, #172]
	str r6, [r12, #176]
	str r7, [r12, #180]
	str r8, [r12, #184]
	str r9, [r12, #188]
	str r10, [r12, #192]
	str r11, [r12, #196]
	str lr, [r12, #200]
	mov r0, r12
	bl {vg_dsa_minus_20_264_2_14912}
	mov r0, r12
	bl {vg_dsa_range_20_264_296}
	mov r0, r12
	bl {vg_dsa_range_20_264_s}
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
20:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 20b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	ldr r4, [r12, #104]
	add r11, r11, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
21:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 21b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14912
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
22:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 22b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_pow_3_5_umaal}
	mov r12, r11
	movw r11, #14784
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
23:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 23b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
24:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 24b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #92]
	ldr lr, [r12, #112]
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_reduce_3}
	mov r12, r11
	movw r11, #14880
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
25:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 25b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
26:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 26b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14880
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
27:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 27b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
28:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 28b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	movw r11, #14816
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
29:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 29b
	ldr r11, [r12, #68]
	movw r8, #16
	add r8, r11, r8
	movw r10, #256
	add r10, r12, r10
	movw r9, #276
	add r9, r12, r9
210:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 210b
	mov r4, #0
	str r4, [r10, #0]
	ldr r11, [r12, #84]
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
211:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 211b
	mov r4, #0
	str r4, [r10, #0]
	movw r11, #14784
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #608
	add r10, r12, r10
	movw r9, #628
	add r9, r12, r9
212:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 212b
	mov r4, #0
	str r4, [r10, #0]
	mov r11, r12
	mov r0, r12
	movw r1, #152
	bl {vg_dsa_mulmod_3_umaal}
	mov r12, r11
	movw r11, #14848
	add r11, r12, r11
	mov r4, #0
	sub r4, r4, #1
	mov r3, r4
	movw r8, #16
	add r8, r11, r8
	movw r10, #544
	add r10, r12, r10
	movw r9, #564
	add r9, r12, r9
213:
	ldr r4, [r10, #0]
	and r4, r4, r3
	rev r4, r4
	str r4, [r8, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 213b
	ldr r4, [r12, #168]
	ldr r5, [r12, #172]
	ldr r6, [r12, #176]
	ldr r7, [r12, #180]
	ldr r8, [r12, #184]
	ldr r9, [r12, #188]
	ldr r10, [r12, #192]
	ldr r11, [r12, #196]
	ldr lr, [r12, #200]
	bx lr
	.p2align 6
