// The functions of `src/internal/vg_dsa_public_validate_256_28_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_public_validate_256_28_umaal:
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
	bl {vg_dsa_range_256_256_272_1}
	mov r0, r12
	bl {vg_dsa_range_256_256_280_1}
	mov r0, r12
	bl {vg_dsa_minus_256_256_1_14944}
	mov r0, r12
	bl {vg_dsa_load_4_28_256_264}
	movw r11, #14944
	add r11, r12, r11
	movw lr, #256
	add lr, lr, r11
	mov r2, r11
	sub r3, lr, r11
	mov r11, r12
	mov r0, r12
	movw r1, #182
	bl {vg_dsa_reduce_4}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_28_14816}
	mov r0, r12
	bl {vg_dsa_zero_28_l14816}
	mov r0, r12
	bl {vg_dsa_minus_28_264_2_14912}
	mov r0, r12
	bl {vg_dsa_load_32_256_256_256}
	mov r0, r12
	bl {vg_dsa_load_32_256_2368_272}
	mov r0, r12
	bl {vg_dsa_load_32_28_3160_264}
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_256_14944}
	mov r0, r12
	bl {vg_dsa_is_one_256_l14944}
	mov r0, r12
	bl {vg_dsa_load_32_256_256_256}
	mov r0, r12
	bl {vg_dsa_load_32_256_2368_280}
	mov r0, r12
	bl {vg_dsa_load_32_28_3160_264}
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_7_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_256_14944}
	mov r0, r12
	bl {vg_dsa_is_one_256_l14944}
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
