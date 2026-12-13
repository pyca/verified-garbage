// The functions of `src/internal/vg_dsa_parameters_256_32_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameters_256_32_umaal:
	mov r12, r0
	str lr, [r12, #168]
	mov r0, r12
	bl {vg_dsa_range_256_256_272_1}
	mov r0, r12
	bl {vg_dsa_minus_256_256_1_14944}
	mov r0, r12
	bl {vg_dsa_load_4_32_256_264}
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
	bl {vg_dsa_store_32_14816}
	mov r0, r12
	bl {vg_dsa_zero_32_l14816}
	mov r0, r12
	bl {vg_dsa_load_32_256_256_256}
	mov r0, r12
	bl {vg_dsa_load_32_256_2368_272}
	mov r0, r12
	bl {vg_dsa_load_32_32_3160_264}
	mov r11, r12
	mov r0, r12
	movw r1, #1022
	bl {vg_dsa_pow_32_8_umaal}
	mov r12, r11
	mov r0, r12
	bl {vg_dsa_store_256_14944}
	mov r0, r12
	bl {vg_dsa_is_one_256_l14944}
	ldr lr, [r12, #168]
	bx lr
	.p2align 6
