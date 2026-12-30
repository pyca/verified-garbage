// The functions of `src/internal/vg_ecdsa_brainpoolp224r1_sign_k_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp224r1_sign_k_umaal:
	sub sp, sp, #32
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str lr, [r12, #28]
	ldr lr, [sp, #32]
	str lr, [r12, #0]
	movw lr, #:lower16:({vg_brainpoolp224r1_mul_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp224r1_mul_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #8]
	movw lr, #:lower16:({vg_brainpoolp224r1_add_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp224r1_add_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #12]
	movw lr, #:lower16:({vg_brainpoolp224r1_sub_mod_p_umaal}
	movt lr, #:upper16:({vg_brainpoolp224r1_sub_mod_p_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #16]
	movw lr, #:lower16:({vg_brainpoolp224r1_mul_mod_n_umaal}
	movt lr, #:upper16:({vg_brainpoolp224r1_mul_mod_n_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #20]
	movw lr, #:lower16:({vg_brainpoolp224r1_add_mod_n_umaal}
	movt lr, #:upper16:({vg_brainpoolp224r1_add_mod_n_umaal}
2:
	add lr, pc
3:
	str lr, [r12, #24]
	bl {vg_ecdsa_brainpoolp224r1_sign_k_core}
	ldr lr, [sp, #28]
	add sp, sp, #32
	bx lr
	.p2align 6
