// The functions of `src/internal/vg_dsa_check_parameters_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_check_parameters_adx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	sub rsp, 56
	.cfi_def_cfa_offset 64
	lea rax, {vg_rsa_mont_mul_adx}
	mov QWORD PTR [rsp], rax
	lea rax, {vg_rsa_lazy_mont_mul_adx}
	mov QWORD PTR [rsp+8], rax
	call {vg_dsa_check_parameters_shared}
	add rsp, 56
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
