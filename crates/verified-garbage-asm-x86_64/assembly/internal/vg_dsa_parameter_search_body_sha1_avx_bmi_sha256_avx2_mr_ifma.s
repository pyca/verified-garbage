// The functions of `src/internal/vg_dsa_parameter_search_body_sha1_avx_bmi_sha256_avx2_mr_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_parameter_search_body_sha1_avx_bmi_sha256_avx2_mr_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rsp+16]
	mov rax, QWORD PTR [rax+8]
	cmp rax, 128
	je 20f
	cmp rax, 256
	je 22f
	sub rsp, 56
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	lea r10, {vg_sha256_finalize_scratch_avx2}
	lea r11, {vg_dsa_probable_prime_ifma}
	call {vg_dsa_parameter_search_3072}
	add rsp, 56
	.cfi_def_cfa_offset 8
23:
21:
	ret
22:
	sub rsp, 56
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_sha256_update_scratch_avx2}
	lea r10, {vg_sha256_finalize_scratch_avx2}
	lea r11, {vg_dsa_probable_prime_ifma}
	call {vg_dsa_parameter_search_2048}
	add rsp, 56
	.cfi_def_cfa_offset 8
	jmp 23b
20:
	sub rsp, 56
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+8], rax
	lea rax, {vg_sha1_update_scratch_avx_bmi}
	lea r10, {vg_sha1_finalize_scratch_avx_bmi}
	lea r11, {vg_dsa_probable_prime_ifma}
	call {vg_dsa_parameter_search_1024}
	add rsp, 56
	.cfi_def_cfa_offset 8
	jmp 21b
	.cfi_endproc
	.p2align 6
