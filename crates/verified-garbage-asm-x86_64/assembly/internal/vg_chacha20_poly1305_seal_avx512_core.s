// The functions of `src/internal/vg_chacha20_poly1305_seal_avx512_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal_avx512_core:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov eax, 0
	mov rax, r9
	mov r10, r9
	sub r10, 961
	cmp r10, 64
	mov r10, 0
	cmovb rax, r10
	cmp rax, 640
	jb 20f
	sub rsp, 8
	.cfi_def_cfa_offset 16
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body_avx512}
	add rsp, 8
	.cfi_def_cfa_offset 8
21:
	ret
20:
	sub rsp, 8
	.cfi_def_cfa_offset 16
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body_avx2}
	add rsp, 8
	.cfi_def_cfa_offset 8
	jmp 21b
	.cfi_endproc
	.p2align 6
