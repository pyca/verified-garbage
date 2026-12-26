// The functions of `src/internal/vg_hkdf_extract_body.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hkdf_extract_body:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 3520
	.cfi_def_cfa_offset 3528
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], rbx
	mov QWORD PTR [rsp+8], r14
	mov QWORD PTR [rsp+16], r12
	mov QWORD PTR [rsp+24], r13
	mov rbx, rdx
	mov r14, rcx
	mov r12, r8
	mov r13, QWORD PTR [rsp+3528]
	mov rdx, rdi
	mov rcx, rsi
	mov rdi, rsp
	add rdi, 32
	mov rsi, rsp
	add rsi, 224
	mov r8, rsp
	add r8, 416
	mov r11, QWORD PTR [r13]
	call r11
	mov rdi, rsp
	add rdi, 32
	mov rsi, QWORD PTR [r13+40]
	mov rdx, rbx
	mov rcx, r14
	mov r8, rsp
	add r8, 416
	mov r11, QWORD PTR [r13+8]
	call r11
	mov rdi, rsp
	add rdi, 32
	mov rsi, rsp
	add rsi, 224
	mov rdx, QWORD PTR [r13+40]
	add rdx, r14
	mov rcx, r12
	mov r8, rsp
	add r8, 416
	mov r11, QWORD PTR [r13+16]
	call r11
	mov rbx, QWORD PTR [rsp]
	mov r14, QWORD PTR [rsp+8]
	mov r12, QWORD PTR [rsp+16]
	mov r13, QWORD PTR [rsp+24]
	add rsp, 3520
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
