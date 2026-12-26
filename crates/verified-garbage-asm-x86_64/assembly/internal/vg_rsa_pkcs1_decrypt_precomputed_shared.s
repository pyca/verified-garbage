// The functions of `src/internal/vg_rsa_pkcs1_decrypt_precomputed_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_decrypt_precomputed_shared:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 296
	.cfi_def_cfa_offset 304
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+312]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+320]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+328]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+336]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+344]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+352]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+360]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+368]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+376]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+384]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+392]
	mov QWORD PTR [rsp+88], rax
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+96], rax
	mov rax, QWORD PTR [rsp+408]
	mov QWORD PTR [rsp+104], rax
	mov rax, QWORD PTR [rsp+416]
	mov QWORD PTR [rsp+112], rax
	mov rax, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+120], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+128], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+136], rax
	mov rax, QWORD PTR [rsp+448]
	mov QWORD PTR [rsp+144], rax
	mov QWORD PTR [rsp+168], rdi
	mov QWORD PTR [rsp+184], rsi
	mov QWORD PTR [rsp+232], rdx
	call {vg_rsa_pkcs1_decrypt_precomputed_body}
	mov QWORD PTR [rsp+240], rax
	mov r11, QWORD PTR [rsp+424]
	mov QWORD PTR [rsp+112], r11
	mov rcx, QWORD PTR [rsp+112]
	add rcx, 1024
	xor eax, eax
	xor r8d, r8d
	mov r10, QWORD PTR [rsp+184]
	add r10, 3
	shr r10, 2
	shl r10, 3
20:
	mov QWORD PTR [rcx+r8*1], rax
	add r8, 8
	cmp r8, r10
	jne 20b
	mov rsi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor r8d, r8d
21:
	movzx eax, BYTE PTR [rsi+r8*1]
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 21b
	mov rax, QWORD PTR [rsp+184]
	mov r10, rax
	mov rdi, QWORD PTR [rsp+232]
	sub rax, QWORD PTR [rdi]
	mov QWORD PTR [rsp+272], rax
	mov edx, 1
22:
	mov rsi, rdx
	add rsi, rcx
	mov r11, QWORD PTR [rsp+272]
	and r11, 1
	xor r9d, r9d
	sub r9, r11
	xor r8d, r8d
23:
	movzx eax, BYTE PTR [rcx+r8*1]
	movzx edi, BYTE PTR [rsi+r8*1]
	xor rdi, rax
	and rdi, r9
	xor rax, rdi
	mov BYTE PTR [rcx+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 23b
	mov rax, QWORD PTR [rsp+272]
	shr rax, 1
	mov QWORD PTR [rsp+272], rax
	add rdx, rdx
	cmp r10, rdx
	jae 22b
	mov rdi, QWORD PTR [rsp+168]
	mov r10, QWORD PTR [rsp+184]
	xor r8d, r8d
24:
	movzx eax, BYTE PTR [rcx+r8*1]
	mov BYTE PTR [rdi+r8*1], al
	add r8, 1
	cmp r8, r10
	jne 24b
	mov rax, QWORD PTR [rsp+240]
	add rsp, 296
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
