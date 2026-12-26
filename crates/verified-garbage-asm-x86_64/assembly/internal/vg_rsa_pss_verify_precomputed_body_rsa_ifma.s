// The functions of `src/internal/vg_rsa_pss_verify_precomputed_body_rsa_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pss_verify_precomputed_body_rsa_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 392
	.cfi_def_cfa_offset 400
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp+328], rbx
	mov QWORD PTR [rsp+344], r12
	mov QWORD PTR [rsp+144], rdi
	mov QWORD PTR [rsp+136], rsi
	mov QWORD PTR [rsp+152], rdx
	mov QWORD PTR [rsp+160], rcx
	mov QWORD PTR [rsp+296], r8
	mov rax, QWORD PTR [rsp+400]
	mov QWORD PTR [rsp+304], rax
	mov rax, QWORD PTR [rsp+432]
	mov QWORD PTR [rsp+168], rax
	mov rax, QWORD PTR [rsp+440]
	mov QWORD PTR [rsp+176], rax
	mov rsi, QWORD PTR [rsp+144]
	movzx eax, BYTE PTR [rsi]
	test rax, rax
	mov r11, QWORD PTR [rsp+464]
	mov r11, QWORD PTR [r11+40]
	mov QWORD PTR [rsp+376], r11
	je 20f
	mov rdx, QWORD PTR [rsp+136]
	shl rdx, 3
	sub rdx, 1
	cmp rax, 2
	sbb rdx, 0
	cmp rax, 4
	sbb rdx, 0
	cmp rax, 8
	sbb rdx, 0
	cmp rax, 16
	sbb rdx, 0
	cmp rax, 32
	sbb rdx, 0
	cmp rax, 64
	sbb rdx, 0
	cmp rax, 128
	sbb rdx, 0
	mov QWORD PTR [rsp+216], rdx
	mov rax, rdx
	add rax, 7
	shr rax, 3
	mov QWORD PTR [rsp+224], rax
	mov r8, QWORD PTR [rsp+136]
	sub r8, rax
	mov QWORD PTR [rsp+208], r8
	mov rax, QWORD PTR [rsp+304]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+168]
	add rax, 8192
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+176]
	sub rax, 1024
	mov QWORD PTR [rsp+24], rax
	mov rdi, QWORD PTR [rsp+168]
	mov rsi, QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rsp+448]
	mov rcx, QWORD PTR [rsp+456]
	mov r8, QWORD PTR [rsp+152]
	mov r9, QWORD PTR [rsp+160]
	call {vg_rsa_public_precomputed_checked_ifma}
	mov rcx, QWORD PTR [rsp+168]
	movzx r9d, BYTE PTR [rcx]
	mov r10, QWORD PTR [rsp+208]
	xor r11d, r11d
	sub r11, r10
	and r9, r11
	cmp r9, 1
	sbb r9, r9
	mov QWORD PTR [rsp+264], r9
	mov rdi, QWORD PTR [rsp+296]
	mov rsi, rcx
	add rsi, r10
	mov rdx, QWORD PTR [rsp+224]
	mov r8, QWORD PTR [rsp+416]
	mov r9, QWORD PTR [rsp+424]
	mov rax, QWORD PTR [rsp+136]
	add rax, 7
	shr rax, 3
	mov r10, QWORD PTR [rsp+176]
	sub r10, rax
	mov QWORD PTR [rsp+8], r10
	shl rax, 3
	add rax, rcx
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+464]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+472]
	mov QWORD PTR [rsp+24], rax
	mov rcx, QWORD PTR [rsp+216]
	mov r11, QWORD PTR [rsp+376]
	cmp r11, 0
	je 22f
	cmp r11, 1
	je 24f
	cmp r11, 2
	je 26f
	cmp r11, 3
	je 28f
	cmp r11, 4
	je 210f
	cmp r11, 5
	je 212f
	cmp r11, 6
	je 214f
	call {vg_rsa_pss_sha512_256_check_encoding}
	jmp 215f
214:
	call {vg_rsa_pss_sha512_224_check_encoding}
215:
	jmp 213f
212:
	call {vg_rsa_pss_sha512_check_encoding}
213:
	jmp 211f
210:
	call {vg_rsa_pss_sha384_check_encoding}
211:
	jmp 29f
28:
	call {vg_rsa_pss_sha256_check_encoding}
29:
	jmp 27f
26:
	call {vg_rsa_pss_sha224_check_encoding}
27:
	jmp 25f
24:
	call {vg_rsa_pss_sha1_check_encoding}
25:
	jmp 23f
22:
	call {vg_rsa_pss_md5_check_encoding}
23:
	and rax, QWORD PTR [rsp+264]
	jmp 21f
20:
	xor eax, eax
21:
	mov rbx, QWORD PTR [rsp+328]
	mov r12, QWORD PTR [rsp+344]
	add rsp, 392
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
