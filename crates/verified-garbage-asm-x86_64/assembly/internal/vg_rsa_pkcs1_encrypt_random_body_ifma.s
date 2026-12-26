// The functions of `src/internal/vg_rsa_pkcs1_encrypt_random_body_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_pkcs1_encrypt_random_body_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 1160
	.cfi_def_cfa_offset 1168
	test byte ptr [rsp], 0
	mov rax, r8
	sub rax, QWORD PTR [rsp+1184]
	sub rax, 3
	mov rsi, QWORD PTR [rsp+1192]
	mov r11, QWORD PTR [rsp+1200]
	mov QWORD PTR [rsp+64], rdi
	mov QWORD PTR [rsp+72], rdx
	mov QWORD PTR [rsp+80], rcx
	mov QWORD PTR [rsp+88], r8
	mov QWORD PTR [rsp+96], r9
	mov QWORD PTR [rsp+104], rax
	mov rdi, rsp
	add rdi, 128
	xor ecx, ecx
	xor edx, edx
	test r11, r11
	jne 20f
	jmp 21f
20:
22:
	movzx eax, BYTE PTR [rsi+rcx*1]
	add rcx, 1
	test rax, rax
	jne 23f
	jmp 24f
23:
	mov BYTE PTR [rdi+rdx*1], al
	add rdx, 1
24:
	cmp rdx, QWORD PTR [rsp+104]
	je 25f
	mov rax, r11
	sub rax, rcx
	jmp 26f
25:
	xor eax, eax
	test rax, rax
26:
	jne 22b
21:
	cmp rdx, QWORD PTR [rsp+104]
	je 27f
	mov rdi, QWORD PTR [rsp+64]
	mov r10, QWORD PTR [rsp+88]
	xor eax, eax
29:
	mov BYTE PTR [rdi], al
	add rdi, 1
	sub r10, 1
	jne 29b
	mov rdi, rsp
	add rdi, 128
	xor r10d, r10d
	mov rcx, rdx
	test rdx, rdx
	jne 210f
	jmp 211f
210:
212:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 212b
211:
	mov r10, QWORD PTR [rsp+104]
	add r10, 128
	mov r8, QWORD PTR [rsp+72]
	cmp r11, r10
	jae 213f
	xor eax, eax
	mov QWORD PTR [r8], rax
	mov r9, QWORD PTR [rsp+104]
	add r9, r11
	sub r9, rdx
	cmp r10, r9
	cmovb r9, r10
	mov QWORD PTR [r8+8], r9
	jmp 214f
213:
	mov QWORD PTR [r8], r11
	xor eax, eax
	mov QWORD PTR [r8+8], rax
	mov eax, 3
214:
	jmp 28f
27:
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rax], rcx
	xor r10d, r10d
	mov QWORD PTR [rax+8], r10
	mov rax, QWORD PTR [rsp+1176]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+1184]
	mov QWORD PTR [rsp+8], rax
	mov QWORD PTR [rsp+16], rdi
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+1208]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+1216]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+1224]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+1232]
	mov QWORD PTR [rsp+56], rax
	mov rdi, QWORD PTR [rsp+64]
	mov rsi, QWORD PTR [rsp+88]
	mov rdx, QWORD PTR [rsp+80]
	mov rcx, QWORD PTR [rsp+88]
	mov r8, QWORD PTR [rsp+96]
	mov r9, QWORD PTR [rsp+1168]
	call {vg_rsa_pkcs1_encrypt_precomputed_ifma}
	mov r11d, 2
	sub r11d, eax
	mov rdi, rsp
	add rdi, 128
	mov rcx, QWORD PTR [rsp+104]
	xor r10d, r10d
	xor eax, eax
215:
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
	mov eax, r11d
28:
	add rsp, 1160
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
