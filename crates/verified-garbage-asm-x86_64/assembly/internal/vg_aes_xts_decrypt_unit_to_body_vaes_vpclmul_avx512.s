// The functions of `src/internal/vg_aes_xts_decrypt_unit_to_body_vaes_vpclmul_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_xts_decrypt_unit_to_body_vaes_vpclmul_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rax, QWORD PTR [rsp+24]
	mov QWORD PTR [rax+2216], rdx
	mov QWORD PTR [rax+2208], rbx
	mov QWORD PTR [rax+2224], r12
	mov QWORD PTR [rax+2232], r13
	mov QWORD PTR [rax+2240], r14
	mov QWORD PTR [rax+2248], r15
	mov r15, rax
	mov rbx, rdi
	mov r12, QWORD PTR [rsp+8]
	mov r13, r9
	mov r14, r8
	mov rax, QWORD PTR [rcx]
	mov QWORD PTR [r15+2176], rax
	mov rax, QWORD PTR [rcx+8]
	mov QWORD PTR [r15+2184], rax
	xor eax, eax
	mov QWORD PTR [r15+2192], rax
	mov QWORD PTR [r15+2200], rax
	mov rdi, rsi
	mov rsi, QWORD PTR [r15+2216]
	mov rdx, r15
	add rdx, 2192
	mov rcx, r15
	add rcx, 2176
	mov r8d, 1
	mov r9, r15
	call {vg_aes_xts_encrypt_vaes_vpclmul_avx512}
	mov rax, r13
	shr rax, 4
	shl rax, 4
	mov r8, r13
	sub r8, rax
	je 20f
	mov rdi, rbx
	mov rsi, QWORD PTR [r15+2216]
	mov rdx, r15
	add rdx, 2176
	mov rcx, r14
	mov r8, r13
	shr r8, 4
	mov r9, r15
	mov r10, r12
	sub r8, 1
	call {vg_aes_xts_decrypt_to_vaes_vpclmul_avx512}
	mov rax, r13
	shr rax, 4
	shl rax, 4
	sub rax, 16
	mov rsi, r14
	add rsi, rax
	mov rdi, r12
	add rdi, rax
	mov rcx, r13
	sub rcx, rax
	cmp rcx, 32
	jb 22f
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	mov r10d, 0
	sub r10, rdi
	and r10, 15
	mov r8, rcx
	sub r8, 32
	cmp r8, r10
	jb 24f
25:
	movdqu xmm0, XMMWORD PTR [rsi+r10*1]
	movdqu xmm1, XMMWORD PTR [rsi+r10*1+16]
	movdqu XMMWORD PTR [rdi+r10*1], xmm0
	movdqu XMMWORD PTR [rdi+r10*1+16], xmm1
	add r10, 32
	cmp r8, r10
	jae 25b
24:
	movdqu xmm0, XMMWORD PTR [rsi+rcx*1-32]
	movdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	movdqu XMMWORD PTR [rdi+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 23f
22:
	cmp rcx, 16
	jb 26f
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 27f
26:
	cmp rcx, 8
	jb 28f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 29f
28:
	cmp rcx, 4
	jb 210f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 211f
210:
	mov r10d, 0
	cmp r10, rcx
	je 212f
213:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 213b
212:
211:
29:
27:
23:
	mov rax, QWORD PTR [r15+2176]
	mov rcx, QWORD PTR [r15+2184]
	mov rdx, rcx
	add rdx, rdx
	sbb rdx, rdx
	and rdx, 135
	add rax, rax
	adc rcx, rcx
	xor rax, rdx
	mov QWORD PTR [r15+2192], rax
	mov QWORD PTR [r15+2200], rcx
	mov rax, r13
	shr rax, 4
	shl rax, 4
	mov r8, r13
	sub r8, rax
	mov rdx, r12
	add rdx, rax
	sub rdx, 16
	mov rcx, rdx
	mov rdi, rbx
	mov rsi, QWORD PTR [r15+2216]
	mov rdx, r15
	add rdx, 2192
	mov r8d, 1
	mov r9, r15
	call {vg_aes_xts_decrypt_vaes_vpclmul_avx512}
	mov rax, r13
	shr rax, 4
	shl rax, 4
	mov r8, r13
	sub r8, rax
	mov rdx, r12
	add rdx, rax
	sub rdx, 16
	xor ecx, ecx
214:
	movzx eax, BYTE PTR [rdx+rcx*1]
	movzx r9d, BYTE PTR [rdx+rcx*1+16]
	mov BYTE PTR [rdx+rcx*1], r9b
	mov BYTE PTR [rdx+rcx*1+16], al
	add rcx, 1
	cmp rcx, r8
	jne 214b
	mov rcx, rdx
	mov rdi, rbx
	mov rsi, QWORD PTR [r15+2216]
	mov rdx, r15
	add rdx, 2176
	mov r8d, 1
	mov r9, r15
	call {vg_aes_xts_decrypt_vaes_vpclmul_avx512}
	jmp 21f
20:
	mov rdi, rbx
	mov rsi, QWORD PTR [r15+2216]
	mov rdx, r15
	add rdx, 2176
	mov rcx, r14
	mov r8, r13
	shr r8, 4
	mov r9, r15
	mov r10, r12
	call {vg_aes_xts_decrypt_to_vaes_vpclmul_avx512}
21:
	mov rbx, QWORD PTR [r15+2208]
	mov r12, QWORD PTR [r15+2224]
	mov r13, QWORD PTR [r15+2232]
	mov r14, QWORD PTR [r15+2240]
	mov r15, QWORD PTR [r15+2248]
	ret
	.cfi_endproc
	.p2align 6
