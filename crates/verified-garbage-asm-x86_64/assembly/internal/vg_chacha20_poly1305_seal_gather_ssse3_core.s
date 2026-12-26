// The functions of `src/internal/vg_chacha20_poly1305_seal_gather_ssse3_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal_gather_ssse3_core:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rdi
	.cfi_def_cfa_offset 16
	push rsi
	.cfi_def_cfa_offset 24
	push rdx
	.cfi_def_cfa_offset 32
	push rcx
	.cfi_def_cfa_offset 40
	push r8
	.cfi_def_cfa_offset 48
	push r9
	.cfi_def_cfa_offset 56
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 20f
21:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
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
	add rdi, rcx
	sub r9, 1
	jne 21b
20:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+56]
	mov r9, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsp+72]
	push rax
	.cfi_def_cfa_offset 64
	call {vg_chacha20_poly1305_seal_ssse3_core}
	pop rax
	.cfi_def_cfa_offset 56
	pop rax
	.cfi_def_cfa_offset 48
	pop rax
	.cfi_def_cfa_offset 40
	pop rax
	.cfi_def_cfa_offset 32
	pop rax
	.cfi_def_cfa_offset 24
	pop rax
	.cfi_def_cfa_offset 16
	pop rax
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
