// The functions of `src/internal/vg_miller_rabin_round_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_miller_rabin_round_adx:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov rsi, QWORD PTR [rdi+128]
	mov rdx, QWORD PTR [rdi+136]
	mov rcx, QWORD PTR [rdi+144]
	mov r8, QWORD PTR [rdi+184]
	mov r9, QWORD PTR [rdi+192]
	mov rax, QWORD PTR [rdi+152]
	mov r10, QWORD PTR [rdi+160]
	mov r11, QWORD PTR [rdi+200]
	push rbx
	.cfi_def_cfa_offset 16
	push r12
	.cfi_def_cfa_offset 24
	push r13
	.cfi_def_cfa_offset 32
	push r14
	.cfi_def_cfa_offset 40
	push r15
	.cfi_def_cfa_offset 48
	push rsi
	.cfi_def_cfa_offset 56
	push rdx
	.cfi_def_cfa_offset 64
	push rcx
	.cfi_def_cfa_offset 72
	push r8
	.cfi_def_cfa_offset 80
	push r9
	.cfi_def_cfa_offset 88
	push rax
	.cfi_def_cfa_offset 96
	push r10
	.cfi_def_cfa_offset 104
	push r11
	.cfi_def_cfa_offset 112
	push rbx
	.cfi_def_cfa_offset 120
	mov rax, QWORD PTR [rdi+48]
	shl rax, 3
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+200], rax
	xor eax, eax
	mov QWORD PTR [rdi+128], rax
	mov QWORD PTR [rdi+144], rax
	mov QWORD PTR [rdi+184], rax
	mov QWORD PTR [rdi+192], rax
	mov QWORD PTR [rdi+152], rax
	mov QWORD PTR [rdi+160], rax
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+104]
	mov r10, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r9, QWORD PTR [rdi+120]
	add r9, rax
	add r9, rax
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r11, QWORD PTR [rdi+120]
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	add r11, rax
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r13, QWORD PTR [rdi+120]
	add r13, rax
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rcx, QWORD PTR [rdi+120]
	add rcx, rax
	add rcx, rax
	add rcx, rax
	mov QWORD PTR [rdi+208], rcx
	mov eax, 14
	mov QWORD PTR [rdi+224], rax
	mov rsi, r8
	mov rbx, r9
	xor r14d, r14d
20:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 20b
	mov rsi, r8
	mov rbx, r10
	xor r14d, r14d
21:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 21b
	mov rsi, r11
	mov rbx, r13
	xor r14d, r14d
22:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 22b
23:
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
24:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 24b
	mov rax, QWORD PTR [rdi+208]
	mov rdx, QWORD PTR [rdi+48]
	add rdx, 2
	add rdx, rdx
	add rdx, rdx
	add rdx, rdx
	add rax, rdx
	mov QWORD PTR [rdi+208], rax
	mov rax, QWORD PTR [rdi+224]
	sub rax, 1
	mov QWORD PTR [rdi+224], rax
	jne 23b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rsi, QWORD PTR [rdi+120]
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	xor r14d, r14d
25:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 25b
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rdi+216], rax
	xor eax, eax
	mov QWORD PTR [rdi+176], rax
26:
	mov rax, QWORD PTR [rdi+216]
	sub rax, 1
	mov QWORD PTR [rdi+216], rax
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rdx, QWORD PTR [rdi+120]
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	add rdx, rax
	mov rax, QWORD PTR [rdi+216]
	mov rcx, QWORD PTR [rdx+rax*8]
	mov QWORD PTR [rdi+208], rcx
	mov ecx, 16
	mov QWORD PTR [rdi+224], rcx
27:
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
28:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 28b
	cmp r11, 1
	sbb r11, r11
	mov rax, QWORD PTR [rdi+176]
	or rax, r11
	mov QWORD PTR [rdi+176], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
29:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 29b
	cmp r11, 1
	sbb r11, r11
	mov rax, QWORD PTR [rdi+176]
	or rax, r11
	mov QWORD PTR [rdi+176], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
210:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 210b
	cmp r11, 1
	sbb r11, r11
	mov rax, QWORD PTR [rdi+176]
	or rax, r11
	mov QWORD PTR [rdi+176], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
211:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 211b
	cmp r11, 1
	sbb r11, r11
	mov rax, QWORD PTR [rdi+176]
	or rax, r11
	mov QWORD PTR [rdi+176], rax
	mov rax, QWORD PTR [rdi+208]
	shr rax, 60
	mov QWORD PTR [rdi+248], rax
	xor r15d, r15d
	mov r12, QWORD PTR [rdi+48]
	mov r11, r12
	add r11, 2
	add r11, r11
	add r11, r11
	add r11, r11
	mov r13, r12
	add r13, 1
	shr r13, 1
	add r13, r13
	mov rbx, QWORD PTR [rdi+104]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rcx, QWORD PTR [rdi+120]
	add rcx, rax
	mov r14, r15
	add r14, 0
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm8, r14
	punpcklqdq xmm8, xmm8
	mov r14, r15
	add r14, 1
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm9, r14
	punpcklqdq xmm9, xmm9
	mov r14, r15
	add r14, 2
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm10, r14
	punpcklqdq xmm10, xmm10
	mov r14, r15
	add r14, 3
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm11, r14
	punpcklqdq xmm11, xmm11
	mov r14, r15
	add r14, 4
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm12, r14
	punpcklqdq xmm12, xmm12
	mov r14, r15
	add r14, 5
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm13, r14
	punpcklqdq xmm13, xmm13
	mov r14, r15
	add r14, 6
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm14, r14
	punpcklqdq xmm14, xmm14
	mov r14, r15
	add r14, 7
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm15, r14
	punpcklqdq xmm15, xmm15
	mov r14, r15
	add r14, 0
	xor r14, 8
	cmp r14, 1
	sbb r14, r14
	movq xmm7, r14
	punpcklqdq xmm7, xmm7
	mov rdx, rcx
	add rdx, r11
	mov rsi, rdx
	add rsi, r11
	mov r15, rsi
	add r15, r11
	mov r8, r15
	add r8, r11
	mov r9, r8
	add r9, r11
	mov r10, r9
	add r10, r11
	mov rax, r10
	add rax, r11
	xor r14d, r14d
212:
	movdqu xmm0, XMMWORD PTR [rcx+r14*8]
	pand xmm0, xmm8
	movdqu xmm1, XMMWORD PTR [rdx+r14*8]
	pand xmm1, xmm9
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rsi+r14*8]
	pand xmm1, xmm10
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r15+r14*8]
	pand xmm1, xmm11
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r8+r14*8]
	pand xmm1, xmm12
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r9+r14*8]
	pand xmm1, xmm13
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r10+r14*8]
	pand xmm1, xmm14
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rax+r14*8]
	pand xmm1, xmm15
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rbx+r14*8]
	pand xmm1, xmm7
	por xmm0, xmm1
	movdqu XMMWORD PTR [rbx+r14*8], xmm0
	add r14, 2
	cmp r14, r13
	jne 212b
	mov r15d, 8
	mov rax, r11
	add rax, rax
	add rax, rax
	add rax, rax
	add rcx, rax
	mov r14, r15
	add r14, 0
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm8, r14
	punpcklqdq xmm8, xmm8
	mov r14, r15
	add r14, 1
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm9, r14
	punpcklqdq xmm9, xmm9
	mov r14, r15
	add r14, 2
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm10, r14
	punpcklqdq xmm10, xmm10
	mov r14, r15
	add r14, 3
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm11, r14
	punpcklqdq xmm11, xmm11
	mov r14, r15
	add r14, 4
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm12, r14
	punpcklqdq xmm12, xmm12
	mov r14, r15
	add r14, 5
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm13, r14
	punpcklqdq xmm13, xmm13
	mov r14, r15
	add r14, 6
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm14, r14
	punpcklqdq xmm14, xmm14
	mov r14, r15
	add r14, 7
	xor r14, QWORD PTR [rdi+248]
	cmp r14, 1
	sbb r14, r14
	movq xmm15, r14
	punpcklqdq xmm15, xmm15
	mov r14, r15
	add r14, 0
	xor r14, 8
	cmp r14, 1
	sbb r14, r14
	movq xmm7, r14
	punpcklqdq xmm7, xmm7
	mov rdx, rcx
	add rdx, r11
	mov rsi, rdx
	add rsi, r11
	mov r15, rsi
	add r15, r11
	mov r8, r15
	add r8, r11
	mov r9, r8
	add r9, r11
	mov r10, r9
	add r10, r11
	mov rax, r10
	add rax, r11
	xor r14d, r14d
213:
	movdqu xmm0, XMMWORD PTR [rcx+r14*8]
	pand xmm0, xmm8
	movdqu xmm1, XMMWORD PTR [rdx+r14*8]
	pand xmm1, xmm9
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rsi+r14*8]
	pand xmm1, xmm10
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r15+r14*8]
	pand xmm1, xmm11
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r8+r14*8]
	pand xmm1, xmm12
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r9+r14*8]
	pand xmm1, xmm13
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r10+r14*8]
	pand xmm1, xmm14
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rax+r14*8]
	pand xmm1, xmm15
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rbx+r14*8]
	pand xmm1, xmm7
	por xmm0, xmm1
	movdqu XMMWORD PTR [rbx+r14*8], xmm0
	add r14, 2
	cmp r14, r13
	jne 213b
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
214:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 214b
	cmp r11, 1
	sbb r11, r11
	mov QWORD PTR [rdi+248], r11
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
215:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 215b
	cmp r11, 1
	sbb r11, r11
	mov rax, QWORD PTR [rdi+208]
	shr rax, 60
	cmp rax, 1
	sbb r15, r15
	mov rdx, QWORD PTR [rdi+248]
	or r11, rdx
	mov rax, QWORD PTR [rdi+176]
	and rax, r15
	xor r15, -1
	and r11, r15
	or rax, r11
	mov QWORD PTR [rdi+176], rax
	mov rax, QWORD PTR [rdi+208]
	shl rax, 4
	mov QWORD PTR [rdi+208], rax
	mov rax, QWORD PTR [rdi+224]
	sub rax, 1
	mov QWORD PTR [rdi+224], rax
	jne 27b
	mov rax, QWORD PTR [rdi+216]
	test rax, rax
	jne 26b
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
216:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 216b
	cmp r11, 1
	sbb r11, r11
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rbx, QWORD PTR [rdi+120]
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	mov r12, QWORD PTR [rdi+48]
	movabs rdx, -2459565876494606883
	and rdx, QWORD PTR [rbx+r12*8]
	cmp rdx, 1
	sbb rdx, rdx
	xor rdx, -1
	and r11, rdx
	mov rax, QWORD PTR [rdi+176]
	or rax, r11
	mov QWORD PTR [rdi+176], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
217:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 217b
	cmp r11, 1
	sbb r11, r11
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rbx, QWORD PTR [rdi+120]
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	mov r12, QWORD PTR [rdi+48]
	movabs rdx, -7378697629483820647
	and rdx, QWORD PTR [rbx+r12*8]
	cmp rdx, 1
	sbb rdx, rdx
	xor rdx, -1
	and r11, rdx
	mov rax, QWORD PTR [rdi+176]
	or rax, r11
	mov QWORD PTR [rdi+176], rax
	mov edx, 6
	mov ecx, 6
	mov r8d, 6
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+112]
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov r10, QWORD PTR [rdi+120]
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	add r10, rax
	xor r11d, r11d
	xor r14d, r14d
218:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or r11, rax
	add r14, 1
	cmp r14, r12
	jne 218b
	cmp r11, 1
	sbb r11, r11
	mov rax, QWORD PTR [rdi+48]
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rbx, QWORD PTR [rdi+120]
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	add rbx, rax
	mov r12, QWORD PTR [rdi+48]
	movabs rdx, 1229782938247303441
	and rdx, QWORD PTR [rbx+r12*8]
	cmp rdx, 1
	sbb rdx, rdx
	xor rdx, -1
	and r11, rdx
	mov rax, QWORD PTR [rdi+176]
	or rax, r11
	mov QWORD PTR [rdi+176], rax
	mov r11, QWORD PTR [rsp+64]
	mov QWORD PTR [rdi+128], r11
	mov r11, QWORD PTR [rsp+56]
	mov QWORD PTR [rdi+136], r11
	mov r11, QWORD PTR [rsp+48]
	mov QWORD PTR [rdi+144], r11
	mov r11, QWORD PTR [rsp+40]
	mov QWORD PTR [rdi+184], r11
	mov r11, QWORD PTR [rsp+32]
	mov QWORD PTR [rdi+192], r11
	mov r11, QWORD PTR [rsp+24]
	mov QWORD PTR [rdi+152], r11
	mov r11, QWORD PTR [rsp+16]
	mov QWORD PTR [rdi+160], r11
	mov r11, QWORD PTR [rsp+8]
	mov QWORD PTR [rdi+200], r11
	mov rbx, QWORD PTR [rsp+104]
	mov r12, QWORD PTR [rsp+96]
	mov r13, QWORD PTR [rsp+88]
	mov r14, QWORD PTR [rsp+80]
	mov r15, QWORD PTR [rsp+72]
	mov rax, QWORD PTR [rdi+176]
	and rax, 1
	pop r11
	.cfi_def_cfa_offset 112
	pop r11
	.cfi_def_cfa_offset 104
	pop r11
	.cfi_def_cfa_offset 96
	pop r11
	.cfi_def_cfa_offset 88
	pop r11
	.cfi_def_cfa_offset 80
	pop r11
	.cfi_def_cfa_offset 72
	pop r11
	.cfi_def_cfa_offset 64
	pop r11
	.cfi_def_cfa_offset 56
	pop r11
	.cfi_def_cfa_offset 48
	pop r11
	.cfi_def_cfa_offset 40
	pop r11
	.cfi_def_cfa_offset 32
	pop r11
	.cfi_def_cfa_offset 24
	pop r11
	.cfi_def_cfa_offset 16
	pop r11
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
