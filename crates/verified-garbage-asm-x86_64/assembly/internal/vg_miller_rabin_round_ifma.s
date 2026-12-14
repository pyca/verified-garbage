// The functions of `src/internal/vg_miller_rabin_round_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_miller_rabin_round_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 16
	je 20f
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 24
	je 22f
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 32
	je 24f
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 48
	je 26f
	mov rax, QWORD PTR [rdi+48]
	cmp rax, 64
	je 28f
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
	push rbp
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
210:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 210b
	mov rsi, r8
	mov rbx, r10
	xor r14d, r14d
211:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 211b
	mov rsi, r11
	mov rbx, r13
	xor r14d, r14d
212:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 212b
213:
	mov edx, 6
	mov ecx, 6
	mov r8d, 5
	call {vg_rsa_mont_mul_adx}
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+112]
	mov rbx, QWORD PTR [rdi+208]
	xor r14d, r14d
214:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 214b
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
	jne 213b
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
215:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 215b
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rdi+216], rax
	xor eax, eax
	mov QWORD PTR [rdi+176], rax
216:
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
217:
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
	xor ebp, ebp
	xor r14d, r14d
218:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 218b
	cmp rbp, 1
	sbb rbp, rbp
	mov rax, QWORD PTR [rdi+176]
	or rax, rbp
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
	xor ebp, ebp
	xor r14d, r14d
219:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 219b
	cmp rbp, 1
	sbb rbp, rbp
	mov rax, QWORD PTR [rdi+176]
	or rax, rbp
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
	xor ebp, ebp
	xor r14d, r14d
220:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 220b
	cmp rbp, 1
	sbb rbp, rbp
	mov rax, QWORD PTR [rdi+176]
	or rax, rbp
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
	xor ebp, ebp
	xor r14d, r14d
221:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 221b
	cmp rbp, 1
	sbb rbp, rbp
	mov rax, QWORD PTR [rdi+176]
	or rax, rbp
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
	mov rbp, rsi
	add rbp, r11
	mov r8, rbp
	add r8, r11
	mov r9, r8
	add r9, r11
	mov r10, r9
	add r10, r11
	mov rax, r10
	add rax, r11
	xor r14d, r14d
222:
	movdqu xmm0, XMMWORD PTR [rcx+r14*8]
	pand xmm0, xmm8
	movdqu xmm1, XMMWORD PTR [rdx+r14*8]
	pand xmm1, xmm9
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rsi+r14*8]
	pand xmm1, xmm10
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rbp+r14*8]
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
	jne 222b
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
	mov rbp, rsi
	add rbp, r11
	mov r8, rbp
	add r8, r11
	mov r9, r8
	add r9, r11
	mov r10, r9
	add r10, r11
	mov rax, r10
	add rax, r11
	xor r14d, r14d
223:
	movdqu xmm0, XMMWORD PTR [rcx+r14*8]
	pand xmm0, xmm8
	movdqu xmm1, XMMWORD PTR [rdx+r14*8]
	pand xmm1, xmm9
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rsi+r14*8]
	pand xmm1, xmm10
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [rbp+r14*8]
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
	jne 223b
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
	xor ebp, ebp
	xor r14d, r14d
224:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 224b
	cmp rbp, 1
	sbb rbp, rbp
	mov QWORD PTR [rdi+248], rbp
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
	xor ebp, ebp
	xor r14d, r14d
225:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 225b
	cmp rbp, 1
	sbb rbp, rbp
	mov rax, QWORD PTR [rdi+208]
	shr rax, 60
	cmp rax, 1
	sbb r15, r15
	mov rdx, QWORD PTR [rdi+248]
	or rbp, rdx
	mov rax, QWORD PTR [rdi+176]
	and rax, r15
	xor r15, -1
	and rbp, r15
	or rax, rbp
	mov QWORD PTR [rdi+176], rax
	mov rax, QWORD PTR [rdi+208]
	shl rax, 4
	mov QWORD PTR [rdi+208], rax
	mov rax, QWORD PTR [rdi+224]
	sub rax, 1
	mov QWORD PTR [rdi+224], rax
	jne 217b
	mov rax, QWORD PTR [rdi+216]
	test rax, rax
	jne 216b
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
	xor ebp, ebp
	xor r14d, r14d
226:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 226b
	cmp rbp, 1
	sbb rbp, rbp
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
	and rbp, rdx
	mov rax, QWORD PTR [rdi+176]
	or rax, rbp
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
	xor ebp, ebp
	xor r14d, r14d
227:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 227b
	cmp rbp, 1
	sbb rbp, rbp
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
	and rbp, rdx
	mov rax, QWORD PTR [rdi+176]
	or rax, rbp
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
	xor ebp, ebp
	xor r14d, r14d
228:
	mov rax, QWORD PTR [rbx+r14*8]
	xor rax, QWORD PTR [r10+r14*8]
	or rbp, rax
	add r14, 1
	cmp r14, r12
	jne 228b
	cmp rbp, 1
	sbb rbp, rbp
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
	and rbp, rdx
	mov rax, QWORD PTR [rdi+176]
	or rax, rbp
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
	pop rbp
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
	jmp 29f
28:
	push rbx
	.cfi_def_cfa_offset 16
	push rbp
	.cfi_def_cfa_offset 24
	push r12
	.cfi_def_cfa_offset 32
	push r13
	.cfi_def_cfa_offset 40
	push r14
	.cfi_def_cfa_offset 48
	push r15
	.cfi_def_cfa_offset 56
	mov rbx, rdi
	add rbx, 4480
	add rbx, 63
	and rbx, -64
	movabs r12, 4503599627370495
	mov rsi, rdi
	add rsi, 256
	mov r11, rbx
	add r11, 0
	call {vg_ifma_to52_4096}
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [rbx+640], rax
	mov QWORD PTR [rbx+648], rax
	mov QWORD PTR [rbx+656], rax
	mov QWORD PTR [rbx+664], rax
	mov rsi, rdi
	add rsi, 2896
	mov r11, rbx
	add r11, 2592
	call {vg_ifma_to52_4096}
	mov rsi, rdi
	add rsi, 13456
	mov r11, rbx
	add r11, 1952
	call {vg_ifma_to52_4096}
	mov r13d, 64
229:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
230:
	mov r10d, 20
231:
	add rdx, QWORD PTR [r8+2592]
	add rdx, QWORD PTR [r8+2592]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+672], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 231b
	sub r8, 632
	sub r9, 1
	jne 230b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
232:
	mov r10d, 20
233:
	mov rax, QWORD PTR [r8+672]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+2592], rax
	add r8, 32
	sub r10, 1
	jne 233b
	sub r8, 632
	sub r9, 1
	jne 232b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 20
234:
	mov rax, QWORD PTR [r8+2592]
	mov rcx, QWORD PTR [r8+672]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+2592], rax
	mov rax, QWORD PTR [r8+2600]
	mov rcx, QWORD PTR [r8+680]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+2600], rax
	mov rax, QWORD PTR [r8+2608]
	mov rcx, QWORD PTR [r8+688]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+2608], rax
	mov rax, QWORD PTR [r8+2616]
	mov rcx, QWORD PTR [r8+696]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+2616], rax
	add r8, 32
	sub r9, 1
	jne 234b
	sub r13, 1
	jne 229b
	mov r13d, 64
235:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
236:
	mov r10d, 20
237:
	add rdx, QWORD PTR [r8+1952]
	add rdx, QWORD PTR [r8+1952]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+672], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 237b
	sub r8, 632
	sub r9, 1
	jne 236b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
238:
	mov r10d, 20
239:
	mov rax, QWORD PTR [r8+672]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+1952], rax
	add r8, 32
	sub r10, 1
	jne 239b
	sub r8, 632
	sub r9, 1
	jne 238b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 20
240:
	mov rax, QWORD PTR [r8+1952]
	mov rcx, QWORD PTR [r8+672]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1952], rax
	mov rax, QWORD PTR [r8+1960]
	mov rcx, QWORD PTR [r8+680]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1960], rax
	mov rax, QWORD PTR [r8+1968]
	mov rcx, QWORD PTR [r8+688]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1968], rax
	mov rax, QWORD PTR [r8+1976]
	mov rcx, QWORD PTR [r8+696]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1976], rax
	add r8, 32
	sub r9, 1
	jne 240b
	sub r13, 1
	jne 235b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
241:
	mov r10d, 20
242:
	mov rax, QWORD PTR [r8]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8+1952]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+5152], rax
	add r8, 32
	sub r10, 1
	jne 242b
	sub r8, 632
	sub r9, 1
	jne 241b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
243:
	mov r10d, 20
244:
	add rdx, QWORD PTR [r8+1952]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+4512], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 244b
	sub r8, 632
	sub r9, 1
	jne 243b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
245:
	mov r10d, 20
246:
	add rdx, QWORD PTR [r8+5152]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+5792], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 246b
	sub r8, 632
	sub r9, 1
	jne 245b
	mov r13d, 2
247:
	cmp r13, 2
	je 248f
	mov r8, rbx
	add r8, 3232
	mov r9, rbx
	add r9, 2592
	mov r11, rbx
	add r11, 3872
	jmp 249f
248:
	mov r8, rbx
	add r8, 2592
	mov r9, rbx
	add r9, 2592
	mov r11, rbx
	add r11, 3232
249:
	call {vg_ifma_mont_mul_4096}
	sub r13, 1
	jne 247b
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1952]
	vmovdqu64 YMMWORD PTR [rbx+672], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1984]
	vmovdqu64 YMMWORD PTR [rbx+704], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2016]
	vmovdqu64 YMMWORD PTR [rbx+736], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2048]
	vmovdqu64 YMMWORD PTR [rbx+768], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2080]
	vmovdqu64 YMMWORD PTR [rbx+800], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2112]
	vmovdqu64 YMMWORD PTR [rbx+832], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2144]
	vmovdqu64 YMMWORD PTR [rbx+864], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2176]
	vmovdqu64 YMMWORD PTR [rbx+896], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2208]
	vmovdqu64 YMMWORD PTR [rbx+928], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2240]
	vmovdqu64 YMMWORD PTR [rbx+960], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2272]
	vmovdqu64 YMMWORD PTR [rbx+992], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2304]
	vmovdqu64 YMMWORD PTR [rbx+1024], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2336]
	vmovdqu64 YMMWORD PTR [rbx+1056], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2368]
	vmovdqu64 YMMWORD PTR [rbx+1088], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2400]
	vmovdqu64 YMMWORD PTR [rbx+1120], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2432]
	vmovdqu64 YMMWORD PTR [rbx+1152], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2464]
	vmovdqu64 YMMWORD PTR [rbx+1184], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2496]
	vmovdqu64 YMMWORD PTR [rbx+1216], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2528]
	vmovdqu64 YMMWORD PTR [rbx+1248], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+2560]
	vmovdqu64 YMMWORD PTR [rbx+1280], ymm0
	xor eax, eax
	mov QWORD PTR [rbx+6448], rax
	mov r15d, 64
250:
	test r15, r15
	je 251f
	mov rax, r15
	sub rax, 1
	mov rcx, QWORD PTR [rdi+rax*8+12928]
	mov QWORD PTR [rbx+6432], rcx
	mov r14d, 32
	jmp 252f
251:
	mov r14d, 1
252:
253:
	mov r13d, 3
254:
	test r15, r15
	je 255f
	cmp r13, 1
	je 257f
	mov r8, rbx
	add r8, 672
	mov r9, rbx
	add r9, 672
	mov r11, rbx
	add r11, 672
	jmp 258f
257:
	mov rdx, QWORD PTR [rbx+6432]
	shr rdx, 62
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
	vpxorq ymm10, ymm10, ymm10
	vpxorq ymm11, ymm11, ymm11
	vpxorq ymm12, ymm12, ymm12
	vpxorq ymm13, ymm13, ymm13
	vpxorq ymm14, ymm14, ymm14
	vpxorq ymm15, ymm15, ymm15
	vpxorq ymm16, ymm16, ymm16
	vpxorq ymm17, ymm17, ymm17
	vpxorq ymm18, ymm18, ymm18
	vpxorq ymm19, ymm19, ymm19
	mov rax, rdx
	xor rax, 0
	cmp rax, 1
	sbb rax, rax
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vmovdqu64 ymm21, YMMWORD PTR [rbx+1952]
	vpternlogq ymm0, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+1984]
	vpternlogq ymm1, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2016]
	vpternlogq ymm2, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2048]
	vpternlogq ymm3, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2080]
	vpternlogq ymm4, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2112]
	vpternlogq ymm5, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2144]
	vpternlogq ymm6, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2176]
	vpternlogq ymm7, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2208]
	vpternlogq ymm8, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2240]
	vpternlogq ymm9, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2272]
	vpternlogq ymm10, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2304]
	vpternlogq ymm11, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2336]
	vpternlogq ymm12, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2368]
	vpternlogq ymm13, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2400]
	vpternlogq ymm14, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2432]
	vpternlogq ymm15, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2464]
	vpternlogq ymm16, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2496]
	vpternlogq ymm17, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2528]
	vpternlogq ymm18, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2560]
	vpternlogq ymm19, ymm21, ymm20, 248
	mov rax, rdx
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2592]
	vpternlogq ymm0, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2624]
	vpternlogq ymm1, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2656]
	vpternlogq ymm2, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2688]
	vpternlogq ymm3, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2720]
	vpternlogq ymm4, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2752]
	vpternlogq ymm5, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2784]
	vpternlogq ymm6, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2816]
	vpternlogq ymm7, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2848]
	vpternlogq ymm8, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2880]
	vpternlogq ymm9, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2912]
	vpternlogq ymm10, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2944]
	vpternlogq ymm11, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+2976]
	vpternlogq ymm12, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3008]
	vpternlogq ymm13, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3040]
	vpternlogq ymm14, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3072]
	vpternlogq ymm15, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3104]
	vpternlogq ymm16, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3136]
	vpternlogq ymm17, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3168]
	vpternlogq ymm18, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3200]
	vpternlogq ymm19, ymm21, ymm20, 248
	mov rax, rdx
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3232]
	vpternlogq ymm0, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3264]
	vpternlogq ymm1, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3296]
	vpternlogq ymm2, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3328]
	vpternlogq ymm3, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3360]
	vpternlogq ymm4, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3392]
	vpternlogq ymm5, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3424]
	vpternlogq ymm6, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3456]
	vpternlogq ymm7, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3488]
	vpternlogq ymm8, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3520]
	vpternlogq ymm9, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3552]
	vpternlogq ymm10, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3584]
	vpternlogq ymm11, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3616]
	vpternlogq ymm12, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3648]
	vpternlogq ymm13, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3680]
	vpternlogq ymm14, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3712]
	vpternlogq ymm15, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3744]
	vpternlogq ymm16, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3776]
	vpternlogq ymm17, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3808]
	vpternlogq ymm18, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3840]
	vpternlogq ymm19, ymm21, ymm20, 248
	mov rax, rdx
	xor rax, 3
	cmp rax, 1
	sbb rax, rax
	vmovq xmm20, rax
	vpbroadcastq ymm20, xmm20
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3872]
	vpternlogq ymm0, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3904]
	vpternlogq ymm1, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3936]
	vpternlogq ymm2, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+3968]
	vpternlogq ymm3, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4000]
	vpternlogq ymm4, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4032]
	vpternlogq ymm5, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4064]
	vpternlogq ymm6, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4096]
	vpternlogq ymm7, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4128]
	vpternlogq ymm8, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4160]
	vpternlogq ymm9, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4192]
	vpternlogq ymm10, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4224]
	vpternlogq ymm11, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4256]
	vpternlogq ymm12, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4288]
	vpternlogq ymm13, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4320]
	vpternlogq ymm14, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4352]
	vpternlogq ymm15, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4384]
	vpternlogq ymm16, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4416]
	vpternlogq ymm17, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4448]
	vpternlogq ymm18, ymm21, ymm20, 248
	vmovdqu64 ymm21, YMMWORD PTR [rbx+4480]
	vpternlogq ymm19, ymm21, ymm20, 248
	vmovdqu64 YMMWORD PTR [rbx+1312], ymm0
	vmovdqu64 YMMWORD PTR [rbx+1344], ymm1
	vmovdqu64 YMMWORD PTR [rbx+1376], ymm2
	vmovdqu64 YMMWORD PTR [rbx+1408], ymm3
	vmovdqu64 YMMWORD PTR [rbx+1440], ymm4
	vmovdqu64 YMMWORD PTR [rbx+1472], ymm5
	vmovdqu64 YMMWORD PTR [rbx+1504], ymm6
	vmovdqu64 YMMWORD PTR [rbx+1536], ymm7
	vmovdqu64 YMMWORD PTR [rbx+1568], ymm8
	vmovdqu64 YMMWORD PTR [rbx+1600], ymm9
	vmovdqu64 YMMWORD PTR [rbx+1632], ymm10
	vmovdqu64 YMMWORD PTR [rbx+1664], ymm11
	vmovdqu64 YMMWORD PTR [rbx+1696], ymm12
	vmovdqu64 YMMWORD PTR [rbx+1728], ymm13
	vmovdqu64 YMMWORD PTR [rbx+1760], ymm14
	vmovdqu64 YMMWORD PTR [rbx+1792], ymm15
	vmovdqu64 YMMWORD PTR [rbx+1824], ymm16
	vmovdqu64 YMMWORD PTR [rbx+1856], ymm17
	vmovdqu64 YMMWORD PTR [rbx+1888], ymm18
	vmovdqu64 YMMWORD PTR [rbx+1920], ymm19
	mov r8, rbx
	add r8, 672
	mov r9, rbx
	add r9, 1312
	mov r11, rbx
	add r11, 672
258:
	jmp 256f
255:
	mov r8, rbx
	add r8, 672
	mov r9, rbx
	add r9, 672
	mov r11, rbx
	add r11, 672
256:
	call {vg_ifma_mont_mul_4096}
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 20
259:
	vmovdqu64 ymm2, YMMWORD PTR [r8+672]
	vmovdqu64 ymm3, YMMWORD PTR [r8+5152]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+5792]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 259b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rdx, 1
	sbb rdx, rdx
	cmp rax, 1
	sbb rax, rax
	or rdx, rax
	test r15, r15
	je 260f
	cmp r13, 1
	je 262f
	mov rcx, QWORD PTR [rbx+6448]
	or rcx, rdx
	mov QWORD PTR [rbx+6448], rcx
	jmp 263f
262:
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 20
264:
	vmovdqu64 ymm2, YMMWORD PTR [r8+672]
	vmovdqu64 ymm3, YMMWORD PTR [r8+1952]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+4512]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 264b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw ecx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rcx, 1
	sbb rcx, rcx
	cmp rax, 1
	sbb rax, rax
	or rcx, rax
	or rdx, rcx
	mov rcx, QWORD PTR [rbx+6448]
	mov rax, QWORD PTR [rbx+6432]
	shr rax, 62
	cmp rax, 1
	sbb rax, rax
	and rcx, rax
	xor rax, -1
	and rdx, rax
	or rcx, rdx
	mov QWORD PTR [rbx+6448], rcx
263:
	jmp 261f
260:
	cmp r13, 3
	je 265f
	cmp r13, 2
	je 267f
	movabs rax, 1229782938247303441
	and rax, QWORD PTR [rdi+13440]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+6448]
	or rcx, rdx
	mov QWORD PTR [rbx+6448], rcx
	jmp 268f
267:
	movabs rax, -7378697629483820647
	and rax, QWORD PTR [rdi+13440]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+6448]
	or rcx, rdx
	mov QWORD PTR [rbx+6448], rcx
268:
	jmp 266f
265:
	movabs rax, -2459565876494606883
	and rax, QWORD PTR [rdi+13440]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+6448]
	or rcx, rdx
	mov QWORD PTR [rbx+6448], rcx
266:
261:
	sub r13, 1
	jne 254b
	mov rax, QWORD PTR [rbx+6432]
	shl rax, 2
	mov QWORD PTR [rbx+6432], rax
	sub r14, 1
	jne 253b
	sub r15, 1
	cmp r15, -1
	jne 250b
	vzeroupper
	mov rax, QWORD PTR [rbx+6448]
	and rax, 1
	mov r15, QWORD PTR [rsp]
	mov r14, QWORD PTR [rsp+8]
	mov r13, QWORD PTR [rsp+16]
	mov r12, QWORD PTR [rsp+24]
	mov rbp, QWORD PTR [rsp+32]
	mov rbx, QWORD PTR [rsp+40]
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
29:
	jmp 27f
26:
	push rbx
	.cfi_def_cfa_offset 16
	push rbp
	.cfi_def_cfa_offset 24
	push r12
	.cfi_def_cfa_offset 32
	push r13
	.cfi_def_cfa_offset 40
	push r14
	.cfi_def_cfa_offset 48
	push r15
	.cfi_def_cfa_offset 56
	mov rbx, rdi
	add rbx, 3456
	add rbx, 63
	and rbx, -64
	movabs r12, 4503599627370495
	mov rsi, rdi
	add rsi, 256
	mov r11, rbx
	add r11, 0
	call {vg_ifma_to52_3072}
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [rbx+480], rax
	mov QWORD PTR [rbx+488], rax
	mov QWORD PTR [rbx+496], rax
	mov QWORD PTR [rbx+504], rax
	mov rsi, rdi
	add rsi, 2256
	mov r11, rbx
	add r11, 1952
	call {vg_ifma_to52_3072}
	mov rsi, rdi
	add rsi, 10256
	mov r11, rbx
	add r11, 1472
	call {vg_ifma_to52_3072}
	mov r13d, 48
269:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
270:
	mov r10d, 15
271:
	add rdx, QWORD PTR [r8+1952]
	add rdx, QWORD PTR [r8+1952]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+512], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 271b
	sub r8, 472
	sub r9, 1
	jne 270b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
272:
	mov r10d, 15
273:
	mov rax, QWORD PTR [r8+512]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+1952], rax
	add r8, 32
	sub r10, 1
	jne 273b
	sub r8, 472
	sub r9, 1
	jne 272b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 15
274:
	mov rax, QWORD PTR [r8+1952]
	mov rcx, QWORD PTR [r8+512]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1952], rax
	mov rax, QWORD PTR [r8+1960]
	mov rcx, QWORD PTR [r8+520]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1960], rax
	mov rax, QWORD PTR [r8+1968]
	mov rcx, QWORD PTR [r8+528]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1968], rax
	mov rax, QWORD PTR [r8+1976]
	mov rcx, QWORD PTR [r8+536]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1976], rax
	add r8, 32
	sub r9, 1
	jne 274b
	sub r13, 1
	jne 269b
	mov r13d, 48
275:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
276:
	mov r10d, 15
277:
	add rdx, QWORD PTR [r8+1472]
	add rdx, QWORD PTR [r8+1472]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+512], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 277b
	sub r8, 472
	sub r9, 1
	jne 276b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
278:
	mov r10d, 15
279:
	mov rax, QWORD PTR [r8+512]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+1472], rax
	add r8, 32
	sub r10, 1
	jne 279b
	sub r8, 472
	sub r9, 1
	jne 278b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 15
280:
	mov rax, QWORD PTR [r8+1472]
	mov rcx, QWORD PTR [r8+512]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1472], rax
	mov rax, QWORD PTR [r8+1480]
	mov rcx, QWORD PTR [r8+520]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1480], rax
	mov rax, QWORD PTR [r8+1488]
	mov rcx, QWORD PTR [r8+528]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1488], rax
	mov rax, QWORD PTR [r8+1496]
	mov rcx, QWORD PTR [r8+536]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1496], rax
	add r8, 32
	sub r9, 1
	jne 280b
	sub r13, 1
	jne 275b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
281:
	mov r10d, 15
282:
	mov rax, QWORD PTR [r8]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8+1472]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+3872], rax
	add r8, 32
	sub r10, 1
	jne 282b
	sub r8, 472
	sub r9, 1
	jne 281b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
283:
	mov r10d, 15
284:
	add rdx, QWORD PTR [r8+1472]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+3392], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 284b
	sub r8, 472
	sub r9, 1
	jne 283b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
285:
	mov r10d, 15
286:
	add rdx, QWORD PTR [r8+3872]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+4352], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 286b
	sub r8, 472
	sub r9, 1
	jne 285b
	mov r13d, 2
287:
	cmp r13, 2
	je 288f
	mov r8, rbx
	add r8, 2432
	mov r9, rbx
	add r9, 1952
	mov r11, rbx
	add r11, 2912
	jmp 289f
288:
	mov r8, rbx
	add r8, 1952
	mov r9, rbx
	add r9, 1952
	mov r11, rbx
	add r11, 2432
289:
	call {vg_ifma_mont_mul_3072}
	sub r13, 1
	jne 287b
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1472]
	vmovdqu64 YMMWORD PTR [rbx+512], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1504]
	vmovdqu64 YMMWORD PTR [rbx+544], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1536]
	vmovdqu64 YMMWORD PTR [rbx+576], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1568]
	vmovdqu64 YMMWORD PTR [rbx+608], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1600]
	vmovdqu64 YMMWORD PTR [rbx+640], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1632]
	vmovdqu64 YMMWORD PTR [rbx+672], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1664]
	vmovdqu64 YMMWORD PTR [rbx+704], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1696]
	vmovdqu64 YMMWORD PTR [rbx+736], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1728]
	vmovdqu64 YMMWORD PTR [rbx+768], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1760]
	vmovdqu64 YMMWORD PTR [rbx+800], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1792]
	vmovdqu64 YMMWORD PTR [rbx+832], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1824]
	vmovdqu64 YMMWORD PTR [rbx+864], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1856]
	vmovdqu64 YMMWORD PTR [rbx+896], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1888]
	vmovdqu64 YMMWORD PTR [rbx+928], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1920]
	vmovdqu64 YMMWORD PTR [rbx+960], ymm0
	xor eax, eax
	mov QWORD PTR [rbx+4848], rax
	mov r15d, 48
290:
	test r15, r15
	je 291f
	mov rax, r15
	sub rax, 1
	mov rcx, QWORD PTR [rdi+rax*8+9856]
	mov QWORD PTR [rbx+4832], rcx
	mov r14d, 32
	jmp 292f
291:
	mov r14d, 1
292:
293:
	mov r13d, 3
294:
	test r15, r15
	je 295f
	cmp r13, 1
	je 297f
	mov r8, rbx
	add r8, 512
	mov r9, rbx
	add r9, 512
	mov r11, rbx
	add r11, 512
	jmp 298f
297:
	mov rdx, QWORD PTR [rbx+4832]
	shr rdx, 62
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
	vpxorq ymm10, ymm10, ymm10
	vpxorq ymm11, ymm11, ymm11
	vpxorq ymm12, ymm12, ymm12
	vpxorq ymm13, ymm13, ymm13
	vpxorq ymm14, ymm14, ymm14
	mov rax, rdx
	xor rax, 0
	cmp rax, 1
	sbb rax, rax
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1472]
	vpternlogq ymm0, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1504]
	vpternlogq ymm1, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1536]
	vpternlogq ymm2, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1568]
	vpternlogq ymm3, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1600]
	vpternlogq ymm4, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1632]
	vpternlogq ymm5, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1664]
	vpternlogq ymm6, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1696]
	vpternlogq ymm7, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1728]
	vpternlogq ymm8, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1760]
	vpternlogq ymm9, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1792]
	vpternlogq ymm10, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1824]
	vpternlogq ymm11, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1856]
	vpternlogq ymm12, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1888]
	vpternlogq ymm13, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1920]
	vpternlogq ymm14, ymm16, ymm15, 248
	mov rax, rdx
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1952]
	vpternlogq ymm0, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+1984]
	vpternlogq ymm1, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2016]
	vpternlogq ymm2, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2048]
	vpternlogq ymm3, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2080]
	vpternlogq ymm4, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2112]
	vpternlogq ymm5, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2144]
	vpternlogq ymm6, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2176]
	vpternlogq ymm7, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2208]
	vpternlogq ymm8, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2240]
	vpternlogq ymm9, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2272]
	vpternlogq ymm10, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2304]
	vpternlogq ymm11, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2336]
	vpternlogq ymm12, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2368]
	vpternlogq ymm13, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2400]
	vpternlogq ymm14, ymm16, ymm15, 248
	mov rax, rdx
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2432]
	vpternlogq ymm0, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2464]
	vpternlogq ymm1, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2496]
	vpternlogq ymm2, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2528]
	vpternlogq ymm3, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2560]
	vpternlogq ymm4, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2592]
	vpternlogq ymm5, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2624]
	vpternlogq ymm6, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2656]
	vpternlogq ymm7, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2688]
	vpternlogq ymm8, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2720]
	vpternlogq ymm9, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2752]
	vpternlogq ymm10, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2784]
	vpternlogq ymm11, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2816]
	vpternlogq ymm12, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2848]
	vpternlogq ymm13, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2880]
	vpternlogq ymm14, ymm16, ymm15, 248
	mov rax, rdx
	xor rax, 3
	cmp rax, 1
	sbb rax, rax
	vmovq xmm15, rax
	vpbroadcastq ymm15, xmm15
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2912]
	vpternlogq ymm0, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2944]
	vpternlogq ymm1, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+2976]
	vpternlogq ymm2, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3008]
	vpternlogq ymm3, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3040]
	vpternlogq ymm4, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3072]
	vpternlogq ymm5, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3104]
	vpternlogq ymm6, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3136]
	vpternlogq ymm7, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3168]
	vpternlogq ymm8, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3200]
	vpternlogq ymm9, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3232]
	vpternlogq ymm10, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3264]
	vpternlogq ymm11, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3296]
	vpternlogq ymm12, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3328]
	vpternlogq ymm13, ymm16, ymm15, 248
	vmovdqu64 ymm16, YMMWORD PTR [rbx+3360]
	vpternlogq ymm14, ymm16, ymm15, 248
	vmovdqu64 YMMWORD PTR [rbx+992], ymm0
	vmovdqu64 YMMWORD PTR [rbx+1024], ymm1
	vmovdqu64 YMMWORD PTR [rbx+1056], ymm2
	vmovdqu64 YMMWORD PTR [rbx+1088], ymm3
	vmovdqu64 YMMWORD PTR [rbx+1120], ymm4
	vmovdqu64 YMMWORD PTR [rbx+1152], ymm5
	vmovdqu64 YMMWORD PTR [rbx+1184], ymm6
	vmovdqu64 YMMWORD PTR [rbx+1216], ymm7
	vmovdqu64 YMMWORD PTR [rbx+1248], ymm8
	vmovdqu64 YMMWORD PTR [rbx+1280], ymm9
	vmovdqu64 YMMWORD PTR [rbx+1312], ymm10
	vmovdqu64 YMMWORD PTR [rbx+1344], ymm11
	vmovdqu64 YMMWORD PTR [rbx+1376], ymm12
	vmovdqu64 YMMWORD PTR [rbx+1408], ymm13
	vmovdqu64 YMMWORD PTR [rbx+1440], ymm14
	mov r8, rbx
	add r8, 512
	mov r9, rbx
	add r9, 992
	mov r11, rbx
	add r11, 512
298:
	jmp 296f
295:
	mov r8, rbx
	add r8, 512
	mov r9, rbx
	add r9, 512
	mov r11, rbx
	add r11, 512
296:
	call {vg_ifma_mont_mul_3072}
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 15
299:
	vmovdqu64 ymm2, YMMWORD PTR [r8+512]
	vmovdqu64 ymm3, YMMWORD PTR [r8+3872]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+4352]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 299b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rdx, 1
	sbb rdx, rdx
	cmp rax, 1
	sbb rax, rax
	or rdx, rax
	test r15, r15
	je 2100f
	cmp r13, 1
	je 2102f
	mov rcx, QWORD PTR [rbx+4848]
	or rcx, rdx
	mov QWORD PTR [rbx+4848], rcx
	jmp 2103f
2102:
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 15
2104:
	vmovdqu64 ymm2, YMMWORD PTR [r8+512]
	vmovdqu64 ymm3, YMMWORD PTR [r8+1472]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+3392]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 2104b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw ecx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rcx, 1
	sbb rcx, rcx
	cmp rax, 1
	sbb rax, rax
	or rcx, rax
	or rdx, rcx
	mov rcx, QWORD PTR [rbx+4848]
	mov rax, QWORD PTR [rbx+4832]
	shr rax, 62
	cmp rax, 1
	sbb rax, rax
	and rcx, rax
	xor rax, -1
	and rdx, rax
	or rcx, rdx
	mov QWORD PTR [rbx+4848], rcx
2103:
	jmp 2101f
2100:
	cmp r13, 3
	je 2105f
	cmp r13, 2
	je 2107f
	movabs rax, 1229782938247303441
	and rax, QWORD PTR [rdi+10240]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+4848]
	or rcx, rdx
	mov QWORD PTR [rbx+4848], rcx
	jmp 2108f
2107:
	movabs rax, -7378697629483820647
	and rax, QWORD PTR [rdi+10240]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+4848]
	or rcx, rdx
	mov QWORD PTR [rbx+4848], rcx
2108:
	jmp 2106f
2105:
	movabs rax, -2459565876494606883
	and rax, QWORD PTR [rdi+10240]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+4848]
	or rcx, rdx
	mov QWORD PTR [rbx+4848], rcx
2106:
2101:
	sub r13, 1
	jne 294b
	mov rax, QWORD PTR [rbx+4832]
	shl rax, 2
	mov QWORD PTR [rbx+4832], rax
	sub r14, 1
	jne 293b
	sub r15, 1
	cmp r15, -1
	jne 290b
	vzeroupper
	mov rax, QWORD PTR [rbx+4848]
	and rax, 1
	mov r15, QWORD PTR [rsp]
	mov r14, QWORD PTR [rsp+8]
	mov r13, QWORD PTR [rsp+16]
	mov r12, QWORD PTR [rsp+24]
	mov rbp, QWORD PTR [rsp+32]
	mov rbx, QWORD PTR [rsp+40]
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
27:
	jmp 25f
24:
	push rbx
	.cfi_def_cfa_offset 16
	push rbp
	.cfi_def_cfa_offset 24
	push r12
	.cfi_def_cfa_offset 32
	push r13
	.cfi_def_cfa_offset 40
	push r14
	.cfi_def_cfa_offset 48
	push r15
	.cfi_def_cfa_offset 56
	mov rbx, rdi
	add rbx, 2432
	add rbx, 63
	and rbx, -64
	movabs r12, 4503599627370495
	mov rsi, rdi
	add rsi, 256
	mov r11, rbx
	add r11, 0
	call {vg_ifma_to52_2048}
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [rbx+320], rax
	mov QWORD PTR [rbx+328], rax
	mov QWORD PTR [rbx+336], rax
	mov QWORD PTR [rbx+344], rax
	mov rsi, rdi
	add rsi, 1616
	mov r11, rbx
	add r11, 1312
	call {vg_ifma_to52_2048}
	mov rsi, rdi
	add rsi, 7056
	mov r11, rbx
	add r11, 992
	call {vg_ifma_to52_2048}
	mov r13d, 32
2109:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2110:
	mov r10d, 10
2111:
	add rdx, QWORD PTR [r8+1312]
	add rdx, QWORD PTR [r8+1312]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+352], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2111b
	sub r8, 312
	sub r9, 1
	jne 2110b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2112:
	mov r10d, 10
2113:
	mov rax, QWORD PTR [r8+352]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+1312], rax
	add r8, 32
	sub r10, 1
	jne 2113b
	sub r8, 312
	sub r9, 1
	jne 2112b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 10
2114:
	mov rax, QWORD PTR [r8+1312]
	mov rcx, QWORD PTR [r8+352]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1312], rax
	mov rax, QWORD PTR [r8+1320]
	mov rcx, QWORD PTR [r8+360]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1320], rax
	mov rax, QWORD PTR [r8+1328]
	mov rcx, QWORD PTR [r8+368]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1328], rax
	mov rax, QWORD PTR [r8+1336]
	mov rcx, QWORD PTR [r8+376]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1336], rax
	add r8, 32
	sub r9, 1
	jne 2114b
	sub r13, 1
	jne 2109b
	mov r13d, 32
2115:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2116:
	mov r10d, 10
2117:
	add rdx, QWORD PTR [r8+992]
	add rdx, QWORD PTR [r8+992]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+352], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2117b
	sub r8, 312
	sub r9, 1
	jne 2116b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2118:
	mov r10d, 10
2119:
	mov rax, QWORD PTR [r8+352]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+992], rax
	add r8, 32
	sub r10, 1
	jne 2119b
	sub r8, 312
	sub r9, 1
	jne 2118b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 10
2120:
	mov rax, QWORD PTR [r8+992]
	mov rcx, QWORD PTR [r8+352]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+992], rax
	mov rax, QWORD PTR [r8+1000]
	mov rcx, QWORD PTR [r8+360]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1000], rax
	mov rax, QWORD PTR [r8+1008]
	mov rcx, QWORD PTR [r8+368]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1008], rax
	mov rax, QWORD PTR [r8+1016]
	mov rcx, QWORD PTR [r8+376]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1016], rax
	add r8, 32
	sub r9, 1
	jne 2120b
	sub r13, 1
	jne 2115b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2121:
	mov r10d, 10
2122:
	mov rax, QWORD PTR [r8]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8+992]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+2592], rax
	add r8, 32
	sub r10, 1
	jne 2122b
	sub r8, 312
	sub r9, 1
	jne 2121b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2123:
	mov r10d, 10
2124:
	add rdx, QWORD PTR [r8+992]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+2272], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2124b
	sub r8, 312
	sub r9, 1
	jne 2123b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2125:
	mov r10d, 10
2126:
	add rdx, QWORD PTR [r8+2592]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+2912], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2126b
	sub r8, 312
	sub r9, 1
	jne 2125b
	mov r13d, 2
2127:
	cmp r13, 2
	je 2128f
	mov r8, rbx
	add r8, 1632
	mov r9, rbx
	add r9, 1312
	mov r11, rbx
	add r11, 1952
	jmp 2129f
2128:
	mov r8, rbx
	add r8, 1312
	mov r9, rbx
	add r9, 1312
	mov r11, rbx
	add r11, 1632
2129:
	call {vg_ifma_mont_mul_2048}
	sub r13, 1
	jne 2127b
	vmovdqu64 ymm0, YMMWORD PTR [rbx+992]
	vmovdqu64 YMMWORD PTR [rbx+352], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1024]
	vmovdqu64 YMMWORD PTR [rbx+384], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1056]
	vmovdqu64 YMMWORD PTR [rbx+416], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1088]
	vmovdqu64 YMMWORD PTR [rbx+448], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1120]
	vmovdqu64 YMMWORD PTR [rbx+480], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1152]
	vmovdqu64 YMMWORD PTR [rbx+512], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1184]
	vmovdqu64 YMMWORD PTR [rbx+544], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1216]
	vmovdqu64 YMMWORD PTR [rbx+576], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1248]
	vmovdqu64 YMMWORD PTR [rbx+608], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1280]
	vmovdqu64 YMMWORD PTR [rbx+640], ymm0
	xor eax, eax
	mov QWORD PTR [rbx+3248], rax
	mov r15d, 32
2130:
	test r15, r15
	je 2131f
	mov rax, r15
	sub rax, 1
	mov rcx, QWORD PTR [rdi+rax*8+6784]
	mov QWORD PTR [rbx+3232], rcx
	mov r14d, 32
	jmp 2132f
2131:
	mov r14d, 1
2132:
2133:
	mov r13d, 3
2134:
	test r15, r15
	je 2135f
	cmp r13, 1
	je 2137f
	mov r8, rbx
	add r8, 352
	mov r9, rbx
	add r9, 352
	mov r11, rbx
	add r11, 352
	jmp 2138f
2137:
	mov rdx, QWORD PTR [rbx+3232]
	shr rdx, 62
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
	mov rax, rdx
	xor rax, 0
	cmp rax, 1
	sbb rax, rax
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vmovdqu64 ymm11, YMMWORD PTR [rbx+992]
	vpternlogq ymm0, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1024]
	vpternlogq ymm1, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1056]
	vpternlogq ymm2, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1088]
	vpternlogq ymm3, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1120]
	vpternlogq ymm4, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1152]
	vpternlogq ymm5, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1184]
	vpternlogq ymm6, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1216]
	vpternlogq ymm7, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1248]
	vpternlogq ymm8, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1280]
	vpternlogq ymm9, ymm11, ymm10, 248
	mov rax, rdx
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1312]
	vpternlogq ymm0, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1344]
	vpternlogq ymm1, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1376]
	vpternlogq ymm2, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1408]
	vpternlogq ymm3, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1440]
	vpternlogq ymm4, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1472]
	vpternlogq ymm5, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1504]
	vpternlogq ymm6, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1536]
	vpternlogq ymm7, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1568]
	vpternlogq ymm8, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1600]
	vpternlogq ymm9, ymm11, ymm10, 248
	mov rax, rdx
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1632]
	vpternlogq ymm0, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1664]
	vpternlogq ymm1, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1696]
	vpternlogq ymm2, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1728]
	vpternlogq ymm3, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1760]
	vpternlogq ymm4, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1792]
	vpternlogq ymm5, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1824]
	vpternlogq ymm6, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1856]
	vpternlogq ymm7, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1888]
	vpternlogq ymm8, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1920]
	vpternlogq ymm9, ymm11, ymm10, 248
	mov rax, rdx
	xor rax, 3
	cmp rax, 1
	sbb rax, rax
	vmovq xmm10, rax
	vpbroadcastq ymm10, xmm10
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1952]
	vpternlogq ymm0, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+1984]
	vpternlogq ymm1, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+2016]
	vpternlogq ymm2, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+2048]
	vpternlogq ymm3, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+2080]
	vpternlogq ymm4, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+2112]
	vpternlogq ymm5, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+2144]
	vpternlogq ymm6, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+2176]
	vpternlogq ymm7, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+2208]
	vpternlogq ymm8, ymm11, ymm10, 248
	vmovdqu64 ymm11, YMMWORD PTR [rbx+2240]
	vpternlogq ymm9, ymm11, ymm10, 248
	vmovdqu64 YMMWORD PTR [rbx+672], ymm0
	vmovdqu64 YMMWORD PTR [rbx+704], ymm1
	vmovdqu64 YMMWORD PTR [rbx+736], ymm2
	vmovdqu64 YMMWORD PTR [rbx+768], ymm3
	vmovdqu64 YMMWORD PTR [rbx+800], ymm4
	vmovdqu64 YMMWORD PTR [rbx+832], ymm5
	vmovdqu64 YMMWORD PTR [rbx+864], ymm6
	vmovdqu64 YMMWORD PTR [rbx+896], ymm7
	vmovdqu64 YMMWORD PTR [rbx+928], ymm8
	vmovdqu64 YMMWORD PTR [rbx+960], ymm9
	mov r8, rbx
	add r8, 352
	mov r9, rbx
	add r9, 672
	mov r11, rbx
	add r11, 352
2138:
	jmp 2136f
2135:
	mov r8, rbx
	add r8, 352
	mov r9, rbx
	add r9, 352
	mov r11, rbx
	add r11, 352
2136:
	call {vg_ifma_mont_mul_2048}
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 10
2139:
	vmovdqu64 ymm2, YMMWORD PTR [r8+352]
	vmovdqu64 ymm3, YMMWORD PTR [r8+2592]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+2912]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 2139b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rdx, 1
	sbb rdx, rdx
	cmp rax, 1
	sbb rax, rax
	or rdx, rax
	test r15, r15
	je 2140f
	cmp r13, 1
	je 2142f
	mov rcx, QWORD PTR [rbx+3248]
	or rcx, rdx
	mov QWORD PTR [rbx+3248], rcx
	jmp 2143f
2142:
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 10
2144:
	vmovdqu64 ymm2, YMMWORD PTR [r8+352]
	vmovdqu64 ymm3, YMMWORD PTR [r8+992]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+2272]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 2144b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw ecx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rcx, 1
	sbb rcx, rcx
	cmp rax, 1
	sbb rax, rax
	or rcx, rax
	or rdx, rcx
	mov rcx, QWORD PTR [rbx+3248]
	mov rax, QWORD PTR [rbx+3232]
	shr rax, 62
	cmp rax, 1
	sbb rax, rax
	and rcx, rax
	xor rax, -1
	and rdx, rax
	or rcx, rdx
	mov QWORD PTR [rbx+3248], rcx
2143:
	jmp 2141f
2140:
	cmp r13, 3
	je 2145f
	cmp r13, 2
	je 2147f
	movabs rax, 1229782938247303441
	and rax, QWORD PTR [rdi+7040]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+3248]
	or rcx, rdx
	mov QWORD PTR [rbx+3248], rcx
	jmp 2148f
2147:
	movabs rax, -7378697629483820647
	and rax, QWORD PTR [rdi+7040]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+3248]
	or rcx, rdx
	mov QWORD PTR [rbx+3248], rcx
2148:
	jmp 2146f
2145:
	movabs rax, -2459565876494606883
	and rax, QWORD PTR [rdi+7040]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+3248]
	or rcx, rdx
	mov QWORD PTR [rbx+3248], rcx
2146:
2141:
	sub r13, 1
	jne 2134b
	mov rax, QWORD PTR [rbx+3232]
	shl rax, 2
	mov QWORD PTR [rbx+3232], rax
	sub r14, 1
	jne 2133b
	sub r15, 1
	cmp r15, -1
	jne 2130b
	vzeroupper
	mov rax, QWORD PTR [rbx+3248]
	and rax, 1
	mov r15, QWORD PTR [rsp]
	mov r14, QWORD PTR [rsp+8]
	mov r13, QWORD PTR [rsp+16]
	mov r12, QWORD PTR [rsp+24]
	mov rbp, QWORD PTR [rsp+32]
	mov rbx, QWORD PTR [rsp+40]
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
25:
	jmp 23f
22:
	push rbx
	.cfi_def_cfa_offset 16
	push rbp
	.cfi_def_cfa_offset 24
	push r12
	.cfi_def_cfa_offset 32
	push r13
	.cfi_def_cfa_offset 40
	push r14
	.cfi_def_cfa_offset 48
	push r15
	.cfi_def_cfa_offset 56
	mov rbx, rdi
	add rbx, 1920
	add rbx, 63
	and rbx, -64
	movabs r12, 4503599627370495
	mov rsi, rdi
	add rsi, 256
	mov r11, rbx
	add r11, 0
	call {vg_ifma_to52_1536}
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [rbx+256], rax
	mov QWORD PTR [rbx+264], rax
	mov QWORD PTR [rbx+272], rax
	mov QWORD PTR [rbx+280], rax
	mov rsi, rdi
	add rsi, 1296
	mov r11, rbx
	add r11, 1056
	call {vg_ifma_to52_1536}
	mov rsi, rdi
	add rsi, 5456
	mov r11, rbx
	add r11, 800
	call {vg_ifma_to52_1536}
	mov r13d, 128
2149:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2150:
	mov r10d, 8
2151:
	add rdx, QWORD PTR [r8+1056]
	add rdx, QWORD PTR [r8+1056]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+288], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2151b
	sub r8, 248
	sub r9, 1
	jne 2150b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2152:
	mov r10d, 8
2153:
	mov rax, QWORD PTR [r8+288]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+1056], rax
	add r8, 32
	sub r10, 1
	jne 2153b
	sub r8, 248
	sub r9, 1
	jne 2152b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 8
2154:
	mov rax, QWORD PTR [r8+1056]
	mov rcx, QWORD PTR [r8+288]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1056], rax
	mov rax, QWORD PTR [r8+1064]
	mov rcx, QWORD PTR [r8+296]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1064], rax
	mov rax, QWORD PTR [r8+1072]
	mov rcx, QWORD PTR [r8+304]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1072], rax
	mov rax, QWORD PTR [r8+1080]
	mov rcx, QWORD PTR [r8+312]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+1080], rax
	add r8, 32
	sub r9, 1
	jne 2154b
	sub r13, 1
	jne 2149b
	mov r13d, 128
2155:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2156:
	mov r10d, 8
2157:
	add rdx, QWORD PTR [r8+800]
	add rdx, QWORD PTR [r8+800]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+288], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2157b
	sub r8, 248
	sub r9, 1
	jne 2156b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2158:
	mov r10d, 8
2159:
	mov rax, QWORD PTR [r8+288]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+800], rax
	add r8, 32
	sub r10, 1
	jne 2159b
	sub r8, 248
	sub r9, 1
	jne 2158b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 8
2160:
	mov rax, QWORD PTR [r8+800]
	mov rcx, QWORD PTR [r8+288]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+800], rax
	mov rax, QWORD PTR [r8+808]
	mov rcx, QWORD PTR [r8+296]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+808], rax
	mov rax, QWORD PTR [r8+816]
	mov rcx, QWORD PTR [r8+304]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+816], rax
	mov rax, QWORD PTR [r8+824]
	mov rcx, QWORD PTR [r8+312]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+824], rax
	add r8, 32
	sub r9, 1
	jne 2160b
	sub r13, 1
	jne 2155b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2161:
	mov r10d, 8
2162:
	mov rax, QWORD PTR [r8]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8+800]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+2080], rax
	add r8, 32
	sub r10, 1
	jne 2162b
	sub r8, 248
	sub r9, 1
	jne 2161b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2163:
	mov r10d, 8
2164:
	add rdx, QWORD PTR [r8+800]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+1824], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2164b
	sub r8, 248
	sub r9, 1
	jne 2163b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2165:
	mov r10d, 8
2166:
	add rdx, QWORD PTR [r8+2080]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+2336], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2166b
	sub r8, 248
	sub r9, 1
	jne 2165b
	mov r13d, 2
2167:
	cmp r13, 2
	je 2168f
	mov r8, rbx
	add r8, 1312
	mov r9, rbx
	add r9, 1056
	mov r11, rbx
	add r11, 1568
	jmp 2169f
2168:
	mov r8, rbx
	add r8, 1056
	mov r9, rbx
	add r9, 1056
	mov r11, rbx
	add r11, 1312
2169:
	call {vg_ifma_mont_mul_1536}
	sub r13, 1
	jne 2167b
	vmovdqu64 ymm0, YMMWORD PTR [rbx+800]
	vmovdqu64 YMMWORD PTR [rbx+288], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+832]
	vmovdqu64 YMMWORD PTR [rbx+320], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+864]
	vmovdqu64 YMMWORD PTR [rbx+352], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+896]
	vmovdqu64 YMMWORD PTR [rbx+384], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+928]
	vmovdqu64 YMMWORD PTR [rbx+416], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+960]
	vmovdqu64 YMMWORD PTR [rbx+448], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+992]
	vmovdqu64 YMMWORD PTR [rbx+480], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+1024]
	vmovdqu64 YMMWORD PTR [rbx+512], ymm0
	xor eax, eax
	mov QWORD PTR [rbx+2608], rax
	mov r15d, 24
2170:
	test r15, r15
	je 2171f
	mov rax, r15
	sub rax, 1
	mov rcx, QWORD PTR [rdi+rax*8+5248]
	mov QWORD PTR [rbx+2592], rcx
	mov r14d, 32
	jmp 2172f
2171:
	mov r14d, 1
2172:
2173:
	mov r13d, 3
2174:
	test r15, r15
	je 2175f
	cmp r13, 1
	je 2177f
	mov r8, rbx
	add r8, 288
	mov r9, rbx
	add r9, 288
	mov r11, rbx
	add r11, 288
	jmp 2178f
2177:
	mov rdx, QWORD PTR [rbx+2592]
	shr rdx, 62
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm6, ymm6, ymm6
	vpxorq ymm7, ymm7, ymm7
	mov rax, rdx
	xor rax, 0
	cmp rax, 1
	sbb rax, rax
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vmovdqu64 ymm9, YMMWORD PTR [rbx+800]
	vpternlogq ymm0, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+832]
	vpternlogq ymm1, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+864]
	vpternlogq ymm2, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+896]
	vpternlogq ymm3, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+928]
	vpternlogq ymm4, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+960]
	vpternlogq ymm5, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+992]
	vpternlogq ymm6, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1024]
	vpternlogq ymm7, ymm9, ymm8, 248
	mov rax, rdx
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1056]
	vpternlogq ymm0, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1088]
	vpternlogq ymm1, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1120]
	vpternlogq ymm2, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1152]
	vpternlogq ymm3, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1184]
	vpternlogq ymm4, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1216]
	vpternlogq ymm5, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1248]
	vpternlogq ymm6, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1280]
	vpternlogq ymm7, ymm9, ymm8, 248
	mov rax, rdx
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1312]
	vpternlogq ymm0, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1344]
	vpternlogq ymm1, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1376]
	vpternlogq ymm2, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1408]
	vpternlogq ymm3, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1440]
	vpternlogq ymm4, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1472]
	vpternlogq ymm5, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1504]
	vpternlogq ymm6, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1536]
	vpternlogq ymm7, ymm9, ymm8, 248
	mov rax, rdx
	xor rax, 3
	cmp rax, 1
	sbb rax, rax
	vmovq xmm8, rax
	vpbroadcastq ymm8, xmm8
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1568]
	vpternlogq ymm0, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1600]
	vpternlogq ymm1, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1632]
	vpternlogq ymm2, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1664]
	vpternlogq ymm3, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1696]
	vpternlogq ymm4, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1728]
	vpternlogq ymm5, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1760]
	vpternlogq ymm6, ymm9, ymm8, 248
	vmovdqu64 ymm9, YMMWORD PTR [rbx+1792]
	vpternlogq ymm7, ymm9, ymm8, 248
	vmovdqu64 YMMWORD PTR [rbx+544], ymm0
	vmovdqu64 YMMWORD PTR [rbx+576], ymm1
	vmovdqu64 YMMWORD PTR [rbx+608], ymm2
	vmovdqu64 YMMWORD PTR [rbx+640], ymm3
	vmovdqu64 YMMWORD PTR [rbx+672], ymm4
	vmovdqu64 YMMWORD PTR [rbx+704], ymm5
	vmovdqu64 YMMWORD PTR [rbx+736], ymm6
	vmovdqu64 YMMWORD PTR [rbx+768], ymm7
	mov r8, rbx
	add r8, 288
	mov r9, rbx
	add r9, 544
	mov r11, rbx
	add r11, 288
2178:
	jmp 2176f
2175:
	mov r8, rbx
	add r8, 288
	mov r9, rbx
	add r9, 288
	mov r11, rbx
	add r11, 288
2176:
	call {vg_ifma_mont_mul_1536}
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 8
2179:
	vmovdqu64 ymm2, YMMWORD PTR [r8+288]
	vmovdqu64 ymm3, YMMWORD PTR [r8+2080]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+2336]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 2179b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rdx, 1
	sbb rdx, rdx
	cmp rax, 1
	sbb rax, rax
	or rdx, rax
	test r15, r15
	je 2180f
	cmp r13, 1
	je 2182f
	mov rcx, QWORD PTR [rbx+2608]
	or rcx, rdx
	mov QWORD PTR [rbx+2608], rcx
	jmp 2183f
2182:
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 8
2184:
	vmovdqu64 ymm2, YMMWORD PTR [r8+288]
	vmovdqu64 ymm3, YMMWORD PTR [r8+800]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+1824]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 2184b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw ecx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rcx, 1
	sbb rcx, rcx
	cmp rax, 1
	sbb rax, rax
	or rcx, rax
	or rdx, rcx
	mov rcx, QWORD PTR [rbx+2608]
	mov rax, QWORD PTR [rbx+2592]
	shr rax, 62
	cmp rax, 1
	sbb rax, rax
	and rcx, rax
	xor rax, -1
	and rdx, rax
	or rcx, rdx
	mov QWORD PTR [rbx+2608], rcx
2183:
	jmp 2181f
2180:
	cmp r13, 3
	je 2185f
	cmp r13, 2
	je 2187f
	movabs rax, 1229782938247303441
	and rax, QWORD PTR [rdi+5440]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+2608]
	or rcx, rdx
	mov QWORD PTR [rbx+2608], rcx
	jmp 2188f
2187:
	movabs rax, -7378697629483820647
	and rax, QWORD PTR [rdi+5440]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+2608]
	or rcx, rdx
	mov QWORD PTR [rbx+2608], rcx
2188:
	jmp 2186f
2185:
	movabs rax, -2459565876494606883
	and rax, QWORD PTR [rdi+5440]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+2608]
	or rcx, rdx
	mov QWORD PTR [rbx+2608], rcx
2186:
2181:
	sub r13, 1
	jne 2174b
	mov rax, QWORD PTR [rbx+2592]
	shl rax, 2
	mov QWORD PTR [rbx+2592], rax
	sub r14, 1
	jne 2173b
	sub r15, 1
	cmp r15, -1
	jne 2170b
	vzeroupper
	mov rax, QWORD PTR [rbx+2608]
	and rax, 1
	mov r15, QWORD PTR [rsp]
	mov r14, QWORD PTR [rsp+8]
	mov r13, QWORD PTR [rsp+16]
	mov r12, QWORD PTR [rsp+24]
	mov rbp, QWORD PTR [rsp+32]
	mov rbx, QWORD PTR [rsp+40]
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
23:
	jmp 21f
20:
	push rbx
	.cfi_def_cfa_offset 16
	push rbp
	.cfi_def_cfa_offset 24
	push r12
	.cfi_def_cfa_offset 32
	push r13
	.cfi_def_cfa_offset 40
	push r14
	.cfi_def_cfa_offset 48
	push r15
	.cfi_def_cfa_offset 56
	mov rbx, rdi
	add rbx, 1408
	add rbx, 63
	and rbx, -64
	movabs r12, 4503599627370495
	mov rsi, rdi
	add rsi, 256
	mov r11, rbx
	add r11, 0
	call {vg_ifma_to52_1024}
	mov rax, QWORD PTR [rdi+56]
	and rax, r12
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov rsi, rdi
	add rsi, 976
	mov r11, rbx
	add r11, 672
	call {vg_ifma_to52_1024}
	mov rsi, rdi
	add rsi, 3856
	mov r11, rbx
	add r11, 512
	call {vg_ifma_to52_1024}
	mov r13d, 16
2189:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2190:
	mov r10d, 5
2191:
	add rdx, QWORD PTR [r8+672]
	add rdx, QWORD PTR [r8+672]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+192], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2191b
	sub r8, 152
	sub r9, 1
	jne 2190b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2192:
	mov r10d, 5
2193:
	mov rax, QWORD PTR [r8+192]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+672], rax
	add r8, 32
	sub r10, 1
	jne 2193b
	sub r8, 152
	sub r9, 1
	jne 2192b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 5
2194:
	mov rax, QWORD PTR [r8+672]
	mov rcx, QWORD PTR [r8+192]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+672], rax
	mov rax, QWORD PTR [r8+680]
	mov rcx, QWORD PTR [r8+200]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+680], rax
	mov rax, QWORD PTR [r8+688]
	mov rcx, QWORD PTR [r8+208]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+688], rax
	mov rax, QWORD PTR [r8+696]
	mov rcx, QWORD PTR [r8+216]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+696], rax
	add r8, 32
	sub r9, 1
	jne 2194b
	sub r13, 1
	jne 2189b
	mov r13d, 16
2195:
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2196:
	mov r10d, 5
2197:
	add rdx, QWORD PTR [r8+512]
	add rdx, QWORD PTR [r8+512]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+192], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2197b
	sub r8, 152
	sub r9, 1
	jne 2196b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2198:
	mov r10d, 5
2199:
	mov rax, QWORD PTR [r8+192]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+512], rax
	add r8, 32
	sub r10, 1
	jne 2199b
	sub r8, 152
	sub r9, 1
	jne 2198b
	cmp rdx, 1
	sbb rdx, rdx
	mov r8, rbx
	mov r9d, 5
2200:
	mov rax, QWORD PTR [r8+512]
	mov rcx, QWORD PTR [r8+192]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+512], rax
	mov rax, QWORD PTR [r8+520]
	mov rcx, QWORD PTR [r8+200]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+520], rax
	mov rax, QWORD PTR [r8+528]
	mov rcx, QWORD PTR [r8+208]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+528], rax
	mov rax, QWORD PTR [r8+536]
	mov rcx, QWORD PTR [r8+216]
	xor rcx, rax
	and rcx, rdx
	xor rax, rcx
	mov QWORD PTR [r8+536], rax
	add r8, 32
	sub r9, 1
	jne 2200b
	sub r13, 1
	jne 2195b
	mov edx, 1
	mov r8, rbx
	mov r9d, 4
2201:
	mov r10d, 5
2202:
	mov rax, QWORD PTR [r8]
	add rax, r12
	add rax, rdx
	sub rax, QWORD PTR [r8+512]
	mov rdx, rax
	shr rdx, 52
	and rax, r12
	mov QWORD PTR [r8+1312], rax
	add r8, 32
	sub r10, 1
	jne 2202b
	sub r8, 152
	sub r9, 1
	jne 2201b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2203:
	mov r10d, 5
2204:
	add rdx, QWORD PTR [r8+512]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+1152], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2204b
	sub r8, 152
	sub r9, 1
	jne 2203b
	xor edx, edx
	mov r8, rbx
	mov r9d, 4
2205:
	mov r10d, 5
2206:
	add rdx, QWORD PTR [r8+1312]
	add rdx, QWORD PTR [r8]
	mov rax, rdx
	and rax, r12
	mov QWORD PTR [r8+1472], rax
	shr rdx, 52
	add r8, 32
	sub r10, 1
	jne 2206b
	sub r8, 152
	sub r9, 1
	jne 2205b
	mov r13d, 2
2207:
	cmp r13, 2
	je 2208f
	mov r8, rbx
	add r8, 832
	mov r9, rbx
	add r9, 672
	mov r11, rbx
	add r11, 992
	jmp 2209f
2208:
	mov r8, rbx
	add r8, 672
	mov r9, rbx
	add r9, 672
	mov r11, rbx
	add r11, 832
2209:
	call {vg_ifma_mont_mul_1024}
	sub r13, 1
	jne 2207b
	vmovdqu64 ymm0, YMMWORD PTR [rbx+512]
	vmovdqu64 YMMWORD PTR [rbx+192], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+544]
	vmovdqu64 YMMWORD PTR [rbx+224], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+576]
	vmovdqu64 YMMWORD PTR [rbx+256], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+608]
	vmovdqu64 YMMWORD PTR [rbx+288], ymm0
	vmovdqu64 ymm0, YMMWORD PTR [rbx+640]
	vmovdqu64 YMMWORD PTR [rbx+320], ymm0
	xor eax, eax
	mov QWORD PTR [rbx+1648], rax
	mov r15d, 16
2210:
	test r15, r15
	je 2211f
	mov rax, r15
	sub rax, 1
	mov rcx, QWORD PTR [rdi+rax*8+3712]
	mov QWORD PTR [rbx+1632], rcx
	mov r14d, 32
	jmp 2212f
2211:
	mov r14d, 1
2212:
2213:
	mov r13d, 3
2214:
	test r15, r15
	je 2215f
	cmp r13, 1
	je 2217f
	mov r8, rbx
	add r8, 192
	mov r9, rbx
	add r9, 192
	mov r11, rbx
	add r11, 192
	jmp 2218f
2217:
	mov rdx, QWORD PTR [rbx+1632]
	shr rdx, 62
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm2, ymm2, ymm2
	vpxorq ymm3, ymm3, ymm3
	vpxorq ymm4, ymm4, ymm4
	mov rax, rdx
	xor rax, 0
	cmp rax, 1
	sbb rax, rax
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vmovdqu64 ymm6, YMMWORD PTR [rbx+512]
	vpternlogq ymm0, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+544]
	vpternlogq ymm1, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+576]
	vpternlogq ymm2, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+608]
	vpternlogq ymm3, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+640]
	vpternlogq ymm4, ymm6, ymm5, 248
	mov rax, rdx
	xor rax, 1
	cmp rax, 1
	sbb rax, rax
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vmovdqu64 ymm6, YMMWORD PTR [rbx+672]
	vpternlogq ymm0, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+704]
	vpternlogq ymm1, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+736]
	vpternlogq ymm2, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+768]
	vpternlogq ymm3, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+800]
	vpternlogq ymm4, ymm6, ymm5, 248
	mov rax, rdx
	xor rax, 2
	cmp rax, 1
	sbb rax, rax
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vmovdqu64 ymm6, YMMWORD PTR [rbx+832]
	vpternlogq ymm0, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+864]
	vpternlogq ymm1, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+896]
	vpternlogq ymm2, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+928]
	vpternlogq ymm3, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+960]
	vpternlogq ymm4, ymm6, ymm5, 248
	mov rax, rdx
	xor rax, 3
	cmp rax, 1
	sbb rax, rax
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	vmovdqu64 ymm6, YMMWORD PTR [rbx+992]
	vpternlogq ymm0, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+1024]
	vpternlogq ymm1, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+1056]
	vpternlogq ymm2, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+1088]
	vpternlogq ymm3, ymm6, ymm5, 248
	vmovdqu64 ymm6, YMMWORD PTR [rbx+1120]
	vpternlogq ymm4, ymm6, ymm5, 248
	vmovdqu64 YMMWORD PTR [rbx+352], ymm0
	vmovdqu64 YMMWORD PTR [rbx+384], ymm1
	vmovdqu64 YMMWORD PTR [rbx+416], ymm2
	vmovdqu64 YMMWORD PTR [rbx+448], ymm3
	vmovdqu64 YMMWORD PTR [rbx+480], ymm4
	mov r8, rbx
	add r8, 192
	mov r9, rbx
	add r9, 352
	mov r11, rbx
	add r11, 192
2218:
	jmp 2216f
2215:
	mov r8, rbx
	add r8, 192
	mov r9, rbx
	add r9, 192
	mov r11, rbx
	add r11, 192
2216:
	call {vg_ifma_mont_mul_1024}
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 5
2219:
	vmovdqu64 ymm2, YMMWORD PTR [r8+192]
	vmovdqu64 ymm3, YMMWORD PTR [r8+1312]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+1472]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 2219b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw edx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rdx, 1
	sbb rdx, rdx
	cmp rax, 1
	sbb rax, rax
	or rdx, rax
	test r15, r15
	je 2220f
	cmp r13, 1
	je 2222f
	mov rcx, QWORD PTR [rbx+1648]
	or rcx, rdx
	mov QWORD PTR [rbx+1648], rcx
	jmp 2223f
2222:
	vpxorq ymm0, ymm0, ymm0
	vpxorq ymm1, ymm1, ymm1
	vpxorq ymm4, ymm4, ymm4
	mov r8, rbx
	mov r9d, 5
2224:
	vmovdqu64 ymm2, YMMWORD PTR [r8+192]
	vmovdqu64 ymm3, YMMWORD PTR [r8+512]
	vpternlogq ymm0, ymm2, ymm3, 246
	vmovdqu64 ymm3, YMMWORD PTR [r8+1152]
	vpternlogq ymm1, ymm2, ymm3, 246
	add r8, 32
	sub r9, 1
	jne 2224b
	vpcmpuq k1, ymm0, ymm4, 6
	kmovw ecx, k1
	kxorw k1, k1, k1
	vpcmpuq k1, ymm1, ymm4, 6
	kmovw eax, k1
	kxorw k1, k1, k1
	cmp rcx, 1
	sbb rcx, rcx
	cmp rax, 1
	sbb rax, rax
	or rcx, rax
	or rdx, rcx
	mov rcx, QWORD PTR [rbx+1648]
	mov rax, QWORD PTR [rbx+1632]
	shr rax, 62
	cmp rax, 1
	sbb rax, rax
	and rcx, rax
	xor rax, -1
	and rdx, rax
	or rcx, rdx
	mov QWORD PTR [rbx+1648], rcx
2223:
	jmp 2221f
2220:
	cmp r13, 3
	je 2225f
	cmp r13, 2
	je 2227f
	movabs rax, 1229782938247303441
	and rax, QWORD PTR [rdi+3840]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+1648]
	or rcx, rdx
	mov QWORD PTR [rbx+1648], rcx
	jmp 2228f
2227:
	movabs rax, -7378697629483820647
	and rax, QWORD PTR [rdi+3840]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+1648]
	or rcx, rdx
	mov QWORD PTR [rbx+1648], rcx
2228:
	jmp 2226f
2225:
	movabs rax, -2459565876494606883
	and rax, QWORD PTR [rdi+3840]
	cmp rax, 1
	sbb rax, rax
	xor rax, -1
	and rdx, rax
	mov rcx, QWORD PTR [rbx+1648]
	or rcx, rdx
	mov QWORD PTR [rbx+1648], rcx
2226:
2221:
	sub r13, 1
	jne 2214b
	mov rax, QWORD PTR [rbx+1632]
	shl rax, 2
	mov QWORD PTR [rbx+1632], rax
	sub r14, 1
	jne 2213b
	sub r15, 1
	cmp r15, -1
	jne 2210b
	vzeroupper
	mov rax, QWORD PTR [rbx+1648]
	and rax, 1
	mov r15, QWORD PTR [rsp]
	mov r14, QWORD PTR [rsp+8]
	mov r13, QWORD PTR [rsp+16]
	mov r12, QWORD PTR [rsp+24]
	mov rbp, QWORD PTR [rsp+32]
	mov rbx, QWORD PTR [rsp+40]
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
21:
	ret
	.cfi_endproc
	.p2align 6
