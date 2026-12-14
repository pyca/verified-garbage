// The functions of `src/internal/vg_sha256_finalize_scratch_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha256_finalize_scratch_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [rcx+560], rbx
	mov QWORD PTR [rcx+568], rbp
	mov QWORD PTR [rcx+576], r12
	mov QWORD PTR [rcx+584], r13
	mov QWORD PTR [rcx+592], r14
	mov QWORD PTR [rcx+600], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 63
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 56
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 63
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+32], r9b
	add r13, 1
	mov eax, 64
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 56
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 56
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+32], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 63
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+32], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+88], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 48
	jae 213f
214:
	mov r10d, 48
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+32], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 48
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm7, rax
	pslldq xmm7, 8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+80], xmm0
24:
	mov rsi, rbx
	add rsi, 32
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha256_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov eax, DWORD PTR [rbx]
	bswap eax
	mov DWORD PTR [rbp], eax
	mov eax, DWORD PTR [rbx+4]
	bswap eax
	mov DWORD PTR [rbp+4], eax
	mov eax, DWORD PTR [rbx+8]
	bswap eax
	mov DWORD PTR [rbp+8], eax
	mov eax, DWORD PTR [rbx+12]
	bswap eax
	mov DWORD PTR [rbp+12], eax
	mov eax, DWORD PTR [rbx+16]
	bswap eax
	mov DWORD PTR [rbp+16], eax
	mov eax, DWORD PTR [rbx+20]
	bswap eax
	mov DWORD PTR [rbp+20], eax
	mov eax, DWORD PTR [rbx+24]
	bswap eax
	mov DWORD PTR [rbp+24], eax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [rbp+28], eax
	mov rbx, QWORD PTR [r15+560]
	mov rbp, QWORD PTR [r15+568]
	mov r12, QWORD PTR [r15+576]
	mov r13, QWORD PTR [r15+584]
	mov r14, QWORD PTR [r15+592]
	mov r15, QWORD PTR [r15+600]
	ret
	.cfi_endproc
	.p2align 6
