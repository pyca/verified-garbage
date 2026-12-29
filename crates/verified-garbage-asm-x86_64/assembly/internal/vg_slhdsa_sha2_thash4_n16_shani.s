// The functions of `src/internal/vg_slhdsa_sha2_thash4_n16_shani.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_thash4_n16_shani:
	mov QWORD PTR [r8+1344], rbx
	mov QWORD PTR [r8+1352], r12
	mov QWORD PTR [r8+1360], r13
	mov QWORD PTR [r8+1368], r14
	mov QWORD PTR [r8+1376], r15
	mov ebx, 0
	mov r12, rdi
	mov r13, rsi
	mov r14, rdx
	mov r15, rdx
	add r15, 46
	shr r15, 6
20:
	movdqu xmm0, XMMWORD PTR [r8+1600]
	movdqu XMMWORD PTR [r8+1280], xmm0
	movdqu xmm0, XMMWORD PTR [r8+1616]
	movdqu XMMWORD PTR [r8+1296], xmm0
	movzx eax, BYTE PTR [r12+19]
	mov rdx, QWORD PTR [r12+24]
	movq xmm0, rax
	movq xmm1, rdx
	pslldq xmm1, 1
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r12+26]
	psrldq xmm1, 9
	pslldq xmm1, 9
	por xmm0, xmm1
	movdqu XMMWORD PTR [r8], xmm0
	mov rdx, r14
	sub rdx, 32
	mov ecx, 16
21:
	movdqu xmm0, XMMWORD PTR [r12+rcx*1+26]
	movdqu XMMWORD PTR [r8+rcx*1], xmm0
	add rcx, 16
	cmp rcx, rdx
	jne 21b
	mov rax, QWORD PTR [r12+r14*1-8]
	shr rax, 16
	mov edx, 128
	shl rdx, 48
	or rax, rdx
	mov rdx, r15
	shl rdx, 6
	sub rdx, 16
	cmp rcx, rdx
	movq xmm0, rax
	jne 22f
	jmp 23f
22:
24:
	movdqu XMMWORD PTR [r8+rcx*1], xmm0
	add rcx, 16
	cmp rcx, rdx
	pxor xmm0, xmm0
	jne 24b
23:
	mov rax, r14
	add rax, 38
	shl rax, 3
	bswap rax
	movq xmm1, rax
	pslldq xmm1, 8
	por xmm0, xmm1
	movdqu XMMWORD PTR [r8+rcx*1], xmm0
	mov r9, r12
	add r9, r13
	movdqu xmm0, XMMWORD PTR [r8+1600]
	movdqu XMMWORD PTR [r8+1312], xmm0
	movdqu xmm0, XMMWORD PTR [r8+1616]
	movdqu XMMWORD PTR [r8+1328], xmm0
	movzx eax, BYTE PTR [r9+19]
	mov rdx, QWORD PTR [r9+24]
	movq xmm0, rax
	movq xmm1, rdx
	pslldq xmm1, 1
	por xmm0, xmm1
	movdqu xmm1, XMMWORD PTR [r9+26]
	psrldq xmm1, 9
	pslldq xmm1, 9
	por xmm0, xmm1
	movdqu XMMWORD PTR [r8+640], xmm0
	mov rdx, r14
	sub rdx, 32
	mov ecx, 16
25:
	movdqu xmm0, XMMWORD PTR [r9+rcx*1+26]
	movdqu XMMWORD PTR [r8+rcx*1+640], xmm0
	add rcx, 16
	cmp rcx, rdx
	jne 25b
	mov rax, QWORD PTR [r9+r14*1-8]
	shr rax, 16
	mov edx, 128
	shl rdx, 48
	or rax, rdx
	mov rdx, r15
	shl rdx, 6
	sub rdx, 16
	cmp rcx, rdx
	movq xmm0, rax
	jne 26f
	jmp 27f
26:
28:
	movdqu XMMWORD PTR [r8+rcx*1+640], xmm0
	add rcx, 16
	cmp rcx, rdx
	pxor xmm0, xmm0
	jne 28b
27:
	mov rax, r14
	add rax, 38
	shl rax, 3
	bswap rax
	movq xmm1, rax
	pslldq xmm1, 8
	por xmm0, xmm1
	movdqu XMMWORD PTR [r8+rcx*1+640], xmm0
	mov rdi, r8
	add rdi, 1280
	mov rsi, r8
	mov rdx, r15
	call {vg_slhdsa_sha2_compress2_shani}
	mov eax, DWORD PTR [r8+1280]
	bswap eax
	mov DWORD PTR [r12+48], eax
	mov eax, DWORD PTR [r8+1284]
	bswap eax
	mov DWORD PTR [r12+52], eax
	mov eax, DWORD PTR [r8+1288]
	bswap eax
	mov DWORD PTR [r12+56], eax
	mov eax, DWORD PTR [r8+1292]
	bswap eax
	mov DWORD PTR [r12+60], eax
	mov eax, DWORD PTR [r8+1312]
	bswap eax
	mov DWORD PTR [r9+48], eax
	mov eax, DWORD PTR [r8+1316]
	bswap eax
	mov DWORD PTR [r9+52], eax
	mov eax, DWORD PTR [r8+1320]
	bswap eax
	mov DWORD PTR [r9+56], eax
	mov eax, DWORD PTR [r8+1324]
	bswap eax
	mov DWORD PTR [r9+60], eax
	mov r12, r9
	add r12, r13
	add rbx, 1
	cmp rbx, 2
	jne 20b
	mov rbx, QWORD PTR [r8+1344]
	mov r12, QWORD PTR [r8+1352]
	mov r13, QWORD PTR [r8+1360]
	mov r14, QWORD PTR [r8+1368]
	mov r15, QWORD PTR [r8+1376]
	ret
	.p2align 6
