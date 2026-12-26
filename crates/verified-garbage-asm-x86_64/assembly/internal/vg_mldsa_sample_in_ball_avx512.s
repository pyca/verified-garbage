// The functions of `src/internal/vg_mldsa_sample_in_ball_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_sample_in_ball_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r8+2024], rbx
	mov QWORD PTR [r8+2032], r15
	mov QWORD PTR [r8+2040], r12
	mov rbx, r8
	mov r15, rcx
	mov r12d, edx
	mov rcx, rdi
	mov r8, rsi
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	mov esi, 136
	xor edx, edx
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov r9, r15
	mov r10d, 16
	pxor xmm0, xmm0
20:
	movdqu XMMWORD PTR [r9], xmm0
	movdqu XMMWORD PTR [r9+16], xmm0
	movdqu XMMWORD PTR [r9+32], xmm0
	movdqu XMMWORD PTR [r9+48], xmm0
	add r9, 64
	sub r10, 1
	jne 20b
	mov r9, QWORD PTR [rbx]
	mov edi, 256
	sub edi, r12d
	mov r12d, 136
	mov rsi, rbx
	add rsi, 8
	mov ecx, 128
	mov r11d, 0
21:
	movzx eax, BYTE PTR [rsi]
	mov edx, DWORD PTR [r15+rax*4]
	mov DWORD PTR [r15+rdi*4], edx
	mov r10, r9
	shr r10, 1
	sbb edx, edx
	and edx, 8380415
	add edx, 1
	cmp rdi, rax
	cmovb rdx, r11
	cmovae r9, r10
	sbb rdi, -1
	mov DWORD PTR [r15+rax*4], edx
	add rsi, 1
	sub rcx, 1
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 21b
	cmp rdi, 256
	jb 22f
	jmp 23f
22:
	mov QWORD PTR [rbx+2016], rdi
	mov QWORD PTR [rbx+2008], r9
	mov rdi, rbx
	mov esi, 136
	mov rdx, r12
	mov rcx, rbx
	add rcx, 976
	mov r8d, 136
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	mov rdi, QWORD PTR [rbx+2016]
	mov r9, QWORD PTR [rbx+2008]
	mov rsi, rbx
	add rsi, 976
	mov ecx, 136
	mov r11d, 0
24:
	movzx eax, BYTE PTR [rsi]
	mov edx, DWORD PTR [r15+rax*4]
	mov DWORD PTR [r15+rdi*4], edx
	mov r10, r9
	shr r10, 1
	sbb edx, edx
	and edx, 8380415
	add edx, 1
	cmp rdi, rax
	cmovb rdx, r11
	cmovae r9, r10
	sbb rdi, -1
	mov DWORD PTR [r15+rax*4], edx
	add rsi, 1
	sub rcx, 1
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 24b
23:
	mov rax, rdi
	shr rax, 8
	mov r15, QWORD PTR [rbx+2032]
	mov r12, QWORD PTR [rbx+2040]
	mov rbx, QWORD PTR [rbx+2024]
	ret
	.cfi_endproc
	.p2align 6
