// The functions of `src/sha3.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha3_224_update_avx512:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 144
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600_avx512}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_224_finalize_avx512:
	sub rsp, 664
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+640], r12
	mov QWORD PTR [rcx+648], rbp
	mov r12, rcx
	mov rbp, rdx
	mov rdx, rsi
	mov esi, 144
	mov ecx, 6
	mov r8, r12
	call {vg_keccak_pad_scratch_avx512}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbp+16], rax
	mov eax, DWORD PTR [rdi+24]
	mov DWORD PTR [rbp+24], eax
	mov rbp, QWORD PTR [r12+648]
	mov r12, QWORD PTR [r12+640]
	add rsp, 664
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 672
	mov ecx, 640
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 672
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_256_update_avx512:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 136
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600_avx512}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_256_finalize_avx512:
	sub rsp, 664
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+640], r12
	mov QWORD PTR [rcx+648], rbp
	mov r12, rcx
	mov rbp, rdx
	mov rdx, rsi
	mov esi, 136
	mov ecx, 6
	mov r8, r12
	call {vg_keccak_pad_scratch_avx512}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbp+24], rax
	mov rbp, QWORD PTR [r12+648]
	mov r12, QWORD PTR [r12+640]
	add rsp, 664
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 672
	mov ecx, 640
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 672
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_384_update_avx512:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 104
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600_avx512}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_384_finalize_avx512:
	sub rsp, 664
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+640], r12
	mov QWORD PTR [rcx+648], rbp
	mov r12, rcx
	mov rbp, rdx
	mov rdx, rsi
	mov esi, 104
	mov ecx, 6
	mov r8, r12
	call {vg_keccak_pad_scratch_avx512}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rbp+40], rax
	mov rbp, QWORD PTR [r12+648]
	mov r12, QWORD PTR [r12+640]
	add rsp, 664
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 672
	mov ecx, 640
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 672
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_512_update_avx512:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 72
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600_avx512}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_512_finalize_avx512:
	sub rsp, 664
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+640], r12
	mov QWORD PTR [rcx+648], rbp
	mov r12, rcx
	mov rbp, rdx
	mov rdx, rsi
	mov esi, 72
	mov ecx, 6
	mov r8, r12
	call {vg_keccak_pad_scratch_avx512}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [rbp+56], rax
	mov rbp, QWORD PTR [r12+648]
	mov r12, QWORD PTR [r12+640]
	add rsp, 664
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 672
	mov ecx, 640
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 672
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake128_update_avx512:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 168
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600_avx512}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake128_finalize_avx512:
	sub rsp, 648
	mov rdx, rsp
	add rdx, 8
	mov r8, rdx
	mov rdx, rsi
	mov esi, 168
	mov ecx, 31
	movzx eax, BYTE PTR [rdi+rdx*1]
	xor rax, rcx
	mov BYTE PTR [rdi+rdx*1], al
	movzx eax, BYTE PTR [rdi+rsi*1-1]
	xor rax, 128
	mov BYTE PTR [rdi+rsi*1-1], al
	mov rsi, r8
	call {vg_keccak_f1600_avx512}
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 20b
	add rsp, 648
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake128_squeeze_avx512:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 168
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	cmp r12, rbp
	je 22f
	jmp 23f
22:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600_avx512}
	mov rbx, rdi
	mov r15, rsi
23:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 24f
	movzx eax, BYTE PTR [rbx+r12*1]
	mov BYTE PTR [r13], al
	add r13, 1
	add r12, 1
	sub r14, 1
	jmp 25f
24:
	mov rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [r13], rax
	add r13, 8
	add r12, 8
	sub r14, 8
25:
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake256_finalize_avx512:
	sub rsp, 648
	mov rdx, rsp
	add rdx, 8
	mov r8, rdx
	mov rdx, rsi
	mov esi, 136
	mov ecx, 31
	movzx eax, BYTE PTR [rdi+rdx*1]
	xor rax, rcx
	mov BYTE PTR [rdi+rdx*1], al
	movzx eax, BYTE PTR [rdi+rsi*1-1]
	xor rax, 128
	mov BYTE PTR [rdi+rsi*1-1], al
	mov rsi, r8
	call {vg_keccak_f1600_avx512}
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 20b
	add rsp, 648
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake256_squeeze_avx512:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 136
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	cmp r12, rbp
	je 22f
	jmp 23f
22:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600_avx512}
	mov rbx, rdi
	mov r15, rsi
23:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 24f
	movzx eax, BYTE PTR [rbx+r12*1]
	mov BYTE PTR [r13], al
	add r13, 1
	add r12, 1
	sub r14, 1
	jmp 25f
24:
	mov rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [r13], rax
	add r13, 8
	add r12, 8
	sub r14, 8
25:
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	vmovdqu YMMWORD PTR [rsp+rcx*1-24], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-56], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-88], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-120], ymm0
	add ecx, -128
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_224_update:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 144
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_224_finalize:
	sub rsp, 664
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+640], r12
	mov QWORD PTR [rcx+648], rbp
	mov r12, rcx
	mov rbp, rdx
	mov rdx, rsi
	mov esi, 144
	mov ecx, 6
	mov r8, r12
	call {vg_keccak_pad_scratch}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbp+16], rax
	mov eax, DWORD PTR [rdi+24]
	mov DWORD PTR [rbp+24], eax
	mov rbp, QWORD PTR [r12+648]
	mov r12, QWORD PTR [r12+640]
	add rsp, 664
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 672
	mov ecx, 640
20:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 672
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_256_update:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 136
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_256_finalize:
	sub rsp, 664
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+640], r12
	mov QWORD PTR [rcx+648], rbp
	mov r12, rcx
	mov rbp, rdx
	mov rdx, rsi
	mov esi, 136
	mov ecx, 6
	mov r8, r12
	call {vg_keccak_pad_scratch}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbp+24], rax
	mov rbp, QWORD PTR [r12+648]
	mov r12, QWORD PTR [r12+640]
	add rsp, 664
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 672
	mov ecx, 640
20:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 672
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_384_update:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 104
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_384_finalize:
	sub rsp, 664
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+640], r12
	mov QWORD PTR [rcx+648], rbp
	mov r12, rcx
	mov rbp, rdx
	mov rdx, rsi
	mov esi, 104
	mov ecx, 6
	mov r8, r12
	call {vg_keccak_pad_scratch}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rbp+40], rax
	mov rbp, QWORD PTR [r12+648]
	mov r12, QWORD PTR [r12+640]
	add rsp, 664
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 672
	mov ecx, 640
20:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 672
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_512_update:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 72
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_sha3_512_finalize:
	sub rsp, 664
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+640], r12
	mov QWORD PTR [rcx+648], rbp
	mov r12, rcx
	mov rbp, rdx
	mov rdx, rsi
	mov esi, 72
	mov ecx, 6
	mov r8, r12
	call {vg_keccak_pad_scratch}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [rbp+56], rax
	mov rbp, QWORD PTR [r12+648]
	mov r12, QWORD PTR [r12+640]
	add rsp, 664
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 672
	mov ecx, 640
20:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 672
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake128_update:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 168
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 22f
	movzx eax, BYTE PTR [r13]
	movzx ecx, BYTE PTR [rbx+r12*1]
	xor rax, rcx
	mov BYTE PTR [rbx+r12*1], al
	add r13, 1
	add r12, 1
	sub r14, 1
	cmp r12, rbp
	jmp 23f
22:
	mov rax, QWORD PTR [r13]
	xor rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [rbx+r12*1], rax
	add r13, 8
	add r12, 8
	sub r14, 8
	cmp r12, rbp
23:
	je 24f
	jmp 25f
24:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600}
	mov rbx, rdi
	mov r15, rsi
25:
	test r14, r14
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake128_finalize:
	sub rsp, 648
	mov rdx, rsp
	add rdx, 8
	mov r8, rdx
	mov rdx, rsi
	mov esi, 168
	mov ecx, 31
	movzx eax, BYTE PTR [rdi+rdx*1]
	xor rax, rcx
	mov BYTE PTR [rdi+rdx*1], al
	movzx eax, BYTE PTR [rdi+rsi*1-1]
	xor rax, 128
	mov BYTE PTR [rdi+rsi*1-1], al
	mov rsi, r8
	call {vg_keccak_f1600}
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 648
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake128_squeeze:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 168
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	cmp r12, rbp
	je 22f
	jmp 23f
22:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600}
	mov rbx, rdi
	mov r15, rsi
23:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 24f
	movzx eax, BYTE PTR [rbx+r12*1]
	mov BYTE PTR [r13], al
	add r13, 1
	add r12, 1
	sub r14, 1
	jmp 25f
24:
	mov rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [r13], rax
	add r13, 8
	add r12, 8
	sub r14, 8
25:
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake256_finalize:
	sub rsp, 648
	mov rdx, rsp
	add rdx, 8
	mov r8, rdx
	mov rdx, rsi
	mov esi, 136
	mov ecx, 31
	movzx eax, BYTE PTR [rdi+rdx*1]
	xor rax, rcx
	mov BYTE PTR [rdi+rdx*1], al
	movzx eax, BYTE PTR [rdi+rsi*1-1]
	xor rax, 128
	mov BYTE PTR [rdi+rsi*1-1], al
	mov rsi, r8
	call {vg_keccak_f1600}
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	movdqu XMMWORD PTR [rsp+632], xmm0
	movdqu XMMWORD PTR [rsp+616], xmm0
	movdqu XMMWORD PTR [rsp+600], xmm0
	movdqu XMMWORD PTR [rsp+584], xmm0
	movdqu XMMWORD PTR [rsp+568], xmm0
	movdqu XMMWORD PTR [rsp+552], xmm0
	movdqu XMMWORD PTR [rsp+536], xmm0
	movdqu XMMWORD PTR [rsp+520], xmm0
	movdqu XMMWORD PTR [rsp+504], xmm0
	movdqu XMMWORD PTR [rsp+488], xmm0
	movdqu XMMWORD PTR [rsp+472], xmm0
	movdqu XMMWORD PTR [rsp+456], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 648
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_shake256_squeeze:
	sub rsp, 648
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov r8, rcx
	mov rcx, rdx
	mov rdx, rsi
	mov esi, 136
	mov QWORD PTR [r9+512], rbx
	mov QWORD PTR [r9+520], rbp
	mov QWORD PTR [r9+528], r12
	mov QWORD PTR [r9+536], r13
	mov QWORD PTR [r9+544], r14
	mov QWORD PTR [r9+552], r15
	mov rbx, rdi
	mov rbp, rsi
	mov r12, rdx
	mov r13, rcx
	mov r14, r8
	mov r15, r9
	test r14, r14
	je 20f
21:
	cmp r12, rbp
	je 22f
	jmp 23f
22:
	xor r12d, r12d
	mov rdi, rbx
	mov rsi, r15
	call {vg_keccak_f1600}
	mov rbx, rdi
	mov r15, rsi
23:
	mov r10, r12
	mov r11d, 7
	and r10, r11
	mov r11, r14
	sub r11, 8
	shr r11, 63
	or r10, r11
	test r10, r10
	je 24f
	movzx eax, BYTE PTR [rbx+r12*1]
	mov BYTE PTR [r13], al
	add r13, 1
	add r12, 1
	sub r14, 1
	jmp 25f
24:
	mov rax, QWORD PTR [rbx+r12*1]
	mov QWORD PTR [r13], rax
	add r13, 8
	add r12, 8
	sub r14, 8
25:
	jne 21b
20:
	mov rax, r12
	mov rbx, QWORD PTR [r15+512]
	mov rbp, QWORD PTR [r15+520]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	add rsp, 648
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	mov QWORD PTR [rsp], r11
	sub rsp, 648
	mov ecx, 640
26:
	movdqu XMMWORD PTR [rsp+rcx*1-8], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-24], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-40], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-56], xmm0
	sub ecx, 64
	jne 26b
	add rsp, 648
	add rsp, 8
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
