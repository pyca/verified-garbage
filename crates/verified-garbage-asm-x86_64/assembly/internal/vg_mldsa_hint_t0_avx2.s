// The functions of `src/internal/vg_mldsa_hint_t0_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_hint_t0_avx2:
	.cfi_startproc
	mov rax, 67108863
	vmovq xmm4, rax
	vpbroadcastq ymm4, xmm4
	movabs rax, 288230371856744448
	vmovq xmm5, rax
	vpbroadcastq ymm5, xmm5
	movabs rax, 35180077129727
	vmovq xmm6, rax
	vpbroadcastq ymm6, xmm6
	movabs rax, 2305561534773788672
	vmovq xmm7, rax
	vpbroadcastq ymm7, xmm7
	mov eax, 536879104
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	lea r11, QWORD PTR [rsi+1376]
	mov r10d, 16
20:
	mov rax, QWORD PTR [rdi]
	vmovq xmm0, rax
	mov rax, QWORD PTR [rdi+5]
	shr rax, 12
	vmovq xmm1, rax
	vpunpcklqdq xmm0, xmm0, xmm1
	mov rax, QWORD PTR [rdi+13]
	vmovq xmm2, rax
	mov rax, QWORD PTR [rdi+18]
	shr rax, 12
	vmovq xmm1, rax
	vpunpcklqdq xmm2, xmm2, xmm1
	vinserti128 ymm0, ymm0, xmm2, 1
	vpsllq ymm1, ymm0, 6
	vpand ymm0, ymm0, ymm4
	vpand ymm1, ymm1, ymm5
	vpor ymm0, ymm0, ymm1
	vpsllq ymm1, ymm0, 3
	vpand ymm0, ymm0, ymm6
	vpand ymm1, ymm1, ymm7
	vpor ymm0, ymm0, ymm1
	vpsubw ymm2, ymm8, ymm0
	vmovdqu YMMWORD PTR [r11], ymm0
	vmovdqu YMMWORD PTR [r11+512], ymm2
	vmovdqu YMMWORD PTR [r11+1024], ymm0
	add rdi, 26
	add r11, 32
	sub r10, 1
	jne 20b
	mov rdi, rdx
	mov r10, rdi
	shl r10, 12
	mov rax, r10
	add rax, rcx
	vmovq xmm0, rax
	vpbroadcastd ymm0, xmm0
	vmovdqu YMMWORD PTR [rsi+2912], ymm0
	sub rax, 1
	vmovq xmm0, rax
	vpbroadcastd ymm0, xmm0
	vmovdqu YMMWORD PTR [rsi+3040], ymm0
	mov rax, r10
	sub rax, rcx
	add rax, 1
	vmovq xmm0, rax
	vpbroadcastd ymm0, xmm0
	vmovdqu YMMWORD PTR [rsi+2976], ymm0
	mov eax, 4190208
	vmovq xmm0, rax
	vpbroadcastd ymm0, xmm0
	vmovdqu YMMWORD PTR [rsi+3104], ymm0
	mov eax, 8380417
	vmovq xmm0, rax
	vpbroadcastd ymm0, xmm0
	vmovdqu YMMWORD PTR [rsi+3168], ymm0
	mov eax, 1
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	vpxor ymm14, ymm14, ymm14
	vpxor ymm15, ymm15, ymm15
	lea rdx, QWORD PTR [rsi+1376]
	mov ecx, 4
21:
	vpxor ymm4, ymm4, ymm4
	vpxor ymm5, ymm5, ymm5
	vpxor ymm6, ymm6, ymm6
	vpxor ymm7, ymm7, ymm7
	vpxor ymm8, ymm8, ymm8
	vpxor ymm9, ymm9, ymm9
	vpxor ymm10, ymm10, ymm10
	vpxor ymm11, ymm11, ymm11
	mov r10, rdi
22:
	vpxor ymm0, ymm0, ymm0
	vpxor ymm1, ymm1, ymm1
	vpxor ymm2, ymm2, ymm2
	vpxor ymm3, ymm3, ymm3
	mov r11d, 7
	cmp r10, 7
	jb 23f
	jmp 24f
23:
	mov r11, r10
24:
	sub r10, r11
25:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
	add rax, rax
	add rax, rdx
	vmovdqu ymm13, YMMWORD PTR [rax]
	vpaddw ymm0, ymm0, ymm13
	vmovdqu ymm13, YMMWORD PTR [rax+32]
	vpaddw ymm1, ymm1, ymm13
	vmovdqu ymm13, YMMWORD PTR [rax+64]
	vpaddw ymm2, ymm2, ymm13
	vmovdqu ymm13, YMMWORD PTR [rax+96]
	vpaddw ymm3, ymm3, ymm13
	sub r11, 1
	jne 25b
	vpaddd ymm4, ymm4, ymm0
	vpsrld ymm0, ymm0, 16
	vpaddd ymm8, ymm8, ymm0
	vpaddd ymm5, ymm5, ymm1
	vpsrld ymm1, ymm1, 16
	vpaddd ymm9, ymm9, ymm1
	vpaddd ymm6, ymm6, ymm2
	vpsrld ymm2, ymm2, 16
	vpaddd ymm10, ymm10, ymm2
	vpaddd ymm7, ymm7, ymm3
	vpsrld ymm3, ymm3, 16
	vpaddd ymm11, ymm11, ymm3
	test r10, r10
	jne 22b
	mov rax, rdi
	shl rax, 2
	sub rsi, rax
	vpslld ymm1, ymm8, 16
	vpsubd ymm4, ymm4, ymm1
	vpunpckldq ymm0, ymm4, ymm8
	vpunpckhdq ymm4, ymm4, ymm8
	vperm2i128 ymm8, ymm0, ymm4, 49
	vperm2i128 ymm4, ymm0, ymm4, 32
	vpslld ymm1, ymm9, 16
	vpsubd ymm5, ymm5, ymm1
	vpunpckldq ymm0, ymm5, ymm9
	vpunpckhdq ymm5, ymm5, ymm9
	vperm2i128 ymm9, ymm0, ymm5, 49
	vperm2i128 ymm5, ymm0, ymm5, 32
	vpslld ymm1, ymm10, 16
	vpsubd ymm6, ymm6, ymm1
	vpunpckldq ymm0, ymm6, ymm10
	vpunpckhdq ymm6, ymm6, ymm10
	vperm2i128 ymm10, ymm0, ymm6, 49
	vperm2i128 ymm6, ymm0, ymm6, 32
	vpslld ymm1, ymm11, 16
	vpsubd ymm7, ymm7, ymm1
	vpunpckldq ymm0, ymm7, ymm11
	vpunpckhdq ymm7, ymm7, ymm11
	vperm2i128 ymm11, ymm0, ymm7, 49
	vperm2i128 ymm7, ymm0, ymm7, 32
	vmovdqu ymm0, YMMWORD PTR [r8]
	vmovdqu ymm1, YMMWORD PTR [r9]
	vmovdqu ymm2, YMMWORD PTR [rsi+3104]
	vmovdqu ymm3, YMMWORD PTR [rsi+3168]
	vpxor ymm1, ymm1, ymm0
	vpsubd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 31
	vpsubd ymm2, ymm2, ymm0
	vpsrad ymm2, ymm2, 31
	vpand ymm2, ymm2, ymm3
	vpsubd ymm0, ymm0, ymm2
	vpaddd ymm0, ymm0, ymm4
	vmovdqu ymm3, YMMWORD PTR [rsi+2912]
	vmovdqu ymm2, YMMWORD PTR [rsi+2976]
	vpsubd ymm3, ymm3, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm2
	vpor ymm0, ymm0, ymm3
	vpsrld ymm0, ymm0, 31
	vpaddd ymm15, ymm15, ymm0
	vmovdqu ymm1, YMMWORD PTR [rsi+3040]
	vpsubd ymm1, ymm1, ymm4
	vpsubd ymm4, ymm4, ymm2
	vpor ymm14, ymm14, ymm1
	vpor ymm14, ymm14, ymm4
	vmovdqu YMMWORD PTR [r8], ymm0
	vmovdqu ymm0, YMMWORD PTR [r8+32]
	vmovdqu ymm1, YMMWORD PTR [r9+32]
	vmovdqu ymm2, YMMWORD PTR [rsi+3104]
	vmovdqu ymm3, YMMWORD PTR [rsi+3168]
	vpxor ymm1, ymm1, ymm0
	vpsubd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 31
	vpsubd ymm2, ymm2, ymm0
	vpsrad ymm2, ymm2, 31
	vpand ymm2, ymm2, ymm3
	vpsubd ymm0, ymm0, ymm2
	vpaddd ymm0, ymm0, ymm8
	vmovdqu ymm3, YMMWORD PTR [rsi+2912]
	vmovdqu ymm2, YMMWORD PTR [rsi+2976]
	vpsubd ymm3, ymm3, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm2
	vpor ymm0, ymm0, ymm3
	vpsrld ymm0, ymm0, 31
	vpaddd ymm15, ymm15, ymm0
	vmovdqu ymm1, YMMWORD PTR [rsi+3040]
	vpsubd ymm1, ymm1, ymm8
	vpsubd ymm8, ymm8, ymm2
	vpor ymm14, ymm14, ymm1
	vpor ymm14, ymm14, ymm8
	vmovdqu YMMWORD PTR [r8+32], ymm0
	vmovdqu ymm0, YMMWORD PTR [r8+64]
	vmovdqu ymm1, YMMWORD PTR [r9+64]
	vmovdqu ymm2, YMMWORD PTR [rsi+3104]
	vmovdqu ymm3, YMMWORD PTR [rsi+3168]
	vpxor ymm1, ymm1, ymm0
	vpsubd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 31
	vpsubd ymm2, ymm2, ymm0
	vpsrad ymm2, ymm2, 31
	vpand ymm2, ymm2, ymm3
	vpsubd ymm0, ymm0, ymm2
	vpaddd ymm0, ymm0, ymm5
	vmovdqu ymm3, YMMWORD PTR [rsi+2912]
	vmovdqu ymm2, YMMWORD PTR [rsi+2976]
	vpsubd ymm3, ymm3, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm2
	vpor ymm0, ymm0, ymm3
	vpsrld ymm0, ymm0, 31
	vpaddd ymm15, ymm15, ymm0
	vmovdqu ymm1, YMMWORD PTR [rsi+3040]
	vpsubd ymm1, ymm1, ymm5
	vpsubd ymm5, ymm5, ymm2
	vpor ymm14, ymm14, ymm1
	vpor ymm14, ymm14, ymm5
	vmovdqu YMMWORD PTR [r8+64], ymm0
	vmovdqu ymm0, YMMWORD PTR [r8+96]
	vmovdqu ymm1, YMMWORD PTR [r9+96]
	vmovdqu ymm2, YMMWORD PTR [rsi+3104]
	vmovdqu ymm3, YMMWORD PTR [rsi+3168]
	vpxor ymm1, ymm1, ymm0
	vpsubd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 31
	vpsubd ymm2, ymm2, ymm0
	vpsrad ymm2, ymm2, 31
	vpand ymm2, ymm2, ymm3
	vpsubd ymm0, ymm0, ymm2
	vpaddd ymm0, ymm0, ymm9
	vmovdqu ymm3, YMMWORD PTR [rsi+2912]
	vmovdqu ymm2, YMMWORD PTR [rsi+2976]
	vpsubd ymm3, ymm3, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm2
	vpor ymm0, ymm0, ymm3
	vpsrld ymm0, ymm0, 31
	vpaddd ymm15, ymm15, ymm0
	vmovdqu ymm1, YMMWORD PTR [rsi+3040]
	vpsubd ymm1, ymm1, ymm9
	vpsubd ymm9, ymm9, ymm2
	vpor ymm14, ymm14, ymm1
	vpor ymm14, ymm14, ymm9
	vmovdqu YMMWORD PTR [r8+96], ymm0
	vmovdqu ymm0, YMMWORD PTR [r8+128]
	vmovdqu ymm1, YMMWORD PTR [r9+128]
	vmovdqu ymm2, YMMWORD PTR [rsi+3104]
	vmovdqu ymm3, YMMWORD PTR [rsi+3168]
	vpxor ymm1, ymm1, ymm0
	vpsubd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 31
	vpsubd ymm2, ymm2, ymm0
	vpsrad ymm2, ymm2, 31
	vpand ymm2, ymm2, ymm3
	vpsubd ymm0, ymm0, ymm2
	vpaddd ymm0, ymm0, ymm6
	vmovdqu ymm3, YMMWORD PTR [rsi+2912]
	vmovdqu ymm2, YMMWORD PTR [rsi+2976]
	vpsubd ymm3, ymm3, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm2
	vpor ymm0, ymm0, ymm3
	vpsrld ymm0, ymm0, 31
	vpaddd ymm15, ymm15, ymm0
	vmovdqu ymm1, YMMWORD PTR [rsi+3040]
	vpsubd ymm1, ymm1, ymm6
	vpsubd ymm6, ymm6, ymm2
	vpor ymm14, ymm14, ymm1
	vpor ymm14, ymm14, ymm6
	vmovdqu YMMWORD PTR [r8+128], ymm0
	vmovdqu ymm0, YMMWORD PTR [r8+160]
	vmovdqu ymm1, YMMWORD PTR [r9+160]
	vmovdqu ymm2, YMMWORD PTR [rsi+3104]
	vmovdqu ymm3, YMMWORD PTR [rsi+3168]
	vpxor ymm1, ymm1, ymm0
	vpsubd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 31
	vpsubd ymm2, ymm2, ymm0
	vpsrad ymm2, ymm2, 31
	vpand ymm2, ymm2, ymm3
	vpsubd ymm0, ymm0, ymm2
	vpaddd ymm0, ymm0, ymm10
	vmovdqu ymm3, YMMWORD PTR [rsi+2912]
	vmovdqu ymm2, YMMWORD PTR [rsi+2976]
	vpsubd ymm3, ymm3, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm2
	vpor ymm0, ymm0, ymm3
	vpsrld ymm0, ymm0, 31
	vpaddd ymm15, ymm15, ymm0
	vmovdqu ymm1, YMMWORD PTR [rsi+3040]
	vpsubd ymm1, ymm1, ymm10
	vpsubd ymm10, ymm10, ymm2
	vpor ymm14, ymm14, ymm1
	vpor ymm14, ymm14, ymm10
	vmovdqu YMMWORD PTR [r8+160], ymm0
	vmovdqu ymm0, YMMWORD PTR [r8+192]
	vmovdqu ymm1, YMMWORD PTR [r9+192]
	vmovdqu ymm2, YMMWORD PTR [rsi+3104]
	vmovdqu ymm3, YMMWORD PTR [rsi+3168]
	vpxor ymm1, ymm1, ymm0
	vpsubd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 31
	vpsubd ymm2, ymm2, ymm0
	vpsrad ymm2, ymm2, 31
	vpand ymm2, ymm2, ymm3
	vpsubd ymm0, ymm0, ymm2
	vpaddd ymm0, ymm0, ymm7
	vmovdqu ymm3, YMMWORD PTR [rsi+2912]
	vmovdqu ymm2, YMMWORD PTR [rsi+2976]
	vpsubd ymm3, ymm3, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm2
	vpor ymm0, ymm0, ymm3
	vpsrld ymm0, ymm0, 31
	vpaddd ymm15, ymm15, ymm0
	vmovdqu ymm1, YMMWORD PTR [rsi+3040]
	vpsubd ymm1, ymm1, ymm7
	vpsubd ymm7, ymm7, ymm2
	vpor ymm14, ymm14, ymm1
	vpor ymm14, ymm14, ymm7
	vmovdqu YMMWORD PTR [r8+192], ymm0
	vmovdqu ymm0, YMMWORD PTR [r8+224]
	vmovdqu ymm1, YMMWORD PTR [r9+224]
	vmovdqu ymm2, YMMWORD PTR [rsi+3104]
	vmovdqu ymm3, YMMWORD PTR [rsi+3168]
	vpxor ymm1, ymm1, ymm0
	vpsubd ymm1, ymm1, ymm12
	vpsrld ymm1, ymm1, 31
	vpsubd ymm2, ymm2, ymm0
	vpsrad ymm2, ymm2, 31
	vpand ymm2, ymm2, ymm3
	vpsubd ymm0, ymm0, ymm2
	vpaddd ymm0, ymm0, ymm11
	vmovdqu ymm3, YMMWORD PTR [rsi+2912]
	vmovdqu ymm2, YMMWORD PTR [rsi+2976]
	vpsubd ymm3, ymm3, ymm0
	vpaddd ymm0, ymm0, ymm1
	vpsubd ymm0, ymm0, ymm2
	vpor ymm0, ymm0, ymm3
	vpsrld ymm0, ymm0, 31
	vpaddd ymm15, ymm15, ymm0
	vmovdqu ymm1, YMMWORD PTR [rsi+3040]
	vpsubd ymm1, ymm1, ymm11
	vpsubd ymm11, ymm11, ymm2
	vpor ymm14, ymm14, ymm1
	vpor ymm14, ymm14, ymm11
	vmovdqu YMMWORD PTR [r8+224], ymm0
	add r8, 256
	add r9, 256
	add rdx, 128
	sub rcx, 1
	jne 21b
	vextracti128 xmm0, ymm14, 1
	vpor xmm14, xmm14, xmm0
	vextracti128 xmm0, ymm15, 1
	vpaddd xmm15, xmm15, xmm0
	vzeroupper
	pshufd xmm0, xmm14, 238
	por xmm14, xmm0
	pshufd xmm0, xmm15, 238
	paddd xmm15, xmm0
	movq rax, xmm15
	mov rdx, rax
	shr rdx, 32
	add eax, edx
	movq rdx, xmm14
	mov rcx, rdx
	shr rcx, 32
	or edx, ecx
	shr edx, 31
	xor edx, 1
	shl rdx, 32
	or rax, rdx
	ret
	.cfi_endproc
	.p2align 6
