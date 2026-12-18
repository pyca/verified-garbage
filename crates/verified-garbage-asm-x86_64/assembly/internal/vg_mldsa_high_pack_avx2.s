// The functions of `src/internal/vg_mldsa_high_pack_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_high_pack_avx2:
	.cfi_startproc
	mov esi, esi
	cmp esi, 261888
	mov rsi, rdi
	mov r8, rdx
	je 20f
	mov eax, 95487
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 1477859350
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 2883628
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 4194305
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 268435457
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	lea rax, {VG_MLDSA_W1_TBL}
	vmovdqu ymm5, YMMWORD PTR [rax]
	vmovdqu ymm6, YMMWORD PTR [rax+32]
	mov ecx, 8
22:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+32]
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm0, ymm0, 8
	vpsrld ymm1, ymm1, 8
	vpackssdw ymm0, ymm0, ymm1
	vpmulhw ymm0, ymm0, ymm9
	vpsrlw ymm0, ymm0, 8
	vpsubw ymm1, ymm0, ymm10
	vpsraw ymm1, ymm1, 15
	vpand ymm0, ymm0, ymm1
	vpmaddwd ymm0, ymm0, ymm11
	vmovdqa ymm4, ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+64]
	vmovdqu ymm1, YMMWORD PTR [rsi+96]
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm0, ymm0, 8
	vpsrld ymm1, ymm1, 8
	vpackssdw ymm0, ymm0, ymm1
	vpmulhw ymm0, ymm0, ymm9
	vpsrlw ymm0, ymm0, 8
	vpsubw ymm1, ymm0, ymm10
	vpsraw ymm1, ymm1, 15
	vpand ymm0, ymm0, ymm1
	vpmaddwd ymm0, ymm0, ymm11
	vpackssdw ymm4, ymm4, ymm0
	vpmaddwd ymm4, ymm4, ymm12
	vpermq ymm4, ymm4, 216
	vpshufb ymm4, ymm4, ymm5
	vpermd ymm4, ymm6, ymm4
	vmovdqu XMMWORD PTR [r8], xmm4
	vextracti128 xmm4, ymm4, 1
	movq rax, xmm4
	mov QWORD PTR [r8+16], rax
	add r8, 24
	add rsi, 128
	sub rcx, 1
	jne 22b
	jmp 21f
20:
	mov eax, 262143
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 1074806800
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 983055
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 1048577
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 16777217
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov ecx, 8
23:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+32]
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm0, ymm0, 8
	vpsrld ymm1, ymm1, 8
	vpackssdw ymm0, ymm0, ymm1
	vpmulhw ymm0, ymm0, ymm9
	vpsrlw ymm0, ymm0, 9
	vpand ymm0, ymm0, ymm10
	vpmaddwd ymm0, ymm0, ymm11
	vmovdqa ymm4, ymm0
	vmovdqu ymm0, YMMWORD PTR [rsi+64]
	vmovdqu ymm1, YMMWORD PTR [rsi+96]
	vpaddd ymm0, ymm0, ymm8
	vpaddd ymm1, ymm1, ymm8
	vpsrld ymm0, ymm0, 8
	vpsrld ymm1, ymm1, 8
	vpackssdw ymm0, ymm0, ymm1
	vpmulhw ymm0, ymm0, ymm9
	vpsrlw ymm0, ymm0, 9
	vpand ymm0, ymm0, ymm10
	vpmaddwd ymm0, ymm0, ymm11
	vpackssdw ymm4, ymm4, ymm0
	vpmaddwd ymm4, ymm4, ymm12
	vextracti128 xmm0, ymm4, 1
	vpslld xmm0, xmm0, 16
	vpor xmm4, xmm4, xmm0
	vmovdqu XMMWORD PTR [r8], xmm4
	add r8, 16
	add rsi, 128
	sub rcx, 1
	jne 23b
21:
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
