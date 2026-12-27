// The functions of `src/internal/vg_mldsa_high_pack_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_high_pack_avx512:
	mov esi, esi
	cmp esi, 261888
	mov rsi, rdi
	mov r8, rdx
	je 20f
	lea rax, {VG_MLDSA_W1_AVX512}
	vmovdqu32 zmm5, ZMMWORD PTR [rax+64]
	vmovdqu32 zmm6, ZMMWORD PTR [rax+128]
	vmovdqu32 zmm7, ZMMWORD PTR [rax+192]
	mov eax, 95487
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	vpbroadcastq zmm8, xmm8
	mov eax, 1477859350
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	vpbroadcastq zmm9, xmm9
	mov eax, 2883628
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	vpbroadcastq zmm10, xmm10
	mov eax, 4194305
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	vpbroadcastq zmm11, xmm11
	mov eax, 268435457
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	vpbroadcastq zmm12, xmm12
	mov ecx, 4
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+64]
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm1, zmm1, zmm8
	vpsrld zmm0, zmm0, 8
	vpsrld zmm1, zmm1, 8
	vpackssdw zmm0, zmm0, zmm1
	vpmulhw zmm0, zmm0, zmm9
	vpsrlw zmm0, zmm0, 8
	vpsubw zmm1, zmm0, zmm10
	vpsrlw zmm1, zmm1, 15
	vpmullw zmm0, zmm0, zmm1
	vpmaddwd zmm4, zmm0, zmm11
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+128]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+192]
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm1, zmm1, zmm8
	vpsrld zmm0, zmm0, 8
	vpsrld zmm1, zmm1, 8
	vpackssdw zmm0, zmm0, zmm1
	vpmulhw zmm0, zmm0, zmm9
	vpsrlw zmm0, zmm0, 8
	vpsubw zmm1, zmm0, zmm10
	vpsrlw zmm1, zmm1, 15
	vpmullw zmm0, zmm0, zmm1
	vpmaddwd zmm0, zmm0, zmm11
	vpackssdw zmm4, zmm4, zmm0
	vpmaddwd zmm4, zmm4, zmm12
	vpermw zmm4, zmm5, zmm4
	vpshufb zmm4, zmm4, zmm6
	vpermt2d zmm4, zmm7, zmm4
	vmovdqu YMMWORD PTR [r8], ymm4
	vextracti32x4 xmm0, zmm4, 2
	vmovdqu XMMWORD PTR [r8+32], xmm0
	add r8, 48
	add rsi, 256
	sub rcx, 1
	jne 22b
	jmp 21f
20:
	lea rax, {VG_MLDSA_W1_AVX512}
	vmovdqu32 zmm5, ZMMWORD PTR [rax]
	mov eax, 262143
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	vpbroadcastq zmm8, xmm8
	mov eax, 1074806800
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	vpbroadcastq zmm9, xmm9
	mov eax, 983055
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	vpbroadcastq zmm10, xmm10
	mov eax, 1048577
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	vpbroadcastq zmm11, xmm11
	mov eax, 16777217
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	vpbroadcastq zmm12, xmm12
	mov ecx, 4
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+64]
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm1, zmm1, zmm8
	vpsrld zmm0, zmm0, 8
	vpsrld zmm1, zmm1, 8
	vpackssdw zmm0, zmm0, zmm1
	vpmulhw zmm0, zmm0, zmm9
	vpsrlw zmm0, zmm0, 9
	vpandq zmm0, zmm0, zmm10
	vpmaddwd zmm4, zmm0, zmm11
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+128]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+192]
	vpaddd zmm0, zmm0, zmm8
	vpaddd zmm1, zmm1, zmm8
	vpsrld zmm0, zmm0, 8
	vpsrld zmm1, zmm1, 8
	vpackssdw zmm0, zmm0, zmm1
	vpmulhw zmm0, zmm0, zmm9
	vpsrlw zmm0, zmm0, 9
	vpandq zmm0, zmm0, zmm10
	vpmaddwd zmm0, zmm0, zmm11
	vpackssdw zmm4, zmm4, zmm0
	vpmaddwd zmm4, zmm4, zmm12
	vpermw zmm4, zmm5, zmm4
	vmovdqu YMMWORD PTR [r8], ymm4
	add r8, 32
	add rsi, 256
	sub rcx, 1
	jne 23b
21:
	vzeroupper
	ret
	.p2align 6
