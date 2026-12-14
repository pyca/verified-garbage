// The functions of `src/internal/vg_mlkem16_inv_acc_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_inv_acc_avx2:
	mov eax, 218172673
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	lea r8, {VG_MLKEM_NTT_ZETAS}
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpunpcklwd ymm8, ymm0, ymm1
	vpunpckhwd ymm1, ymm0, ymm1
	vmovdqu ymm2, YMMWORD PTR [rdi+64]
	vmovdqu ymm3, YMMWORD PTR [rdi+96]
	vpunpcklwd ymm9, ymm2, ymm3
	vpunpckhwd ymm3, ymm2, ymm3
	vmovdqu ymm4, YMMWORD PTR [rdi+128]
	vmovdqu ymm5, YMMWORD PTR [rdi+160]
	vpunpcklwd ymm10, ymm4, ymm5
	vpunpckhwd ymm5, ymm4, ymm5
	vmovdqu ymm6, YMMWORD PTR [rdi+192]
	vmovdqu ymm7, YMMWORD PTR [rdi+224]
	vpunpcklwd ymm11, ymm6, ymm7
	vpunpckhwd ymm7, ymm6, ymm7
	vperm2i128 ymm12, ymm8, ymm1, 32
	vperm2i128 ymm1, ymm8, ymm1, 49
	vperm2i128 ymm13, ymm9, ymm3, 32
	vperm2i128 ymm3, ymm9, ymm3, 49
	vperm2i128 ymm14, ymm10, ymm5, 32
	vperm2i128 ymm5, ymm10, ymm5, 49
	vperm2i128 ymm0, ymm11, ymm7, 32
	vperm2i128 ymm7, ymm11, ymm7, 49
	vpsllq ymm2, ymm1, 32
	vpblendd ymm2, ymm12, ymm2, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm1, ymm12, ymm1, 170
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm13, ymm4, 170
	vpsrlq ymm13, ymm13, 32
	vpblendd ymm3, ymm13, ymm3, 170
	vpsllq ymm6, ymm5, 32
	vpblendd ymm6, ymm14, ymm6, 170
	vpsrlq ymm14, ymm14, 32
	vpblendd ymm5, ymm14, ymm5, 170
	vpsllq ymm8, ymm7, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vmovdqu ymm9, YMMWORD PTR [r8+2688]
	vmovdqu ymm10, YMMWORD PTR [r8+2720]
	vpsubw ymm12, ymm1, ymm2
	vpaddw ymm2, ymm2, ymm1
	vpmullw ymm11, ymm12, ymm10
	vpmulhw ymm12, ymm12, ymm9
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vmovdqu ymm13, YMMWORD PTR [r8+2752]
	vmovdqu ymm14, YMMWORD PTR [r8+2784]
	vpsubw ymm11, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm0, ymm11, ymm14
	vpmulhw ymm11, ymm11, ymm13
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm11, ymm11, ymm0
	vmovdqu ymm1, YMMWORD PTR [r8+2816]
	vmovdqu ymm9, YMMWORD PTR [r8+2848]
	vpsubw ymm0, ymm5, ymm6
	vpaddw ymm6, ymm6, ymm5
	vpmullw ymm10, ymm0, ymm9
	vpmulhw ymm0, ymm0, ymm1
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm0, ymm0, ymm10
	vmovdqu ymm3, YMMWORD PTR [r8+2880]
	vmovdqu ymm13, YMMWORD PTR [r8+2912]
	vpsubw ymm10, ymm7, ymm8
	vpaddw ymm8, ymm8, ymm7
	vpmullw ymm14, ymm10, ymm13
	vpmulhw ymm10, ymm10, ymm3
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsllq ymm5, ymm12, 32
	vpblendd ymm5, ymm2, ymm5, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm12, ymm2, ymm12, 170
	vpsllq ymm1, ymm11, 32
	vpblendd ymm1, ymm4, ymm1, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm11, ymm4, ymm11, 170
	vpsllq ymm9, ymm0, 32
	vpblendd ymm9, ymm6, ymm9, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm0, ymm6, ymm0, 170
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm8, ymm14, 170
	vpsrlq ymm8, ymm8, 32
	vpblendd ymm10, ymm8, ymm10, 170
	vmovdqu ymm7, YMMWORD PTR [r8+2944]
	vmovdqu ymm3, YMMWORD PTR [r8+2976]
	vpsubw ymm2, ymm12, ymm5
	vpaddw ymm5, ymm5, ymm12
	vpmullw ymm13, ymm2, ymm3
	vpmulhw ymm2, ymm2, ymm7
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vmovdqu ymm4, YMMWORD PTR [r8+3008]
	vmovdqu ymm6, YMMWORD PTR [r8+3040]
	vpsubw ymm13, ymm11, ymm1
	vpaddw ymm1, ymm1, ymm11
	vpmullw ymm8, ymm13, ymm6
	vpmulhw ymm13, ymm13, ymm4
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm13, ymm13, ymm8
	vmovdqu ymm12, YMMWORD PTR [r8+3072]
	vmovdqu ymm7, YMMWORD PTR [r8+3104]
	vpsubw ymm8, ymm0, ymm9
	vpaddw ymm9, ymm9, ymm0
	vpmullw ymm3, ymm8, ymm7
	vpmulhw ymm8, ymm8, ymm12
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm8, ymm8, ymm3
	vmovdqu ymm11, YMMWORD PTR [r8+3136]
	vmovdqu ymm4, YMMWORD PTR [r8+3168]
	vpsubw ymm3, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm6, ymm3, ymm4
	vpmulhw ymm3, ymm3, ymm11
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm3, ymm3, ymm6
	vpunpcklqdq ymm0, ymm5, ymm2
	vpunpckhqdq ymm2, ymm5, ymm2
	vpunpcklqdq ymm12, ymm1, ymm13
	vpunpckhqdq ymm13, ymm1, ymm13
	vpunpcklqdq ymm7, ymm9, ymm8
	vpunpckhqdq ymm8, ymm9, ymm8
	vpunpcklqdq ymm6, ymm14, ymm3
	vpunpckhqdq ymm3, ymm14, ymm3
	vmovdqu ymm10, YMMWORD PTR [r8+3200]
	vmovdqu ymm11, YMMWORD PTR [r8+3232]
	vpsubw ymm5, ymm2, ymm0
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm4, ymm5, ymm11
	vpmulhw ymm5, ymm5, ymm10
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm5, ymm5, ymm4
	vmovdqu ymm1, YMMWORD PTR [r8+3264]
	vmovdqu ymm9, YMMWORD PTR [r8+3296]
	vpsubw ymm4, ymm13, ymm12
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm14, ymm4, ymm9
	vpmulhw ymm4, ymm4, ymm1
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vmovdqu ymm2, YMMWORD PTR [r8+3328]
	vmovdqu ymm10, YMMWORD PTR [r8+3360]
	vpsubw ymm14, ymm8, ymm7
	vpaddw ymm7, ymm7, ymm8
	vpmullw ymm11, ymm14, ymm10
	vpmulhw ymm14, ymm14, ymm2
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm14, ymm14, ymm11
	vmovdqu ymm13, YMMWORD PTR [r8+3392]
	vmovdqu ymm1, YMMWORD PTR [r8+3424]
	vpsubw ymm11, ymm3, ymm6
	vpaddw ymm6, ymm6, ymm3
	vpmullw ymm9, ymm11, ymm1
	vpmulhw ymm11, ymm11, ymm13
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vperm2i128 ymm8, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vperm2i128 ymm2, ymm12, ymm4, 32
	vperm2i128 ymm4, ymm12, ymm4, 49
	vperm2i128 ymm10, ymm7, ymm14, 32
	vperm2i128 ymm14, ymm7, ymm14, 49
	vperm2i128 ymm9, ymm6, ymm11, 32
	vperm2i128 ymm11, ymm6, ymm11, 49
	vmovdqu ymm3, YMMWORD PTR [r8]
	vmovdqu ymm13, YMMWORD PTR [r8+32]
	vpmullw ymm1, ymm8, ymm13
	vpmulhw ymm8, ymm8, ymm3
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpmullw ymm0, ymm5, ymm13
	vpmulhw ymm5, ymm5, ymm3
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm5, ymm5, ymm0
	vpmullw ymm12, ymm2, ymm13
	vpmulhw ymm2, ymm2, ymm3
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpmullw ymm7, ymm4, ymm13
	vpmulhw ymm4, ymm4, ymm3
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpmullw ymm6, ymm10, ymm13
	vpmulhw ymm10, ymm10, ymm3
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpmullw ymm1, ymm14, ymm13
	vpmulhw ymm14, ymm14, ymm3
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm14, ymm14, ymm1
	vpmullw ymm0, ymm9, ymm13
	vpmulhw ymm9, ymm9, ymm3
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm9, ymm9, ymm0
	vpmullw ymm12, ymm11, ymm13
	vpmulhw ymm11, ymm11, ymm3
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm11, ymm11, ymm12
	vmovdqu ymm7, YMMWORD PTR [r8+3456]
	vmovdqu ymm6, YMMWORD PTR [r8+3488]
	vpsubw ymm0, ymm5, ymm8
	vpaddw ymm8, ymm8, ymm5
	vpmullw ymm1, ymm0, ymm6
	vpmulhw ymm0, ymm0, ymm7
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vmovdqu ymm12, YMMWORD PTR [r8+3520]
	vmovdqu ymm3, YMMWORD PTR [r8+3552]
	vpsubw ymm1, ymm4, ymm2
	vpaddw ymm2, ymm2, ymm4
	vpmullw ymm13, ymm1, ymm3
	vpmulhw ymm1, ymm1, ymm12
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm1, ymm1, ymm13
	vmovdqu ymm5, YMMWORD PTR [r8+3584]
	vmovdqu ymm7, YMMWORD PTR [r8+3616]
	vpsubw ymm13, ymm14, ymm10
	vpaddw ymm10, ymm10, ymm14
	vpmullw ymm6, ymm13, ymm7
	vpmulhw ymm13, ymm13, ymm5
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vmovdqu ymm4, YMMWORD PTR [r8+3648]
	vmovdqu ymm12, YMMWORD PTR [r8+3680]
	vpsubw ymm6, ymm11, ymm9
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm3, ymm6, ymm12
	vpmulhw ymm6, ymm6, ymm4
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm6, ymm6, ymm3
	vmovdqu ymm14, YMMWORD PTR [r8+3712]
	vmovdqu ymm5, YMMWORD PTR [r8+3744]
	vpsubw ymm3, ymm2, ymm8
	vpsubw ymm4, ymm1, ymm0
	vpaddw ymm8, ymm8, ymm2
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm7, ymm3, ymm5
	vpmullw ymm11, ymm4, ymm5
	vpmulhw ymm3, ymm3, ymm14
	vpmulhw ymm4, ymm4, ymm14
	vpmulhw ymm7, ymm7, ymm15
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm3, ymm3, ymm7
	vpsubw ymm4, ymm4, ymm11
	vmovdqu ymm12, YMMWORD PTR [r8+3776]
	vmovdqu ymm7, YMMWORD PTR [r8+3808]
	vpsubw ymm11, ymm9, ymm10
	vpsubw ymm14, ymm6, ymm13
	vpaddw ymm10, ymm10, ymm9
	vpaddw ymm13, ymm13, ymm6
	vpmullw ymm2, ymm11, ymm7
	vpmullw ymm1, ymm14, ymm7
	vpmulhw ymm11, ymm11, ymm12
	vpmulhw ymm14, ymm14, ymm12
	vpmulhw ymm2, ymm2, ymm15
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm11, ymm11, ymm2
	vpsubw ymm14, ymm14, ymm1
	vmovdqu ymm5, YMMWORD PTR [r8]
	vmovdqu ymm2, YMMWORD PTR [r8+32]
	vpmullw ymm9, ymm8, ymm2
	vpmulhw ymm8, ymm8, ymm5
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vpmullw ymm1, ymm0, ymm2
	vpmulhw ymm0, ymm0, ymm5
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm3, ymm2
	vpmulhw ymm3, ymm3, ymm5
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm3, ymm3, ymm6
	vpmullw ymm12, ymm4, ymm2
	vpmulhw ymm4, ymm4, ymm5
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm4, ymm4, ymm12
	vpmullw ymm7, ymm10, ymm2
	vpmulhw ymm10, ymm10, ymm5
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm10, ymm10, ymm7
	vpmullw ymm9, ymm13, ymm2
	vpmulhw ymm13, ymm13, ymm5
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm13, ymm13, ymm9
	vpmullw ymm1, ymm11, ymm2
	vpmulhw ymm11, ymm11, ymm5
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm11, ymm11, ymm1
	vpmullw ymm6, ymm14, ymm2
	vpmulhw ymm14, ymm14, ymm5
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm14, ymm14, ymm6
	vmovdqu ymm12, YMMWORD PTR [r8+3840]
	vmovdqu ymm7, YMMWORD PTR [r8+3872]
	vpsubw ymm1, ymm10, ymm8
	vpsubw ymm5, ymm13, ymm0
	vpaddw ymm8, ymm8, ymm10
	vpaddw ymm0, ymm0, ymm13
	vpmullw ymm9, ymm1, ymm7
	vpmullw ymm6, ymm5, ymm7
	vpmulhw ymm1, ymm1, ymm12
	vpmulhw ymm5, ymm5, ymm12
	vpmulhw ymm9, ymm9, ymm15
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm9
	vpsubw ymm5, ymm5, ymm6
	vmovdqu ymm2, YMMWORD PTR [r8+3840]
	vmovdqu ymm9, YMMWORD PTR [r8+3872]
	vpsubw ymm6, ymm11, ymm3
	vpsubw ymm12, ymm14, ymm4
	vpaddw ymm3, ymm3, ymm11
	vpaddw ymm4, ymm4, ymm14
	vpmullw ymm10, ymm6, ymm9
	vpmullw ymm13, ymm12, ymm9
	vpmulhw ymm6, ymm6, ymm2
	vpmulhw ymm12, ymm12, ymm2
	vpmulhw ymm10, ymm10, ymm15
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rsi+256], ymm8
	vmovdqu YMMWORD PTR [rsi+288], ymm0
	vmovdqu YMMWORD PTR [rsi+320], ymm3
	vmovdqu YMMWORD PTR [rsi+352], ymm4
	vmovdqu YMMWORD PTR [rsi+384], ymm1
	vmovdqu YMMWORD PTR [rsi+416], ymm5
	vmovdqu YMMWORD PTR [rsi+448], ymm6
	vmovdqu YMMWORD PTR [rsi+480], ymm12
	vmovdqu ymm0, YMMWORD PTR [rdi+256]
	vmovdqu ymm1, YMMWORD PTR [rdi+288]
	vpunpcklwd ymm8, ymm0, ymm1
	vpunpckhwd ymm1, ymm0, ymm1
	vmovdqu ymm2, YMMWORD PTR [rdi+320]
	vmovdqu ymm3, YMMWORD PTR [rdi+352]
	vpunpcklwd ymm9, ymm2, ymm3
	vpunpckhwd ymm3, ymm2, ymm3
	vmovdqu ymm4, YMMWORD PTR [rdi+384]
	vmovdqu ymm5, YMMWORD PTR [rdi+416]
	vpunpcklwd ymm10, ymm4, ymm5
	vpunpckhwd ymm5, ymm4, ymm5
	vmovdqu ymm6, YMMWORD PTR [rdi+448]
	vmovdqu ymm7, YMMWORD PTR [rdi+480]
	vpunpcklwd ymm11, ymm6, ymm7
	vpunpckhwd ymm7, ymm6, ymm7
	vperm2i128 ymm12, ymm8, ymm1, 32
	vperm2i128 ymm1, ymm8, ymm1, 49
	vperm2i128 ymm13, ymm9, ymm3, 32
	vperm2i128 ymm3, ymm9, ymm3, 49
	vperm2i128 ymm14, ymm10, ymm5, 32
	vperm2i128 ymm5, ymm10, ymm5, 49
	vperm2i128 ymm0, ymm11, ymm7, 32
	vperm2i128 ymm7, ymm11, ymm7, 49
	vpsllq ymm2, ymm1, 32
	vpblendd ymm2, ymm12, ymm2, 170
	vpsrlq ymm12, ymm12, 32
	vpblendd ymm1, ymm12, ymm1, 170
	vpsllq ymm4, ymm3, 32
	vpblendd ymm4, ymm13, ymm4, 170
	vpsrlq ymm13, ymm13, 32
	vpblendd ymm3, ymm13, ymm3, 170
	vpsllq ymm6, ymm5, 32
	vpblendd ymm6, ymm14, ymm6, 170
	vpsrlq ymm14, ymm14, 32
	vpblendd ymm5, ymm14, ymm5, 170
	vpsllq ymm8, ymm7, 32
	vpblendd ymm8, ymm0, ymm8, 170
	vpsrlq ymm0, ymm0, 32
	vpblendd ymm7, ymm0, ymm7, 170
	vmovdqu ymm9, YMMWORD PTR [r8+3904]
	vmovdqu ymm10, YMMWORD PTR [r8+3936]
	vpsubw ymm12, ymm1, ymm2
	vpaddw ymm2, ymm2, ymm1
	vpmullw ymm11, ymm12, ymm10
	vpmulhw ymm12, ymm12, ymm9
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm12, ymm12, ymm11
	vmovdqu ymm13, YMMWORD PTR [r8+3968]
	vmovdqu ymm14, YMMWORD PTR [r8+4000]
	vpsubw ymm11, ymm3, ymm4
	vpaddw ymm4, ymm4, ymm3
	vpmullw ymm0, ymm11, ymm14
	vpmulhw ymm11, ymm11, ymm13
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm11, ymm11, ymm0
	vmovdqu ymm1, YMMWORD PTR [r8+4032]
	vmovdqu ymm9, YMMWORD PTR [r8+4064]
	vpsubw ymm0, ymm5, ymm6
	vpaddw ymm6, ymm6, ymm5
	vpmullw ymm10, ymm0, ymm9
	vpmulhw ymm0, ymm0, ymm1
	vpmulhw ymm10, ymm10, ymm15
	vpsubw ymm0, ymm0, ymm10
	vmovdqu ymm3, YMMWORD PTR [r8+4096]
	vmovdqu ymm13, YMMWORD PTR [r8+4128]
	vpsubw ymm10, ymm7, ymm8
	vpaddw ymm8, ymm8, ymm7
	vpmullw ymm14, ymm10, ymm13
	vpmulhw ymm10, ymm10, ymm3
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm10, ymm10, ymm14
	vpsllq ymm5, ymm12, 32
	vpblendd ymm5, ymm2, ymm5, 170
	vpsrlq ymm2, ymm2, 32
	vpblendd ymm12, ymm2, ymm12, 170
	vpsllq ymm1, ymm11, 32
	vpblendd ymm1, ymm4, ymm1, 170
	vpsrlq ymm4, ymm4, 32
	vpblendd ymm11, ymm4, ymm11, 170
	vpsllq ymm9, ymm0, 32
	vpblendd ymm9, ymm6, ymm9, 170
	vpsrlq ymm6, ymm6, 32
	vpblendd ymm0, ymm6, ymm0, 170
	vpsllq ymm14, ymm10, 32
	vpblendd ymm14, ymm8, ymm14, 170
	vpsrlq ymm8, ymm8, 32
	vpblendd ymm10, ymm8, ymm10, 170
	vmovdqu ymm7, YMMWORD PTR [r8+4160]
	vmovdqu ymm3, YMMWORD PTR [r8+4192]
	vpsubw ymm2, ymm12, ymm5
	vpaddw ymm5, ymm5, ymm12
	vpmullw ymm13, ymm2, ymm3
	vpmulhw ymm2, ymm2, ymm7
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm2, ymm2, ymm13
	vmovdqu ymm4, YMMWORD PTR [r8+4224]
	vmovdqu ymm6, YMMWORD PTR [r8+4256]
	vpsubw ymm13, ymm11, ymm1
	vpaddw ymm1, ymm1, ymm11
	vpmullw ymm8, ymm13, ymm6
	vpmulhw ymm13, ymm13, ymm4
	vpmulhw ymm8, ymm8, ymm15
	vpsubw ymm13, ymm13, ymm8
	vmovdqu ymm12, YMMWORD PTR [r8+4288]
	vmovdqu ymm7, YMMWORD PTR [r8+4320]
	vpsubw ymm8, ymm0, ymm9
	vpaddw ymm9, ymm9, ymm0
	vpmullw ymm3, ymm8, ymm7
	vpmulhw ymm8, ymm8, ymm12
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm8, ymm8, ymm3
	vmovdqu ymm11, YMMWORD PTR [r8+4352]
	vmovdqu ymm4, YMMWORD PTR [r8+4384]
	vpsubw ymm3, ymm10, ymm14
	vpaddw ymm14, ymm14, ymm10
	vpmullw ymm6, ymm3, ymm4
	vpmulhw ymm3, ymm3, ymm11
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm3, ymm3, ymm6
	vpunpcklqdq ymm0, ymm5, ymm2
	vpunpckhqdq ymm2, ymm5, ymm2
	vpunpcklqdq ymm12, ymm1, ymm13
	vpunpckhqdq ymm13, ymm1, ymm13
	vpunpcklqdq ymm7, ymm9, ymm8
	vpunpckhqdq ymm8, ymm9, ymm8
	vpunpcklqdq ymm6, ymm14, ymm3
	vpunpckhqdq ymm3, ymm14, ymm3
	vmovdqu ymm10, YMMWORD PTR [r8+4416]
	vmovdqu ymm11, YMMWORD PTR [r8+4448]
	vpsubw ymm5, ymm2, ymm0
	vpaddw ymm0, ymm0, ymm2
	vpmullw ymm4, ymm5, ymm11
	vpmulhw ymm5, ymm5, ymm10
	vpmulhw ymm4, ymm4, ymm15
	vpsubw ymm5, ymm5, ymm4
	vmovdqu ymm1, YMMWORD PTR [r8+4480]
	vmovdqu ymm9, YMMWORD PTR [r8+4512]
	vpsubw ymm4, ymm13, ymm12
	vpaddw ymm12, ymm12, ymm13
	vpmullw ymm14, ymm4, ymm9
	vpmulhw ymm4, ymm4, ymm1
	vpmulhw ymm14, ymm14, ymm15
	vpsubw ymm4, ymm4, ymm14
	vmovdqu ymm2, YMMWORD PTR [r8+4544]
	vmovdqu ymm10, YMMWORD PTR [r8+4576]
	vpsubw ymm14, ymm8, ymm7
	vpaddw ymm7, ymm7, ymm8
	vpmullw ymm11, ymm14, ymm10
	vpmulhw ymm14, ymm14, ymm2
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm14, ymm14, ymm11
	vmovdqu ymm13, YMMWORD PTR [r8+4608]
	vmovdqu ymm1, YMMWORD PTR [r8+4640]
	vpsubw ymm11, ymm3, ymm6
	vpaddw ymm6, ymm6, ymm3
	vpmullw ymm9, ymm11, ymm1
	vpmulhw ymm11, ymm11, ymm13
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm11, ymm11, ymm9
	vperm2i128 ymm8, ymm0, ymm5, 32
	vperm2i128 ymm5, ymm0, ymm5, 49
	vperm2i128 ymm2, ymm12, ymm4, 32
	vperm2i128 ymm4, ymm12, ymm4, 49
	vperm2i128 ymm10, ymm7, ymm14, 32
	vperm2i128 ymm14, ymm7, ymm14, 49
	vperm2i128 ymm9, ymm6, ymm11, 32
	vperm2i128 ymm11, ymm6, ymm11, 49
	vmovdqu ymm3, YMMWORD PTR [r8]
	vmovdqu ymm13, YMMWORD PTR [r8+32]
	vpmullw ymm1, ymm8, ymm13
	vpmulhw ymm8, ymm8, ymm3
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm8, ymm8, ymm1
	vpmullw ymm0, ymm5, ymm13
	vpmulhw ymm5, ymm5, ymm3
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm5, ymm5, ymm0
	vpmullw ymm12, ymm2, ymm13
	vpmulhw ymm2, ymm2, ymm3
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm2, ymm2, ymm12
	vpmullw ymm7, ymm4, ymm13
	vpmulhw ymm4, ymm4, ymm3
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpmullw ymm6, ymm10, ymm13
	vpmulhw ymm10, ymm10, ymm3
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm10, ymm10, ymm6
	vpmullw ymm1, ymm14, ymm13
	vpmulhw ymm14, ymm14, ymm3
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm14, ymm14, ymm1
	vpmullw ymm0, ymm9, ymm13
	vpmulhw ymm9, ymm9, ymm3
	vpmulhw ymm0, ymm0, ymm15
	vpsubw ymm9, ymm9, ymm0
	vpmullw ymm12, ymm11, ymm13
	vpmulhw ymm11, ymm11, ymm3
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm11, ymm11, ymm12
	vmovdqu ymm7, YMMWORD PTR [r8+4672]
	vmovdqu ymm6, YMMWORD PTR [r8+4704]
	vpsubw ymm0, ymm5, ymm8
	vpaddw ymm8, ymm8, ymm5
	vpmullw ymm1, ymm0, ymm6
	vpmulhw ymm0, ymm0, ymm7
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vmovdqu ymm12, YMMWORD PTR [r8+4736]
	vmovdqu ymm3, YMMWORD PTR [r8+4768]
	vpsubw ymm1, ymm4, ymm2
	vpaddw ymm2, ymm2, ymm4
	vpmullw ymm13, ymm1, ymm3
	vpmulhw ymm1, ymm1, ymm12
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm1, ymm1, ymm13
	vmovdqu ymm5, YMMWORD PTR [r8+4800]
	vmovdqu ymm7, YMMWORD PTR [r8+4832]
	vpsubw ymm13, ymm14, ymm10
	vpaddw ymm10, ymm10, ymm14
	vpmullw ymm6, ymm13, ymm7
	vpmulhw ymm13, ymm13, ymm5
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm13, ymm13, ymm6
	vmovdqu ymm4, YMMWORD PTR [r8+4864]
	vmovdqu ymm12, YMMWORD PTR [r8+4896]
	vpsubw ymm6, ymm11, ymm9
	vpaddw ymm9, ymm9, ymm11
	vpmullw ymm3, ymm6, ymm12
	vpmulhw ymm6, ymm6, ymm4
	vpmulhw ymm3, ymm3, ymm15
	vpsubw ymm6, ymm6, ymm3
	vmovdqu ymm14, YMMWORD PTR [r8+4928]
	vmovdqu ymm5, YMMWORD PTR [r8+4960]
	vpsubw ymm3, ymm2, ymm8
	vpsubw ymm4, ymm1, ymm0
	vpaddw ymm8, ymm8, ymm2
	vpaddw ymm0, ymm0, ymm1
	vpmullw ymm7, ymm3, ymm5
	vpmullw ymm11, ymm4, ymm5
	vpmulhw ymm3, ymm3, ymm14
	vpmulhw ymm4, ymm4, ymm14
	vpmulhw ymm7, ymm7, ymm15
	vpmulhw ymm11, ymm11, ymm15
	vpsubw ymm3, ymm3, ymm7
	vpsubw ymm4, ymm4, ymm11
	vmovdqu ymm12, YMMWORD PTR [r8+4992]
	vmovdqu ymm7, YMMWORD PTR [r8+5024]
	vpsubw ymm11, ymm9, ymm10
	vpsubw ymm14, ymm6, ymm13
	vpaddw ymm10, ymm10, ymm9
	vpaddw ymm13, ymm13, ymm6
	vpmullw ymm2, ymm11, ymm7
	vpmullw ymm1, ymm14, ymm7
	vpmulhw ymm11, ymm11, ymm12
	vpmulhw ymm14, ymm14, ymm12
	vpmulhw ymm2, ymm2, ymm15
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm11, ymm11, ymm2
	vpsubw ymm14, ymm14, ymm1
	vmovdqu ymm5, YMMWORD PTR [r8]
	vmovdqu ymm2, YMMWORD PTR [r8+32]
	vpmullw ymm9, ymm8, ymm2
	vpmulhw ymm8, ymm8, ymm5
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm8, ymm8, ymm9
	vpmullw ymm1, ymm0, ymm2
	vpmulhw ymm0, ymm0, ymm5
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm0, ymm0, ymm1
	vpmullw ymm6, ymm3, ymm2
	vpmulhw ymm3, ymm3, ymm5
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm3, ymm3, ymm6
	vpmullw ymm12, ymm4, ymm2
	vpmulhw ymm4, ymm4, ymm5
	vpmulhw ymm12, ymm12, ymm15
	vpsubw ymm4, ymm4, ymm12
	vpmullw ymm7, ymm10, ymm2
	vpmulhw ymm10, ymm10, ymm5
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm10, ymm10, ymm7
	vpmullw ymm9, ymm13, ymm2
	vpmulhw ymm13, ymm13, ymm5
	vpmulhw ymm9, ymm9, ymm15
	vpsubw ymm13, ymm13, ymm9
	vpmullw ymm1, ymm11, ymm2
	vpmulhw ymm11, ymm11, ymm5
	vpmulhw ymm1, ymm1, ymm15
	vpsubw ymm11, ymm11, ymm1
	vpmullw ymm6, ymm14, ymm2
	vpmulhw ymm14, ymm14, ymm5
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm14, ymm14, ymm6
	vmovdqu ymm12, YMMWORD PTR [r8+5056]
	vmovdqu ymm7, YMMWORD PTR [r8+5088]
	vpsubw ymm1, ymm10, ymm8
	vpsubw ymm5, ymm13, ymm0
	vpaddw ymm8, ymm8, ymm10
	vpaddw ymm0, ymm0, ymm13
	vpmullw ymm9, ymm1, ymm7
	vpmullw ymm6, ymm5, ymm7
	vpmulhw ymm1, ymm1, ymm12
	vpmulhw ymm5, ymm5, ymm12
	vpmulhw ymm9, ymm9, ymm15
	vpmulhw ymm6, ymm6, ymm15
	vpsubw ymm1, ymm1, ymm9
	vpsubw ymm5, ymm5, ymm6
	vmovdqu ymm2, YMMWORD PTR [r8+5056]
	vmovdqu ymm9, YMMWORD PTR [r8+5088]
	vpsubw ymm6, ymm11, ymm3
	vpsubw ymm12, ymm14, ymm4
	vpaddw ymm3, ymm3, ymm11
	vpaddw ymm4, ymm4, ymm14
	vpmullw ymm10, ymm6, ymm9
	vpmullw ymm13, ymm12, ymm9
	vpmulhw ymm6, ymm6, ymm2
	vpmulhw ymm12, ymm12, ymm2
	vpmulhw ymm10, ymm10, ymm15
	vpmulhw ymm13, ymm13, ymm15
	vpsubw ymm6, ymm6, ymm10
	vpsubw ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rsi+512], ymm8
	vmovdqu YMMWORD PTR [rsi+544], ymm0
	vmovdqu YMMWORD PTR [rsi+576], ymm3
	vmovdqu YMMWORD PTR [rsi+608], ymm4
	vmovdqu YMMWORD PTR [rsi+640], ymm1
	vmovdqu YMMWORD PTR [rsi+672], ymm5
	vmovdqu YMMWORD PTR [rsi+704], ymm6
	vmovdqu YMMWORD PTR [rsi+736], ymm12
	vmovdqu ymm12, YMMWORD PTR [r8+2560]
	vmovdqu ymm13, YMMWORD PTR [r8+2592]
	vmovdqu ymm10, YMMWORD PTR [r8+2624]
	vmovdqu ymm11, YMMWORD PTR [r8+2656]
	vpxor ymm9, ymm9, ymm9
	vmovdqu ymm4, YMMWORD PTR [rsi+256]
	vmovdqu ymm5, YMMWORD PTR [rsi+512]
	vpsubw ymm6, ymm5, ymm4
	vpaddw ymm4, ymm4, ymm5
	vpmullw ymm7, ymm6, ymm13
	vpmulhw ymm6, ymm6, ymm12
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpmullw ymm7, ymm4, ymm11
	vpmulhw ymm4, ymm4, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpsraw ymm7, ymm4, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm4, ymm4, ymm7
	vpmullw ymm7, ymm6, ymm11
	vpmulhw ymm6, ymm6, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpsraw ymm7, ymm6, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm6, ymm6, ymm7
	vpermq ymm4, ymm4, 216
	vpunpckhwd ymm7, ymm4, ymm9
	vpunpcklwd ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi], ymm4
	vmovdqu YMMWORD PTR [rdi+32], ymm7
	vpermq ymm6, ymm6, 216
	vpunpckhwd ymm7, ymm6, ymm9
	vpunpcklwd ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+512], ymm6
	vmovdqu YMMWORD PTR [rdi+544], ymm7
	vmovdqu ymm4, YMMWORD PTR [rsi+288]
	vmovdqu ymm5, YMMWORD PTR [rsi+544]
	vpsubw ymm6, ymm5, ymm4
	vpaddw ymm4, ymm4, ymm5
	vpmullw ymm7, ymm6, ymm13
	vpmulhw ymm6, ymm6, ymm12
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpmullw ymm7, ymm4, ymm11
	vpmulhw ymm4, ymm4, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpsraw ymm7, ymm4, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm4, ymm4, ymm7
	vpmullw ymm7, ymm6, ymm11
	vpmulhw ymm6, ymm6, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpsraw ymm7, ymm6, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm6, ymm6, ymm7
	vpermq ymm4, ymm4, 216
	vpunpckhwd ymm7, ymm4, ymm9
	vpunpcklwd ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+64], ymm4
	vmovdqu YMMWORD PTR [rdi+96], ymm7
	vpermq ymm6, ymm6, 216
	vpunpckhwd ymm7, ymm6, ymm9
	vpunpcklwd ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+576], ymm6
	vmovdqu YMMWORD PTR [rdi+608], ymm7
	vmovdqu ymm4, YMMWORD PTR [rsi+320]
	vmovdqu ymm5, YMMWORD PTR [rsi+576]
	vpsubw ymm6, ymm5, ymm4
	vpaddw ymm4, ymm4, ymm5
	vpmullw ymm7, ymm6, ymm13
	vpmulhw ymm6, ymm6, ymm12
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpmullw ymm7, ymm4, ymm11
	vpmulhw ymm4, ymm4, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpsraw ymm7, ymm4, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm4, ymm4, ymm7
	vpmullw ymm7, ymm6, ymm11
	vpmulhw ymm6, ymm6, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpsraw ymm7, ymm6, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm6, ymm6, ymm7
	vpermq ymm4, ymm4, 216
	vpunpckhwd ymm7, ymm4, ymm9
	vpunpcklwd ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+128], ymm4
	vmovdqu YMMWORD PTR [rdi+160], ymm7
	vpermq ymm6, ymm6, 216
	vpunpckhwd ymm7, ymm6, ymm9
	vpunpcklwd ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+640], ymm6
	vmovdqu YMMWORD PTR [rdi+672], ymm7
	vmovdqu ymm4, YMMWORD PTR [rsi+352]
	vmovdqu ymm5, YMMWORD PTR [rsi+608]
	vpsubw ymm6, ymm5, ymm4
	vpaddw ymm4, ymm4, ymm5
	vpmullw ymm7, ymm6, ymm13
	vpmulhw ymm6, ymm6, ymm12
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpmullw ymm7, ymm4, ymm11
	vpmulhw ymm4, ymm4, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpsraw ymm7, ymm4, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm4, ymm4, ymm7
	vpmullw ymm7, ymm6, ymm11
	vpmulhw ymm6, ymm6, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpsraw ymm7, ymm6, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm6, ymm6, ymm7
	vpermq ymm4, ymm4, 216
	vpunpckhwd ymm7, ymm4, ymm9
	vpunpcklwd ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+192], ymm4
	vmovdqu YMMWORD PTR [rdi+224], ymm7
	vpermq ymm6, ymm6, 216
	vpunpckhwd ymm7, ymm6, ymm9
	vpunpcklwd ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+704], ymm6
	vmovdqu YMMWORD PTR [rdi+736], ymm7
	vmovdqu ymm4, YMMWORD PTR [rsi+384]
	vmovdqu ymm5, YMMWORD PTR [rsi+640]
	vpsubw ymm6, ymm5, ymm4
	vpaddw ymm4, ymm4, ymm5
	vpmullw ymm7, ymm6, ymm13
	vpmulhw ymm6, ymm6, ymm12
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpmullw ymm7, ymm4, ymm11
	vpmulhw ymm4, ymm4, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpsraw ymm7, ymm4, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm4, ymm4, ymm7
	vpmullw ymm7, ymm6, ymm11
	vpmulhw ymm6, ymm6, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpsraw ymm7, ymm6, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm6, ymm6, ymm7
	vpermq ymm4, ymm4, 216
	vpunpckhwd ymm7, ymm4, ymm9
	vpunpcklwd ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+256], ymm4
	vmovdqu YMMWORD PTR [rdi+288], ymm7
	vpermq ymm6, ymm6, 216
	vpunpckhwd ymm7, ymm6, ymm9
	vpunpcklwd ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+768], ymm6
	vmovdqu YMMWORD PTR [rdi+800], ymm7
	vmovdqu ymm4, YMMWORD PTR [rsi+416]
	vmovdqu ymm5, YMMWORD PTR [rsi+672]
	vpsubw ymm6, ymm5, ymm4
	vpaddw ymm4, ymm4, ymm5
	vpmullw ymm7, ymm6, ymm13
	vpmulhw ymm6, ymm6, ymm12
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpmullw ymm7, ymm4, ymm11
	vpmulhw ymm4, ymm4, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpsraw ymm7, ymm4, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm4, ymm4, ymm7
	vpmullw ymm7, ymm6, ymm11
	vpmulhw ymm6, ymm6, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpsraw ymm7, ymm6, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm6, ymm6, ymm7
	vpermq ymm4, ymm4, 216
	vpunpckhwd ymm7, ymm4, ymm9
	vpunpcklwd ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+320], ymm4
	vmovdqu YMMWORD PTR [rdi+352], ymm7
	vpermq ymm6, ymm6, 216
	vpunpckhwd ymm7, ymm6, ymm9
	vpunpcklwd ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+832], ymm6
	vmovdqu YMMWORD PTR [rdi+864], ymm7
	vmovdqu ymm4, YMMWORD PTR [rsi+448]
	vmovdqu ymm5, YMMWORD PTR [rsi+704]
	vpsubw ymm6, ymm5, ymm4
	vpaddw ymm4, ymm4, ymm5
	vpmullw ymm7, ymm6, ymm13
	vpmulhw ymm6, ymm6, ymm12
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpmullw ymm7, ymm4, ymm11
	vpmulhw ymm4, ymm4, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpsraw ymm7, ymm4, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm4, ymm4, ymm7
	vpmullw ymm7, ymm6, ymm11
	vpmulhw ymm6, ymm6, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpsraw ymm7, ymm6, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm6, ymm6, ymm7
	vpermq ymm4, ymm4, 216
	vpunpckhwd ymm7, ymm4, ymm9
	vpunpcklwd ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+384], ymm4
	vmovdqu YMMWORD PTR [rdi+416], ymm7
	vpermq ymm6, ymm6, 216
	vpunpckhwd ymm7, ymm6, ymm9
	vpunpcklwd ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+896], ymm6
	vmovdqu YMMWORD PTR [rdi+928], ymm7
	vmovdqu ymm4, YMMWORD PTR [rsi+480]
	vmovdqu ymm5, YMMWORD PTR [rsi+736]
	vpsubw ymm6, ymm5, ymm4
	vpaddw ymm4, ymm4, ymm5
	vpmullw ymm7, ymm6, ymm13
	vpmulhw ymm6, ymm6, ymm12
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpmullw ymm7, ymm4, ymm11
	vpmulhw ymm4, ymm4, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm4, ymm4, ymm7
	vpsraw ymm7, ymm4, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm4, ymm4, ymm7
	vpmullw ymm7, ymm6, ymm11
	vpmulhw ymm6, ymm6, ymm10
	vpmulhw ymm7, ymm7, ymm15
	vpsubw ymm6, ymm6, ymm7
	vpsraw ymm7, ymm6, 15
	vpand ymm7, ymm7, ymm15
	vpaddw ymm6, ymm6, ymm7
	vpermq ymm4, ymm4, 216
	vpunpckhwd ymm7, ymm4, ymm9
	vpunpcklwd ymm4, ymm4, ymm9
	vmovdqu YMMWORD PTR [rdi+448], ymm4
	vmovdqu YMMWORD PTR [rdi+480], ymm7
	vpermq ymm6, ymm6, 216
	vpunpckhwd ymm7, ymm6, ymm9
	vpunpcklwd ymm6, ymm6, ymm9
	vmovdqu YMMWORD PTR [rdi+960], ymm6
	vmovdqu YMMWORD PTR [rdi+992], ymm7
	vzeroupper
	ret
	.p2align 6
