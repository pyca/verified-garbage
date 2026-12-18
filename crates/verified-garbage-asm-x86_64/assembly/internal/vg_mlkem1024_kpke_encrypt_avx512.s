// The functions of `src/internal/vg_mlkem1024_kpke_encrypt_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_kpke_encrypt_avx512:
	.cfi_startproc
	mov r11, r9
	lea r9, {VG_MLKEM_ZETAS_AVX512}
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	vmovdqu ymm1, YMMWORD PTR [r8]
	vmovdqu32 zmm2, ZMMWORD PTR [r9+10240]
	vmovdqu32 zmm3, ZMMWORD PTR [r9+5120]
	vmovdqu32 zmm4, ZMMWORD PTR [r9+10304]
	vmovdqu32 zmm5, ZMMWORD PTR [r9+5248]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+5184]
	mov r8, r11
	mov rax, rcx
	add rax, 4096
	mov r10d, 8
20:
	vpermw zmm0, zmm2, zmm1
	vpmullw zmm0, zmm0, zmm4
	vpmulhw zmm0, zmm0, zmm5
	vpandq zmm0, zmm0, zmm6
	vmovdqu32 zmm7, ZMMWORD PTR [rax]
	vpaddw zmm0, zmm0, zmm7
	vmovdqu32 ZMMWORD PTR [rax], zmm0
	vpaddw zmm2, zmm2, zmm3
	add rax, 64
	sub r10, 1
	jne 20b
	mov r10d, 4
21:
	vmovdqu32 zmm0, ZMMWORD PTR [rcx]
	vmovdqu32 zmm1, ZMMWORD PTR [rcx+64]
	vmovdqu32 zmm2, ZMMWORD PTR [rcx+128]
	vmovdqu32 zmm3, ZMMWORD PTR [rcx+192]
	vmovdqu32 zmm4, ZMMWORD PTR [rcx+256]
	vmovdqu32 zmm5, ZMMWORD PTR [rcx+320]
	vmovdqu32 zmm6, ZMMWORD PTR [rcx+384]
	vmovdqu32 zmm7, ZMMWORD PTR [rcx+448]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1088]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1152]
	vpmullw zmm8, zmm4, zmm12
	vpmulhw zmm4, zmm4, zmm11
	vpmulhw zmm8, zmm8, zmm15
	vpsubw zmm4, zmm4, zmm8
	vpsubw zmm8, zmm0, zmm4
	vpaddw zmm0, zmm0, zmm4
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm1, zmm5
	vpaddw zmm1, zmm1, zmm5
	vpmullw zmm5, zmm6, zmm12
	vpmulhw zmm6, zmm6, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm6, zmm6, zmm5
	vpsubw zmm5, zmm2, zmm6
	vpaddw zmm2, zmm2, zmm6
	vpmullw zmm6, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm7, zmm7, zmm6
	vpsubw zmm6, zmm3, zmm7
	vpaddw zmm3, zmm3, zmm7
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1216]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1280]
	vpmullw zmm7, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm7, zmm7, zmm15
	vpsubw zmm2, zmm2, zmm7
	vpsubw zmm7, zmm0, zmm2
	vpaddw zmm0, zmm0, zmm2
	vpmullw zmm2, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm3, zmm3, zmm2
	vpsubw zmm2, zmm1, zmm3
	vpaddw zmm1, zmm1, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1344]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1408]
	vpmullw zmm3, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm3, zmm3, zmm15
	vpsubw zmm5, zmm5, zmm3
	vpsubw zmm3, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vpmullw zmm5, zmm6, zmm12
	vpmulhw zmm6, zmm6, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm6, zmm6, zmm5
	vpsubw zmm5, zmm4, zmm6
	vpaddw zmm4, zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1472]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1536]
	vpmullw zmm6, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm1, zmm1, zmm6
	vpsubw zmm6, zmm0, zmm1
	vpaddw zmm0, zmm0, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1600]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1664]
	vpmullw zmm1, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm2, zmm2, zmm1
	vpsubw zmm1, zmm7, zmm2
	vpaddw zmm7, zmm7, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1728]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1792]
	vpmullw zmm2, zmm4, zmm12
	vpmulhw zmm4, zmm4, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm4, zmm4, zmm2
	vpsubw zmm2, zmm8, zmm4
	vpaddw zmm8, zmm8, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1856]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1920]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqu32 zmm13, ZMMWORD PTR [r9+64]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+128]
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1984]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2048]
	vpmullw zmm6, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm5, zmm5, zmm6
	vpsubw zmm6, zmm0, zmm5
	vpaddw zmm0, zmm0, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2112]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2176]
	vpmullw zmm1, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm5, zmm5, zmm1
	vpsubw zmm1, zmm7, zmm5
	vpaddw zmm7, zmm7, zmm5
	vmovdqa64 zmm5, zmm8
	vpermt2d zmm5, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2240]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2304]
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vmovdqa64 zmm5, zmm3
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2368]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2432]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2496]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2560]
	vpmullw zmm6, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm5, zmm5, zmm6
	vpsubw zmm6, zmm0, zmm5
	vpaddw zmm0, zmm0, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2624]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2688]
	vpmullw zmm1, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm5, zmm5, zmm1
	vpsubw zmm1, zmm7, zmm5
	vpaddw zmm7, zmm7, zmm5
	vmovdqa64 zmm5, zmm8
	vpermt2d zmm5, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2752]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2816]
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vmovdqa64 zmm5, zmm3
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2880]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2944]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3008]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3072]
	vpmullw zmm6, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm5, zmm5, zmm6
	vpsubw zmm6, zmm0, zmm5
	vpaddw zmm0, zmm0, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3136]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3200]
	vpmullw zmm1, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm5, zmm5, zmm1
	vpsubw zmm1, zmm7, zmm5
	vpaddw zmm7, zmm7, zmm5
	vmovdqa64 zmm5, zmm8
	vpermt2d zmm5, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3264]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3328]
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vmovdqa64 zmm5, zmm3
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3392]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3456]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3520]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3584]
	vpmullw zmm6, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm5, zmm5, zmm6
	vpsubw zmm6, zmm0, zmm5
	vpaddw zmm0, zmm0, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3648]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3712]
	vpmullw zmm1, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm5, zmm5, zmm1
	vpsubw zmm1, zmm7, zmm5
	vpaddw zmm7, zmm7, zmm5
	vmovdqa64 zmm5, zmm8
	vpermt2d zmm5, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3776]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3840]
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm8, zmm5
	vpaddw zmm8, zmm8, zmm5
	vmovdqa64 zmm5, zmm3
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3904]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3968]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vpsubw zmm4, zmm3, zmm5
	vpaddw zmm3, zmm3, zmm5
	vmovdqa64 zmm5, zmm0
	vpermt2d zmm5, zmm14, zmm6
	vpermt2d zmm0, zmm13, zmm6
	vmovdqa64 zmm6, zmm7
	vpermt2d zmm6, zmm14, zmm1
	vpermt2d zmm7, zmm13, zmm1
	vmovdqa64 zmm1, zmm8
	vpermt2d zmm1, zmm14, zmm2
	vpermt2d zmm8, zmm13, zmm2
	vmovdqa64 zmm2, zmm3
	vpermt2d zmm2, zmm14, zmm4
	vpermt2d zmm3, zmm13, zmm4
	vmovdqu32 zmm13, ZMMWORD PTR [r9+704]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+768]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4032]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4096]
	vmovdqa64 zmm9, zmm0
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm0, zmm14
	vpmulhw zmm0, zmm0, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm0, zmm0, zmm10
	vprold zmm0, zmm0, 16
	vmovdqu32 ZMMWORD PTR [r11], zmm9
	vmovdqu32 ZMMWORD PTR [r11+512], zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4160]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4224]
	vmovdqa64 zmm9, zmm5
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm5, zmm14
	vpmulhw zmm5, zmm5, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm5, zmm5, zmm10
	vprold zmm5, zmm5, 16
	vmovdqu32 ZMMWORD PTR [r11+64], zmm9
	vmovdqu32 ZMMWORD PTR [r11+576], zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4288]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4352]
	vmovdqa64 zmm9, zmm7
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm7, zmm14
	vpmulhw zmm7, zmm7, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm7, zmm7, zmm10
	vprold zmm7, zmm7, 16
	vmovdqu32 ZMMWORD PTR [r11+128], zmm9
	vmovdqu32 ZMMWORD PTR [r11+640], zmm7
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4416]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4480]
	vmovdqa64 zmm9, zmm6
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm6, zmm14
	vpmulhw zmm6, zmm6, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm6, zmm6, zmm10
	vprold zmm6, zmm6, 16
	vmovdqu32 ZMMWORD PTR [r11+192], zmm9
	vmovdqu32 ZMMWORD PTR [r11+704], zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4544]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4608]
	vmovdqa64 zmm9, zmm8
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm8, zmm14
	vpmulhw zmm8, zmm8, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm8, zmm8, zmm10
	vprold zmm8, zmm8, 16
	vmovdqu32 ZMMWORD PTR [r11+256], zmm9
	vmovdqu32 ZMMWORD PTR [r11+768], zmm8
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4672]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4736]
	vmovdqa64 zmm9, zmm1
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm1, zmm14
	vpmulhw zmm1, zmm1, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm1, zmm1, zmm10
	vprold zmm1, zmm1, 16
	vmovdqu32 ZMMWORD PTR [r11+320], zmm9
	vmovdqu32 ZMMWORD PTR [r11+832], zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4800]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4864]
	vmovdqa64 zmm9, zmm3
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm3, zmm14
	vpmulhw zmm3, zmm3, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm3, zmm3, zmm10
	vprold zmm3, zmm3, 16
	vmovdqu32 ZMMWORD PTR [r11+384], zmm9
	vmovdqu32 ZMMWORD PTR [r11+896], zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+4928]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4992]
	vmovdqa64 zmm9, zmm2
	vpmullw zmm10, zmm9, zmm12
	vpmulhw zmm9, zmm9, zmm11
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm9, zmm9, zmm10
	vpmullw zmm10, zmm2, zmm14
	vpmulhw zmm2, zmm2, zmm13
	vpmulhw zmm10, zmm10, zmm15
	vpsubw zmm2, zmm2, zmm10
	vprold zmm2, zmm2, 16
	vmovdqu32 ZMMWORD PTR [r11+448], zmm9
	vmovdqu32 ZMMWORD PTR [r11+960], zmm2
	add rcx, 512
	add r11, 1024
	sub r10, 1
	jne 21b
	vmovdqu32 zmm5, ZMMWORD PTR [r9+6720]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+6784]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+6976]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+7040]
	vmovdqu32 zmm9, ZMMWORD PTR [r9+6848]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+6912]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+7232]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5312]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+5376]
	mov r10, rcx
	mov rax, rdi
	mov rdi, r11
	mov r11, rax
	mov eax, 0
	mov ecx, 8
22:
	vmovdqu32 zmm1, ZMMWORD PTR [rdx]
	vpermw zmm0, zmm5, zmm1
	vpermw zmm1, zmm6, zmm1
	vpsrlvw zmm0, zmm0, zmm9
	vpmullw zmm1, zmm1, zmm10
	vporq zmm0, zmm0, zmm1
	vpandq zmm0, zmm0, zmm11
	vpsubw zmm0, zmm0, zmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+512]
	vpmaddwd zmm3, zmm0, zmm1
	vpmaddwd zmm4, zmm0, zmm2
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
	vpermw zmm0, zmm7, zmm1
	vpermw zmm1, zmm8, zmm1
	vpsrlvw zmm0, zmm0, zmm9
	vpmullw zmm1, zmm1, zmm10
	vporq zmm0, zmm0, zmm1
	vpandq zmm0, zmm0, zmm11
	vpsubw zmm0, zmm0, zmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+1024]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+1536]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+752]
	vpermw zmm0, zmm7, zmm1
	vpermw zmm1, zmm8, zmm1
	vpsrlvw zmm0, zmm0, zmm9
	vpmullw zmm1, zmm1, zmm10
	vporq zmm0, zmm0, zmm1
	vpandq zmm0, zmm0, zmm11
	vpsubw zmm0, zmm0, zmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+2048]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+2560]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm1, ZMMWORD PTR [rdx+1136]
	vpermw zmm0, zmm7, zmm1
	vpermw zmm1, zmm8, zmm1
	vpsrlvw zmm0, zmm0, zmm9
	vpmullw zmm1, zmm1, zmm10
	vporq zmm0, zmm0, zmm1
	vpandq zmm0, zmm0, zmm11
	vpsubw zmm0, zmm0, zmm15
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+3584]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vpmullw zmm1, zmm3, zmm13
	vpmullw zmm2, zmm4, zmm13
	vpmaddwd zmm1, zmm1, zmm14
	vpmaddwd zmm2, zmm2, zmm14
	vpsubd zmm3, zmm3, zmm1
	vpsubd zmm4, zmm4, zmm2
	vprold zmm3, zmm3, 16
	vporq zmm3, zmm3, zmm4
	vmovdqu32 ZMMWORD PTR [rdi+rax*1], zmm3
	add rdx, 48
	add rax, 64
	sub rcx, 1
	jne 22b
	add rdi, 1024
	mov rdx, r10
	mov r10d, 4
23:
	mov eax, 0
	mov ecx, 8
24:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+512]
	vpmaddwd zmm3, zmm0, zmm1
	vpmaddwd zmm4, zmm0, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+2048]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+1024]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+1536]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+4096]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+2048]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+2560]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rax*1+6144]
	vmovdqu32 zmm1, ZMMWORD PTR [r8+rax*1+3072]
	vmovdqu32 zmm2, ZMMWORD PTR [r8+rax*1+3584]
	vpmaddwd zmm1, zmm0, zmm1
	vpmaddwd zmm2, zmm0, zmm2
	vpaddd zmm3, zmm3, zmm1
	vpaddd zmm4, zmm4, zmm2
	vpmullw zmm1, zmm3, zmm13
	vpmullw zmm2, zmm4, zmm13
	vpmaddwd zmm1, zmm1, zmm14
	vpmaddwd zmm2, zmm2, zmm14
	vpsubd zmm3, zmm3, zmm1
	vpsubd zmm4, zmm4, zmm2
	vprold zmm3, zmm3, 16
	vporq zmm3, zmm3, zmm4
	vmovdqu32 ZMMWORD PTR [rdi+rax*1], zmm3
	add rax, 64
	sub rcx, 1
	jne 24b
	add rdi, 1024
	add rsi, 512
	sub r10, 1
	jne 23b
	sub rdi, 5120
	mov r10d, 5
25:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vmovdqu32 zmm1, ZMMWORD PTR [rdi+64]
	vmovdqu32 zmm2, ZMMWORD PTR [rdi+128]
	vmovdqu32 zmm3, ZMMWORD PTR [rdi+192]
	vmovdqu32 zmm4, ZMMWORD PTR [rdi+256]
	vmovdqu32 zmm5, ZMMWORD PTR [rdi+320]
	vmovdqu32 zmm6, ZMMWORD PTR [rdi+384]
	vmovdqu32 zmm7, ZMMWORD PTR [rdi+448]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+192]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+256]
	vmovdqa64 zmm8, zmm0
	vpermt2d zmm8, zmm14, zmm1
	vpermt2d zmm0, zmm13, zmm1
	vpsubw zmm1, zmm0, zmm8
	vpaddw zmm8, zmm8, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3904]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3968]
	vpmullw zmm0, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm1, zmm1, zmm0
	vmovdqa64 zmm0, zmm2
	vpermt2d zmm0, zmm14, zmm3
	vpermt2d zmm2, zmm13, zmm3
	vpsubw zmm3, zmm2, zmm0
	vpaddw zmm0, zmm0, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3776]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3840]
	vpmullw zmm2, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm3, zmm3, zmm2
	vmovdqa64 zmm2, zmm4
	vpermt2d zmm2, zmm14, zmm5
	vpermt2d zmm4, zmm13, zmm5
	vpsubw zmm5, zmm4, zmm2
	vpaddw zmm2, zmm2, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3648]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3712]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vmovdqa64 zmm4, zmm6
	vpermt2d zmm4, zmm14, zmm7
	vpermt2d zmm6, zmm13, zmm7
	vpsubw zmm7, zmm6, zmm4
	vpaddw zmm4, zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3520]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3584]
	vpmullw zmm6, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm7, zmm7, zmm6
	vmovdqu32 zmm13, ZMMWORD PTR [r9+448]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+512]
	vmovdqa64 zmm6, zmm1
	vpermt2d zmm6, zmm14, zmm8
	vpermt2d zmm1, zmm13, zmm8
	vpsubw zmm8, zmm1, zmm6
	vpaddw zmm6, zmm6, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3392]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3456]
	vpmullw zmm1, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm8, zmm8, zmm1
	vmovdqa64 zmm1, zmm3
	vpermt2d zmm1, zmm14, zmm0
	vpermt2d zmm3, zmm13, zmm0
	vpsubw zmm0, zmm3, zmm1
	vpaddw zmm1, zmm1, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3264]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3328]
	vpmullw zmm3, zmm0, zmm12
	vpmulhw zmm0, zmm0, zmm11
	vpmulhw zmm3, zmm3, zmm15
	vpsubw zmm0, zmm0, zmm3
	vmovdqa64 zmm3, zmm5
	vpermt2d zmm3, zmm14, zmm2
	vpermt2d zmm5, zmm13, zmm2
	vpsubw zmm2, zmm5, zmm3
	vpaddw zmm3, zmm3, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3136]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3200]
	vpmullw zmm5, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm2, zmm2, zmm5
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm7, zmm13, zmm4
	vpsubw zmm4, zmm7, zmm5
	vpaddw zmm5, zmm5, zmm7
	vmovdqu32 zmm11, ZMMWORD PTR [r9+3008]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3072]
	vpmullw zmm7, zmm4, zmm12
	vpmulhw zmm4, zmm4, zmm11
	vpmulhw zmm7, zmm7, zmm15
	vpsubw zmm4, zmm4, zmm7
	vmovdqa64 zmm7, zmm8
	vpermt2d zmm7, zmm14, zmm6
	vpermt2d zmm8, zmm13, zmm6
	vpsubw zmm6, zmm8, zmm7
	vpaddw zmm7, zmm7, zmm8
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2880]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2944]
	vpmullw zmm8, zmm6, zmm12
	vpmulhw zmm6, zmm6, zmm11
	vpmulhw zmm8, zmm8, zmm15
	vpsubw zmm6, zmm6, zmm8
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm8, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm8, zmm8, zmm15
	vpsubw zmm7, zmm7, zmm8
	vmovdqa64 zmm8, zmm0
	vpermt2d zmm8, zmm14, zmm1
	vpermt2d zmm0, zmm13, zmm1
	vpsubw zmm1, zmm0, zmm8
	vpaddw zmm8, zmm8, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2752]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2816]
	vpmullw zmm0, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm1, zmm1, zmm0
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm0, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm8, zmm8, zmm0
	vmovdqa64 zmm0, zmm2
	vpermt2d zmm0, zmm14, zmm3
	vpermt2d zmm2, zmm13, zmm3
	vpsubw zmm3, zmm2, zmm0
	vpaddw zmm0, zmm0, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2624]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2688]
	vpmullw zmm2, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm3, zmm3, zmm2
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm2, zmm0, zmm12
	vpmulhw zmm0, zmm0, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm0, zmm0, zmm2
	vmovdqa64 zmm2, zmm4
	vpermt2d zmm2, zmm14, zmm5
	vpermt2d zmm4, zmm13, zmm5
	vpsubw zmm5, zmm4, zmm2
	vpaddw zmm2, zmm2, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2496]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2560]
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm4, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm2, zmm2, zmm4
	vmovdqa64 zmm4, zmm6
	vpermt2d zmm4, zmm14, zmm7
	vpermt2d zmm6, zmm13, zmm7
	vpsubw zmm7, zmm6, zmm4
	vpaddw zmm4, zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2368]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2432]
	vpmullw zmm6, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm7, zmm7, zmm6
	vmovdqa64 zmm6, zmm1
	vpermt2d zmm6, zmm14, zmm8
	vpermt2d zmm1, zmm13, zmm8
	vpsubw zmm8, zmm1, zmm6
	vpaddw zmm6, zmm6, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2240]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2304]
	vpmullw zmm1, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm8, zmm8, zmm1
	vmovdqa64 zmm1, zmm3
	vpermt2d zmm1, zmm14, zmm0
	vpermt2d zmm3, zmm13, zmm0
	vpsubw zmm0, zmm3, zmm1
	vpaddw zmm1, zmm1, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2112]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2176]
	vpmullw zmm3, zmm0, zmm12
	vpmulhw zmm0, zmm0, zmm11
	vpmulhw zmm3, zmm3, zmm15
	vpsubw zmm0, zmm0, zmm3
	vmovdqa64 zmm3, zmm5
	vpermt2d zmm3, zmm14, zmm2
	vpermt2d zmm5, zmm13, zmm2
	vpsubw zmm2, zmm5, zmm3
	vpaddw zmm3, zmm3, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1984]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2048]
	vpmullw zmm5, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm2, zmm2, zmm5
	vmovdqu32 zmm13, ZMMWORD PTR [r9+320]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+384]
	vmovdqa64 zmm5, zmm7
	vpermt2d zmm5, zmm14, zmm4
	vpermt2d zmm7, zmm13, zmm4
	vmovdqa64 zmm4, zmm8
	vpermt2d zmm4, zmm14, zmm6
	vpermt2d zmm8, zmm13, zmm6
	vmovdqa64 zmm6, zmm0
	vpermt2d zmm6, zmm14, zmm1
	vpermt2d zmm0, zmm13, zmm1
	vmovdqa64 zmm1, zmm2
	vpermt2d zmm1, zmm14, zmm3
	vpermt2d zmm2, zmm13, zmm3
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1856]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1920]
	vpsubw zmm3, zmm5, zmm7
	vpaddw zmm7, zmm7, zmm5
	vpmullw zmm5, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm3, zmm3, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1728]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1792]
	vpsubw zmm5, zmm4, zmm8
	vpaddw zmm8, zmm8, zmm4
	vpmullw zmm4, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm5, zmm5, zmm4
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1600]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1664]
	vpsubw zmm4, zmm6, zmm0
	vpaddw zmm0, zmm0, zmm6
	vpmullw zmm6, zmm4, zmm12
	vpmulhw zmm4, zmm4, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm4, zmm4, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1472]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1536]
	vpsubw zmm6, zmm1, zmm2
	vpaddw zmm2, zmm2, zmm1
	vpmullw zmm1, zmm6, zmm12
	vpmulhw zmm6, zmm6, zmm11
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm6, zmm6, zmm1
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1344]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1408]
	vpsubw zmm1, zmm8, zmm7
	vpaddw zmm7, zmm7, zmm8
	vpmullw zmm8, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm8, zmm8, zmm15
	vpsubw zmm1, zmm1, zmm8
	vpsubw zmm8, zmm5, zmm3
	vpaddw zmm3, zmm3, zmm5
	vpmullw zmm5, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm8, zmm8, zmm5
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1216]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1280]
	vpsubw zmm5, zmm2, zmm0
	vpaddw zmm0, zmm0, zmm2
	vpmullw zmm2, zmm5, zmm12
	vpmulhw zmm5, zmm5, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vpsubw zmm2, zmm6, zmm4
	vpaddw zmm4, zmm4, zmm6
	vpmullw zmm6, zmm2, zmm12
	vpmulhw zmm2, zmm2, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm2, zmm2, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+640]
	vpmullw zmm6, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm6, zmm6, zmm15
	vpsubw zmm7, zmm7, zmm6
	vmovdqu32 zmm11, ZMMWORD PTR [r9+832]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+896]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+960]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+1024]
	vpsubw zmm6, zmm0, zmm7
	vpaddw zmm7, zmm7, zmm0
	vpmullw zmm0, zmm7, zmm12
	vpmulhw zmm7, zmm7, zmm11
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm7, zmm7, zmm0
	vpmullw zmm0, zmm6, zmm14
	vpmulhw zmm6, zmm6, zmm13
	vpmulhw zmm0, zmm0, zmm15
	vpsubw zmm6, zmm6, zmm0
	vpsubw zmm0, zmm4, zmm3
	vpaddw zmm3, zmm3, zmm4
	vpmullw zmm4, zmm3, zmm12
	vpmulhw zmm3, zmm3, zmm11
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm3, zmm3, zmm4
	vpmullw zmm4, zmm0, zmm14
	vpmulhw zmm0, zmm0, zmm13
	vpmulhw zmm4, zmm4, zmm15
	vpsubw zmm0, zmm0, zmm4
	vpsubw zmm4, zmm5, zmm1
	vpaddw zmm1, zmm1, zmm5
	vpmullw zmm5, zmm1, zmm12
	vpmulhw zmm1, zmm1, zmm11
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm1, zmm1, zmm5
	vpmullw zmm5, zmm4, zmm14
	vpmulhw zmm4, zmm4, zmm13
	vpmulhw zmm5, zmm5, zmm15
	vpsubw zmm4, zmm4, zmm5
	vpsubw zmm5, zmm2, zmm8
	vpaddw zmm8, zmm8, zmm2
	vpmullw zmm2, zmm8, zmm12
	vpmulhw zmm8, zmm8, zmm11
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm8, zmm8, zmm2
	vpmullw zmm2, zmm5, zmm14
	vpmulhw zmm5, zmm5, zmm13
	vpmulhw zmm2, zmm2, zmm15
	vpsubw zmm5, zmm5, zmm2
	vmovdqu32 zmm14, ZMMWORD PTR [r9+5248]
	vpmulhw zmm2, zmm7, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm7, zmm7, zmm2
	vmovdqu32 ZMMWORD PTR [rdi], zmm7
	vpmulhw zmm2, zmm3, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm3, zmm3, zmm2
	vmovdqu32 ZMMWORD PTR [rdi+64], zmm3
	vpmulhw zmm2, zmm1, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm1, zmm1, zmm2
	vmovdqu32 ZMMWORD PTR [rdi+128], zmm1
	vpmulhw zmm2, zmm8, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm8, zmm8, zmm2
	vmovdqu32 ZMMWORD PTR [rdi+192], zmm8
	vpmulhw zmm2, zmm6, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm6, zmm6, zmm2
	vmovdqu32 ZMMWORD PTR [rdi+256], zmm6
	vpmulhw zmm2, zmm0, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm0, zmm0, zmm2
	vmovdqu32 ZMMWORD PTR [rdi+320], zmm0
	vpmulhw zmm2, zmm4, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm4, zmm4, zmm2
	vmovdqu32 ZMMWORD PTR [rdi+384], zmm4
	vpmulhw zmm2, zmm5, zmm14
	vpandq zmm2, zmm2, zmm15
	vpaddw zmm5, zmm5, zmm2
	vmovdqu32 ZMMWORD PTR [rdi+448], zmm5
	add rdi, 1024
	sub r10, 1
	jne 25b
	sub rdi, 4096
	vmovdqu32 zmm12, ZMMWORD PTR [r9+8192]
	vmovdqu32 zmm4, ZMMWORD PTR [r9+8256]
	vmovdqu32 zmm5, ZMMWORD PTR [r9+8320]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+8384]
	vmovdqu32 zmm9, ZMMWORD PTR [r9+8448]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+8512]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+8576]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+5056]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+5312]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+5248]
	movabs rax, 17592186044415
	mov r10d, 4
26:
	mov ecx, 8
27:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx]
	vpaddw zmm0, zmm0, zmm1
	vpaddw zmm0, zmm0, zmm12
	vpmullw zmm1, zmm0, zmm5
	vpmulhw zmm0, zmm0, zmm4
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm0, zmm0, zmm1
	vpmulhw zmm1, zmm0, zmm14
	vpandq zmm1, zmm1, zmm15
	vpaddw zmm0, zmm0, zmm1
	vpsubw zmm0, zmm6, zmm0
	vpmullw zmm0, zmm0, zmm7
	vpandq zmm0, zmm0, zmm8
	vmovdqu32 zmm1, ZMMWORD PTR [r9+8640]
	vmovdqu32 zmm2, ZMMWORD PTR [r9+8704]
	vmovdqu32 zmm3, ZMMWORD PTR [r9+8768]
	vpermw zmm1, zmm1, zmm0
	vpermw zmm2, zmm2, zmm0
	vpermw zmm3, zmm3, zmm0
	vpsrlvw zmm1, zmm1, zmm9
	vpmullw zmm2, zmm2, zmm10
	vpmullw zmm3, zmm3, zmm11
	vporq zmm1, zmm1, zmm2
	vporq zmm1, zmm1, zmm3
	kmovq k1, rax
	vmovdqu8 ZMMWORD PTR [r11] {k1}, zmm1
	add rdi, 64
	add rdx, 64
	add r11, 44
	sub rcx, 1
	jne 27b
	add rdi, 512
	sub r10, 1
	jne 26b
	sub rdi, 5120
	vmovdqu32 zmm12, ZMMWORD PTR [r9+9472]
	vmovdqu32 zmm4, ZMMWORD PTR [r9+9536]
	vmovdqu32 zmm5, ZMMWORD PTR [r9+9600]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+9664]
	vmovdqu32 zmm9, ZMMWORD PTR [r9+9728]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+9792]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+9856]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+5056]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+5312]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+5248]
	mov rax, 1048575
	vmovdqu32 zmm13, ZMMWORD PTR [r9+10176]
	mov ecx, 8
28:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vmovdqu32 zmm1, ZMMWORD PTR [rdx]
	vpaddw zmm0, zmm0, zmm1
	vpaddw zmm0, zmm0, zmm12
	vpmullw zmm1, zmm0, zmm5
	vpmulhw zmm0, zmm0, zmm4
	vpmulhw zmm1, zmm1, zmm15
	vpsubw zmm0, zmm0, zmm1
	vpmulhw zmm1, zmm0, zmm14
	vpandq zmm1, zmm1, zmm15
	vpaddw zmm0, zmm0, zmm1
	vpsubw zmm0, zmm6, zmm0
	vpmullw zmm0, zmm0, zmm7
	vpandq zmm0, zmm0, zmm8
	vpmaddwd zmm0, zmm0, zmm13
	vmovdqu32 zmm1, ZMMWORD PTR [r9+9920]
	vmovdqu32 zmm2, ZMMWORD PTR [r9+9984]
	vmovdqu32 zmm3, ZMMWORD PTR [r9+10048]
	vpermw zmm1, zmm1, zmm0
	vpermw zmm2, zmm2, zmm0
	vpermw zmm3, zmm3, zmm0
	vpsrlvw zmm1, zmm1, zmm9
	vpmullw zmm2, zmm2, zmm10
	vpmullw zmm3, zmm3, zmm11
	vporq zmm1, zmm1, zmm2
	vporq zmm1, zmm1, zmm3
	kmovq k1, rax
	vmovdqu8 ZMMWORD PTR [r11] {k1}, zmm1
	add rdi, 64
	add rdx, 64
	add r11, 20
	sub rcx, 1
	jne 28b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
