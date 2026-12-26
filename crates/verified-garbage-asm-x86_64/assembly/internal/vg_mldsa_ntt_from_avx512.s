// The functions of `src/internal/vg_mldsa_ntt_from_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_ntt_from_avx512:
	.cfi_startproc
	vmovdqu64 zmm16, ZMMWORD PTR [rdx]
	vmovdqu64 zmm17, ZMMWORD PTR [rdx+64]
	vmovdqu64 zmm18, ZMMWORD PTR [rdx+128]
	vmovdqu64 zmm19, ZMMWORD PTR [rdx+192]
	vmovdqu64 zmm20, ZMMWORD PTR [rdx+256]
	vmovdqu64 zmm21, ZMMWORD PTR [rdx+320]
	vmovdqu64 zmm22, ZMMWORD PTR [rdx+384]
	vmovdqu64 zmm23, ZMMWORD PTR [rdx+448]
	vmovdqu64 zmm24, ZMMWORD PTR [rdx+512]
	vmovdqu64 zmm25, ZMMWORD PTR [rdx+576]
	vmovdqu64 zmm26, ZMMWORD PTR [rdx+640]
	vmovdqu64 zmm27, ZMMWORD PTR [rdx+704]
	vmovdqu64 zmm28, ZMMWORD PTR [rdx+768]
	vmovdqu64 zmm29, ZMMWORD PTR [rdx+832]
	vmovdqu64 zmm30, ZMMWORD PTR [rdx+896]
	vmovdqu64 zmm31, ZMMWORD PTR [rdx+960]
	lea r9, {VG_MLDSA_ZETAS_AVX512}
	vmovdqu32 zmm15, ZMMWORD PTR [r9]
	vmovdqu32 zmm9, ZMMWORD PTR [r9+64]
	mov rdx, rdi
	vmovdqu32 zmm13, ZMMWORD PTR [r9+640]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+704]
	vmovdqa64 zmm3, zmm24
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm24, zmm16, zmm3
	vpaddd zmm16, zmm16, zmm3
	vmovdqa64 zmm3, zmm25
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm25, zmm17, zmm3
	vpaddd zmm17, zmm17, zmm3
	vmovdqa64 zmm3, zmm26
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm26, zmm18, zmm3
	vpaddd zmm18, zmm18, zmm3
	vmovdqa64 zmm3, zmm27
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm27, zmm19, zmm3
	vpaddd zmm19, zmm19, zmm3
	vmovdqa64 zmm3, zmm28
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm28, zmm20, zmm3
	vpaddd zmm20, zmm20, zmm3
	vmovdqa64 zmm3, zmm29
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm29, zmm21, zmm3
	vpaddd zmm21, zmm21, zmm3
	vmovdqa64 zmm3, zmm30
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm30, zmm22, zmm3
	vpaddd zmm22, zmm22, zmm3
	vmovdqa64 zmm3, zmm31
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm31, zmm23, zmm3
	vpaddd zmm23, zmm23, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+768]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+832]
	vmovdqa64 zmm3, zmm20
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm20, zmm16, zmm3
	vpaddd zmm16, zmm16, zmm3
	vmovdqa64 zmm3, zmm21
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm21, zmm17, zmm3
	vpaddd zmm17, zmm17, zmm3
	vmovdqa64 zmm3, zmm22
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm22, zmm18, zmm3
	vpaddd zmm18, zmm18, zmm3
	vmovdqa64 zmm3, zmm23
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm23, zmm19, zmm3
	vpaddd zmm19, zmm19, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+896]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+960]
	vmovdqa64 zmm3, zmm28
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm28, zmm24, zmm3
	vpaddd zmm24, zmm24, zmm3
	vmovdqa64 zmm3, zmm29
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm29, zmm25, zmm3
	vpaddd zmm25, zmm25, zmm3
	vmovdqa64 zmm3, zmm30
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm30, zmm26, zmm3
	vpaddd zmm26, zmm26, zmm3
	vmovdqa64 zmm3, zmm31
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm31, zmm27, zmm3
	vpaddd zmm27, zmm27, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1024]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1088]
	vmovdqa64 zmm3, zmm18
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm18, zmm16, zmm3
	vpaddd zmm16, zmm16, zmm3
	vmovdqa64 zmm3, zmm19
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm19, zmm17, zmm3
	vpaddd zmm17, zmm17, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1408]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1472]
	vmovdqa64 zmm3, zmm22
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm22, zmm20, zmm3
	vpaddd zmm20, zmm20, zmm3
	vmovdqa64 zmm3, zmm23
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm23, zmm21, zmm3
	vpaddd zmm21, zmm21, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1792]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1856]
	vmovdqa64 zmm3, zmm26
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm26, zmm24, zmm3
	vpaddd zmm24, zmm24, zmm3
	vmovdqa64 zmm3, zmm27
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm27, zmm25, zmm3
	vpaddd zmm25, zmm25, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+2176]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2240]
	vmovdqa64 zmm3, zmm30
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm30, zmm28, zmm3
	vpaddd zmm28, zmm28, zmm3
	vmovdqa64 zmm3, zmm31
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm31, zmm29, zmm3
	vpaddd zmm29, zmm29, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1152]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1216]
	vmovdqa64 zmm3, zmm17
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm17, zmm16, zmm3
	vpaddd zmm16, zmm16, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1280]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1344]
	vmovdqa64 zmm3, zmm19
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm19, zmm18, zmm3
	vpaddd zmm18, zmm18, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1536]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1600]
	vmovdqa64 zmm3, zmm21
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm21, zmm20, zmm3
	vpaddd zmm20, zmm20, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1664]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1728]
	vmovdqa64 zmm3, zmm23
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm23, zmm22, zmm3
	vpaddd zmm22, zmm22, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1920]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1984]
	vmovdqa64 zmm3, zmm25
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm25, zmm24, zmm3
	vpaddd zmm24, zmm24, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+2048]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2112]
	vmovdqa64 zmm3, zmm27
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm27, zmm26, zmm3
	vpaddd zmm26, zmm26, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+2304]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2368]
	vmovdqa64 zmm3, zmm29
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm29, zmm28, zmm3
	vpaddd zmm28, zmm28, zmm3
	vmovdqu32 zmm13, ZMMWORD PTR [r9+2432]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2496]
	vmovdqa64 zmm3, zmm31
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsubd zmm31, zmm30, zmm3
	vpaddd zmm30, zmm30, zmm3
	vmovdqu32 zmm5, ZMMWORD PTR [r9+128]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+192]
	vmovdqa64 zmm0, zmm16
	vpermt2d zmm0, zmm6, zmm17
	vpermt2d zmm16, zmm5, zmm17
	vmovdqu32 zmm13, ZMMWORD PTR [r9+2816]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2880]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm17, zmm16, zmm0
	vpaddd zmm16, zmm16, zmm0
	vmovdqa64 zmm0, zmm18
	vpermt2d zmm0, zmm6, zmm19
	vpermt2d zmm18, zmm5, zmm19
	vmovdqu32 zmm13, ZMMWORD PTR [r9+2944]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3008]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm19, zmm18, zmm0
	vpaddd zmm18, zmm18, zmm0
	vmovdqa64 zmm0, zmm20
	vpermt2d zmm0, zmm6, zmm21
	vpermt2d zmm20, zmm5, zmm21
	vmovdqu32 zmm13, ZMMWORD PTR [r9+3072]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3136]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm21, zmm20, zmm0
	vpaddd zmm20, zmm20, zmm0
	vmovdqa64 zmm0, zmm22
	vpermt2d zmm0, zmm6, zmm23
	vpermt2d zmm22, zmm5, zmm23
	vmovdqu32 zmm13, ZMMWORD PTR [r9+3200]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3264]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm23, zmm22, zmm0
	vpaddd zmm22, zmm22, zmm0
	vmovdqa64 zmm0, zmm24
	vpermt2d zmm0, zmm6, zmm25
	vpermt2d zmm24, zmm5, zmm25
	vmovdqu32 zmm13, ZMMWORD PTR [r9+3328]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3392]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm25, zmm24, zmm0
	vpaddd zmm24, zmm24, zmm0
	vmovdqa64 zmm0, zmm26
	vpermt2d zmm0, zmm6, zmm27
	vpermt2d zmm26, zmm5, zmm27
	vmovdqu32 zmm13, ZMMWORD PTR [r9+3456]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3520]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm27, zmm26, zmm0
	vpaddd zmm26, zmm26, zmm0
	vmovdqa64 zmm0, zmm28
	vpermt2d zmm0, zmm6, zmm29
	vpermt2d zmm28, zmm5, zmm29
	vmovdqu32 zmm13, ZMMWORD PTR [r9+3584]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3648]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm29, zmm28, zmm0
	vpaddd zmm28, zmm28, zmm0
	vmovdqa64 zmm0, zmm30
	vpermt2d zmm0, zmm6, zmm31
	vpermt2d zmm30, zmm5, zmm31
	vmovdqu32 zmm13, ZMMWORD PTR [r9+3712]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+3776]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm31, zmm30, zmm0
	vpaddd zmm30, zmm30, zmm0
	vmovdqa64 zmm0, zmm16
	vpermt2d zmm0, zmm6, zmm17
	vpermt2d zmm16, zmm5, zmm17
	vmovdqu32 zmm13, ZMMWORD PTR [r9+3968]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4032]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm17, zmm16, zmm0
	vpaddd zmm16, zmm16, zmm0
	vmovdqa64 zmm0, zmm18
	vpermt2d zmm0, zmm6, zmm19
	vpermt2d zmm18, zmm5, zmm19
	vmovdqu32 zmm13, ZMMWORD PTR [r9+4096]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4160]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm19, zmm18, zmm0
	vpaddd zmm18, zmm18, zmm0
	vmovdqa64 zmm0, zmm20
	vpermt2d zmm0, zmm6, zmm21
	vpermt2d zmm20, zmm5, zmm21
	vmovdqu32 zmm13, ZMMWORD PTR [r9+4224]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4288]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm21, zmm20, zmm0
	vpaddd zmm20, zmm20, zmm0
	vmovdqa64 zmm0, zmm22
	vpermt2d zmm0, zmm6, zmm23
	vpermt2d zmm22, zmm5, zmm23
	vmovdqu32 zmm13, ZMMWORD PTR [r9+4352]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4416]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm23, zmm22, zmm0
	vpaddd zmm22, zmm22, zmm0
	vmovdqa64 zmm0, zmm24
	vpermt2d zmm0, zmm6, zmm25
	vpermt2d zmm24, zmm5, zmm25
	vmovdqu32 zmm13, ZMMWORD PTR [r9+4480]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4544]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm25, zmm24, zmm0
	vpaddd zmm24, zmm24, zmm0
	vmovdqa64 zmm0, zmm26
	vpermt2d zmm0, zmm6, zmm27
	vpermt2d zmm26, zmm5, zmm27
	vmovdqu32 zmm13, ZMMWORD PTR [r9+4608]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4672]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm27, zmm26, zmm0
	vpaddd zmm26, zmm26, zmm0
	vmovdqa64 zmm0, zmm28
	vpermt2d zmm0, zmm6, zmm29
	vpermt2d zmm28, zmm5, zmm29
	vmovdqu32 zmm13, ZMMWORD PTR [r9+4736]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4800]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm29, zmm28, zmm0
	vpaddd zmm28, zmm28, zmm0
	vmovdqa64 zmm0, zmm30
	vpermt2d zmm0, zmm6, zmm31
	vpermt2d zmm30, zmm5, zmm31
	vmovdqu32 zmm13, ZMMWORD PTR [r9+4864]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+4928]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm31, zmm30, zmm0
	vpaddd zmm30, zmm30, zmm0
	vmovdqa64 zmm0, zmm16
	vpermt2d zmm0, zmm6, zmm17
	vpermt2d zmm16, zmm5, zmm17
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5120]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+5184]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm17, zmm16, zmm0
	vpaddd zmm16, zmm16, zmm0
	vmovdqa64 zmm0, zmm18
	vpermt2d zmm0, zmm6, zmm19
	vpermt2d zmm18, zmm5, zmm19
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5248]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+5312]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm19, zmm18, zmm0
	vpaddd zmm18, zmm18, zmm0
	vmovdqa64 zmm0, zmm20
	vpermt2d zmm0, zmm6, zmm21
	vpermt2d zmm20, zmm5, zmm21
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5376]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+5440]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm21, zmm20, zmm0
	vpaddd zmm20, zmm20, zmm0
	vmovdqa64 zmm0, zmm22
	vpermt2d zmm0, zmm6, zmm23
	vpermt2d zmm22, zmm5, zmm23
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5504]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+5568]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm23, zmm22, zmm0
	vpaddd zmm22, zmm22, zmm0
	vmovdqa64 zmm0, zmm24
	vpermt2d zmm0, zmm6, zmm25
	vpermt2d zmm24, zmm5, zmm25
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5632]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+5696]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm25, zmm24, zmm0
	vpaddd zmm24, zmm24, zmm0
	vmovdqa64 zmm0, zmm26
	vpermt2d zmm0, zmm6, zmm27
	vpermt2d zmm26, zmm5, zmm27
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5760]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+5824]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm27, zmm26, zmm0
	vpaddd zmm26, zmm26, zmm0
	vmovdqa64 zmm0, zmm28
	vpermt2d zmm0, zmm6, zmm29
	vpermt2d zmm28, zmm5, zmm29
	vmovdqu32 zmm13, ZMMWORD PTR [r9+5888]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+5952]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm29, zmm28, zmm0
	vpaddd zmm28, zmm28, zmm0
	vmovdqa64 zmm0, zmm30
	vpermt2d zmm0, zmm6, zmm31
	vpermt2d zmm30, zmm5, zmm31
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6016]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6080]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm31, zmm30, zmm0
	vpaddd zmm30, zmm30, zmm0
	vmovdqu32 zmm5, ZMMWORD PTR [r9+256]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+320]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+384]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+448]
	vmovdqa64 zmm0, zmm16
	vpermt2d zmm0, zmm6, zmm17
	vpermt2d zmm16, zmm5, zmm17
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6272]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6336]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+6400]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm17, zmm16, zmm0
	vpaddd zmm16, zmm16, zmm0
	vmovdqa64 zmm0, zmm16
	vpermt2d zmm0, zmm8, zmm17
	vpermt2d zmm16, zmm7, zmm17
	vmovdqu64 ZMMWORD PTR [rdx], zmm16
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm0
	vmovdqa64 zmm0, zmm18
	vpermt2d zmm0, zmm6, zmm19
	vpermt2d zmm18, zmm5, zmm19
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6464]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6528]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+6592]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm19, zmm18, zmm0
	vpaddd zmm18, zmm18, zmm0
	vmovdqa64 zmm0, zmm18
	vpermt2d zmm0, zmm8, zmm19
	vpermt2d zmm18, zmm7, zmm19
	vmovdqu64 ZMMWORD PTR [rdx+128], zmm18
	vmovdqu32 ZMMWORD PTR [rdx+192], zmm0
	vmovdqa64 zmm0, zmm20
	vpermt2d zmm0, zmm6, zmm21
	vpermt2d zmm20, zmm5, zmm21
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6656]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6720]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+6784]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm21, zmm20, zmm0
	vpaddd zmm20, zmm20, zmm0
	vmovdqa64 zmm0, zmm20
	vpermt2d zmm0, zmm8, zmm21
	vpermt2d zmm20, zmm7, zmm21
	vmovdqu64 ZMMWORD PTR [rdx+256], zmm20
	vmovdqu32 ZMMWORD PTR [rdx+320], zmm0
	vmovdqa64 zmm0, zmm22
	vpermt2d zmm0, zmm6, zmm23
	vpermt2d zmm22, zmm5, zmm23
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6848]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6912]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+6976]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm23, zmm22, zmm0
	vpaddd zmm22, zmm22, zmm0
	vmovdqa64 zmm0, zmm22
	vpermt2d zmm0, zmm8, zmm23
	vpermt2d zmm22, zmm7, zmm23
	vmovdqu64 ZMMWORD PTR [rdx+384], zmm22
	vmovdqu32 ZMMWORD PTR [rdx+448], zmm0
	vmovdqa64 zmm0, zmm24
	vpermt2d zmm0, zmm6, zmm25
	vpermt2d zmm24, zmm5, zmm25
	vmovdqu32 zmm13, ZMMWORD PTR [r9+7040]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+7104]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+7168]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm25, zmm24, zmm0
	vpaddd zmm24, zmm24, zmm0
	vmovdqa64 zmm0, zmm24
	vpermt2d zmm0, zmm8, zmm25
	vpermt2d zmm24, zmm7, zmm25
	vmovdqu64 ZMMWORD PTR [rdx+512], zmm24
	vmovdqu32 ZMMWORD PTR [rdx+576], zmm0
	vmovdqa64 zmm0, zmm26
	vpermt2d zmm0, zmm6, zmm27
	vpermt2d zmm26, zmm5, zmm27
	vmovdqu32 zmm13, ZMMWORD PTR [r9+7232]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+7296]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+7360]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm27, zmm26, zmm0
	vpaddd zmm26, zmm26, zmm0
	vmovdqa64 zmm0, zmm26
	vpermt2d zmm0, zmm8, zmm27
	vpermt2d zmm26, zmm7, zmm27
	vmovdqu64 ZMMWORD PTR [rdx+640], zmm26
	vmovdqu32 ZMMWORD PTR [rdx+704], zmm0
	vmovdqa64 zmm0, zmm28
	vpermt2d zmm0, zmm6, zmm29
	vpermt2d zmm28, zmm5, zmm29
	vmovdqu32 zmm13, ZMMWORD PTR [r9+7424]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+7488]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+7552]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm29, zmm28, zmm0
	vpaddd zmm28, zmm28, zmm0
	vmovdqa64 zmm0, zmm28
	vpermt2d zmm0, zmm8, zmm29
	vpermt2d zmm28, zmm7, zmm29
	vmovdqu64 ZMMWORD PTR [rdx+768], zmm28
	vmovdqu32 ZMMWORD PTR [rdx+832], zmm0
	vmovdqa64 zmm0, zmm30
	vpermt2d zmm0, zmm6, zmm31
	vpermt2d zmm30, zmm5, zmm31
	vmovdqu32 zmm13, ZMMWORD PTR [r9+7616]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+7680]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+7744]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpsubd zmm31, zmm30, zmm0
	vpaddd zmm30, zmm30, zmm0
	vmovdqa64 zmm0, zmm30
	vpermt2d zmm0, zmm8, zmm31
	vpermt2d zmm30, zmm7, zmm31
	vmovdqu64 ZMMWORD PTR [rdx+896], zmm30
	vmovdqu32 ZMMWORD PTR [rdx+960], zmm0
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
