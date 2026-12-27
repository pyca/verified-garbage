// The functions of `src/internal/vg_mldsa_montgomery_inv_ntt_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_montgomery_inv_ntt_avx512:
	mov rdx, rdi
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
	vmovdqu32 zmm5, ZMMWORD PTR [r9+512]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+576]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+256]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+320]
	vmovdqa64 zmm1, zmm16
	vpermt2d zmm1, zmm6, zmm17
	vpermt2d zmm16, zmm5, zmm17
	vpsubd zmm0, zmm16, zmm1
	vpaddd zmm16, zmm16, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+7616]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+7680]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+7744]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm17, zmm0, zmm2
	vmovdqa64 zmm1, zmm17
	vpermt2d zmm1, zmm7, zmm16
	vpermt2d zmm17, zmm8, zmm16
	vmovdqa64 zmm16, zmm1
	vmovdqa64 zmm1, zmm18
	vpermt2d zmm1, zmm6, zmm19
	vpermt2d zmm18, zmm5, zmm19
	vpsubd zmm0, zmm18, zmm1
	vpaddd zmm18, zmm18, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+7424]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+7488]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+7552]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm19, zmm0, zmm2
	vmovdqa64 zmm1, zmm19
	vpermt2d zmm1, zmm7, zmm18
	vpermt2d zmm19, zmm8, zmm18
	vmovdqa64 zmm18, zmm1
	vmovdqa64 zmm1, zmm20
	vpermt2d zmm1, zmm6, zmm21
	vpermt2d zmm20, zmm5, zmm21
	vpsubd zmm0, zmm20, zmm1
	vpaddd zmm20, zmm20, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+7232]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+7296]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+7360]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm21, zmm0, zmm2
	vmovdqa64 zmm1, zmm21
	vpermt2d zmm1, zmm7, zmm20
	vpermt2d zmm21, zmm8, zmm20
	vmovdqa64 zmm20, zmm1
	vmovdqa64 zmm1, zmm22
	vpermt2d zmm1, zmm6, zmm23
	vpermt2d zmm22, zmm5, zmm23
	vpsubd zmm0, zmm22, zmm1
	vpaddd zmm22, zmm22, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+7040]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+7104]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+7168]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm23, zmm0, zmm2
	vmovdqa64 zmm1, zmm23
	vpermt2d zmm1, zmm7, zmm22
	vpermt2d zmm23, zmm8, zmm22
	vmovdqa64 zmm22, zmm1
	vmovdqa64 zmm1, zmm24
	vpermt2d zmm1, zmm6, zmm25
	vpermt2d zmm24, zmm5, zmm25
	vpsubd zmm0, zmm24, zmm1
	vpaddd zmm24, zmm24, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6848]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6912]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+6976]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm25, zmm0, zmm2
	vmovdqa64 zmm1, zmm25
	vpermt2d zmm1, zmm7, zmm24
	vpermt2d zmm25, zmm8, zmm24
	vmovdqa64 zmm24, zmm1
	vmovdqa64 zmm1, zmm26
	vpermt2d zmm1, zmm6, zmm27
	vpermt2d zmm26, zmm5, zmm27
	vpsubd zmm0, zmm26, zmm1
	vpaddd zmm26, zmm26, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6656]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6720]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+6784]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm27, zmm0, zmm2
	vmovdqa64 zmm1, zmm27
	vpermt2d zmm1, zmm7, zmm26
	vpermt2d zmm27, zmm8, zmm26
	vmovdqa64 zmm26, zmm1
	vmovdqa64 zmm1, zmm28
	vpermt2d zmm1, zmm6, zmm29
	vpermt2d zmm28, zmm5, zmm29
	vpsubd zmm0, zmm28, zmm1
	vpaddd zmm28, zmm28, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6464]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6528]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+6592]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm29, zmm0, zmm2
	vmovdqa64 zmm1, zmm29
	vpermt2d zmm1, zmm7, zmm28
	vpermt2d zmm29, zmm8, zmm28
	vmovdqa64 zmm28, zmm1
	vmovdqa64 zmm1, zmm30
	vpermt2d zmm1, zmm6, zmm31
	vpermt2d zmm30, zmm5, zmm31
	vpsubd zmm0, zmm30, zmm1
	vpaddd zmm30, zmm30, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+6272]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+6336]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+6400]
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm14
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm31, zmm0, zmm2
	vmovdqa64 zmm1, zmm31
	vpermt2d zmm1, zmm7, zmm30
	vpermt2d zmm31, zmm8, zmm30
	vmovdqa64 zmm30, zmm1
	mov r8d, 6144
	mov eax, 3
20:
	sub r8, 1152
	vmovdqu32 zmm5, ZMMWORD PTR [r9+r8*1+1152]
	vmovdqu32 zmm6, ZMMWORD PTR [r9+r8*1+1216]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+1024]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+1088]
	vpsubd zmm0, zmm16, zmm17
	vpaddd zmm16, zmm16, zmm17
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm17, zmm0, zmm2
	vmovdqa64 zmm1, zmm17
	vpermt2d zmm1, zmm5, zmm16
	vpermt2d zmm17, zmm6, zmm16
	vmovdqa64 zmm16, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+896]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+960]
	vpsubd zmm0, zmm18, zmm19
	vpaddd zmm18, zmm18, zmm19
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm19, zmm0, zmm2
	vmovdqa64 zmm1, zmm19
	vpermt2d zmm1, zmm5, zmm18
	vpermt2d zmm19, zmm6, zmm18
	vmovdqa64 zmm18, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+768]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+832]
	vpsubd zmm0, zmm20, zmm21
	vpaddd zmm20, zmm20, zmm21
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm21, zmm0, zmm2
	vmovdqa64 zmm1, zmm21
	vpermt2d zmm1, zmm5, zmm20
	vpermt2d zmm21, zmm6, zmm20
	vmovdqa64 zmm20, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+640]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+704]
	vpsubd zmm0, zmm22, zmm23
	vpaddd zmm22, zmm22, zmm23
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm23, zmm0, zmm2
	vmovdqa64 zmm1, zmm23
	vpermt2d zmm1, zmm5, zmm22
	vpermt2d zmm23, zmm6, zmm22
	vmovdqa64 zmm22, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+512]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+576]
	vpsubd zmm0, zmm24, zmm25
	vpaddd zmm24, zmm24, zmm25
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm25, zmm0, zmm2
	vmovdqa64 zmm1, zmm25
	vpermt2d zmm1, zmm5, zmm24
	vpermt2d zmm25, zmm6, zmm24
	vmovdqa64 zmm24, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+384]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+448]
	vpsubd zmm0, zmm26, zmm27
	vpaddd zmm26, zmm26, zmm27
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm27, zmm0, zmm2
	vmovdqa64 zmm1, zmm27
	vpermt2d zmm1, zmm5, zmm26
	vpermt2d zmm27, zmm6, zmm26
	vmovdqa64 zmm26, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+256]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+320]
	vpsubd zmm0, zmm28, zmm29
	vpaddd zmm28, zmm28, zmm29
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm29, zmm0, zmm2
	vmovdqa64 zmm1, zmm29
	vpermt2d zmm1, zmm5, zmm28
	vpermt2d zmm29, zmm6, zmm28
	vmovdqa64 zmm28, zmm1
	vmovdqu32 zmm13, ZMMWORD PTR [r9+r8*1+128]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+r8*1+192]
	vpsubd zmm0, zmm30, zmm31
	vpaddd zmm30, zmm30, zmm31
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm12
	vpmuldq zmm4, zmm4, zmm12
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm13
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm31, zmm0, zmm2
	vmovdqa64 zmm1, zmm31
	vpermt2d zmm1, zmm5, zmm30
	vpermt2d zmm31, zmm6, zmm30
	vmovdqa64 zmm30, zmm1
	sub rax, 1
	jne 20b
	vmovdqu32 zmm7, ZMMWORD PTR [r9+2176]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+2240]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+2304]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+2368]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2432]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+2496]
	vpsubd zmm0, zmm17, zmm16
	vpaddd zmm16, zmm16, zmm17
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm17, zmm0, zmm2
	vpsubd zmm0, zmm19, zmm18
	vpaddd zmm18, zmm18, zmm19
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm19, zmm0, zmm2
	vpsubd zmm0, zmm18, zmm16
	vpaddd zmm16, zmm16, zmm18
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm18, zmm0, zmm2
	vpsubd zmm0, zmm19, zmm17
	vpaddd zmm17, zmm17, zmm19
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm19, zmm0, zmm2
	vmovdqu32 zmm7, ZMMWORD PTR [r9+1792]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+1856]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+1920]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1984]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+2048]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+2112]
	vpsubd zmm0, zmm21, zmm20
	vpaddd zmm20, zmm20, zmm21
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm21, zmm0, zmm2
	vpsubd zmm0, zmm23, zmm22
	vpaddd zmm22, zmm22, zmm23
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm23, zmm0, zmm2
	vpsubd zmm0, zmm22, zmm20
	vpaddd zmm20, zmm20, zmm22
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm22, zmm0, zmm2
	vpsubd zmm0, zmm23, zmm21
	vpaddd zmm21, zmm21, zmm23
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm23, zmm0, zmm2
	vmovdqu32 zmm7, ZMMWORD PTR [r9+1408]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+1472]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+1536]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1600]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1664]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1728]
	vpsubd zmm0, zmm25, zmm24
	vpaddd zmm24, zmm24, zmm25
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm25, zmm0, zmm2
	vpsubd zmm0, zmm27, zmm26
	vpaddd zmm26, zmm26, zmm27
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm27, zmm0, zmm2
	vpsubd zmm0, zmm26, zmm24
	vpaddd zmm24, zmm24, zmm26
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm26, zmm0, zmm2
	vpsubd zmm0, zmm27, zmm25
	vpaddd zmm25, zmm25, zmm27
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm27, zmm0, zmm2
	vmovdqu32 zmm7, ZMMWORD PTR [r9+1024]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+1088]
	vmovdqu32 zmm10, ZMMWORD PTR [r9+1152]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+1216]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+1280]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+1344]
	vpsubd zmm0, zmm29, zmm28
	vpaddd zmm28, zmm28, zmm29
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm29, zmm0, zmm2
	vpsubd zmm0, zmm31, zmm30
	vpaddd zmm30, zmm30, zmm31
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm31, zmm0, zmm2
	vpsubd zmm0, zmm30, zmm28
	vpaddd zmm28, zmm28, zmm30
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm30, zmm0, zmm2
	vpsubd zmm0, zmm31, zmm29
	vpaddd zmm29, zmm29, zmm31
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm31, zmm0, zmm2
	vmovdqu32 zmm10, ZMMWORD PTR [r9+768]
	vmovdqu32 zmm11, ZMMWORD PTR [r9+832]
	vmovdqu32 zmm12, ZMMWORD PTR [r9+896]
	vmovdqu32 zmm13, ZMMWORD PTR [r9+960]
	vmovdqu32 zmm7, ZMMWORD PTR [r9+2560]
	vmovdqu32 zmm8, ZMMWORD PTR [r9+2624]
	vmovdqu32 zmm14, ZMMWORD PTR [r9+2688]
	vmovdqu32 zmm1, ZMMWORD PTR [r9+2752]
	vpsubd zmm0, zmm20, zmm16
	vpaddd zmm16, zmm16, zmm20
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm20, zmm0, zmm2
	vpsubd zmm0, zmm28, zmm24
	vpaddd zmm24, zmm24, zmm28
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm28, zmm0, zmm2
	vpsubd zmm3, zmm24, zmm16
	vpaddd zmm0, zmm16, zmm24
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpsubd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpaddd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vpsubd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vmovdqu32 ZMMWORD PTR [rdx], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+512], zmm3
	vpsubd zmm6, zmm28, zmm20
	vpaddd zmm5, zmm20, zmm28
	vpsrlq zmm4, zmm6, 32
	vpmuldq zmm2, zmm6, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm6, zmm6, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm6, zmm6, zmm2
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm5, zmm5, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm5, zmm5, zmm2
	vpaddd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpsubd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpaddd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vpsubd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vmovdqu32 ZMMWORD PTR [rdx+256], zmm5
	vmovdqu32 ZMMWORD PTR [rdx+768], zmm6
	vpsubd zmm0, zmm21, zmm17
	vpaddd zmm17, zmm17, zmm21
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm21, zmm0, zmm2
	vpsubd zmm0, zmm29, zmm25
	vpaddd zmm25, zmm25, zmm29
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm29, zmm0, zmm2
	vpsubd zmm3, zmm25, zmm17
	vpaddd zmm0, zmm17, zmm25
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpsubd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpaddd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vpsubd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+576], zmm3
	vpsubd zmm6, zmm29, zmm21
	vpaddd zmm5, zmm21, zmm29
	vpsrlq zmm4, zmm6, 32
	vpmuldq zmm2, zmm6, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm6, zmm6, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm6, zmm6, zmm2
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm5, zmm5, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm5, zmm5, zmm2
	vpaddd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpsubd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpaddd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vpsubd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vmovdqu32 ZMMWORD PTR [rdx+320], zmm5
	vmovdqu32 ZMMWORD PTR [rdx+832], zmm6
	vpsubd zmm0, zmm22, zmm18
	vpaddd zmm18, zmm18, zmm22
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm22, zmm0, zmm2
	vpsubd zmm0, zmm30, zmm26
	vpaddd zmm26, zmm26, zmm30
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm30, zmm0, zmm2
	vpsubd zmm3, zmm26, zmm18
	vpaddd zmm0, zmm18, zmm26
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpsubd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpaddd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vpsubd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vmovdqu32 ZMMWORD PTR [rdx+128], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+640], zmm3
	vpsubd zmm6, zmm30, zmm22
	vpaddd zmm5, zmm22, zmm30
	vpsrlq zmm4, zmm6, 32
	vpmuldq zmm2, zmm6, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm6, zmm6, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm6, zmm6, zmm2
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm5, zmm5, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm5, zmm5, zmm2
	vpaddd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpsubd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpaddd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vpsubd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vmovdqu32 ZMMWORD PTR [rdx+384], zmm5
	vmovdqu32 ZMMWORD PTR [rdx+896], zmm6
	vpsubd zmm0, zmm23, zmm19
	vpaddd zmm19, zmm19, zmm23
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm13
	vpmuldq zmm4, zmm4, zmm13
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm12
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm23, zmm0, zmm2
	vpsubd zmm0, zmm31, zmm27
	vpaddd zmm27, zmm27, zmm31
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm11
	vpmuldq zmm4, zmm4, zmm11
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm10
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm31, zmm0, zmm2
	vpsubd zmm3, zmm27, zmm19
	vpaddd zmm0, zmm19, zmm27
	vpsrlq zmm4, zmm3, 32
	vpmuldq zmm2, zmm3, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm3, zmm3, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm3, zmm3, zmm2
	vpsrlq zmm4, zmm0, 32
	vpmuldq zmm2, zmm0, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm0, zmm0, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm0, zmm0, zmm2
	vpaddd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpsubd zmm2, zmm0, zmm15
	vpminud zmm0, zmm0, zmm2
	vpaddd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vpsubd zmm2, zmm3, zmm15
	vpminud zmm3, zmm3, zmm2
	vmovdqu32 ZMMWORD PTR [rdx+192], zmm0
	vmovdqu32 ZMMWORD PTR [rdx+704], zmm3
	vpsubd zmm6, zmm31, zmm23
	vpaddd zmm5, zmm23, zmm31
	vpsrlq zmm4, zmm6, 32
	vpmuldq zmm2, zmm6, zmm8
	vpmuldq zmm4, zmm4, zmm8
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm6, zmm6, zmm7
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm6, zmm6, zmm2
	vpsrlq zmm4, zmm5, 32
	vpmuldq zmm2, zmm5, zmm1
	vpmuldq zmm4, zmm4, zmm1
	vpermt2d zmm2, zmm9, zmm4
	vpmulld zmm5, zmm5, zmm14
	vpmulld zmm2, zmm2, zmm15
	vpsubd zmm5, zmm5, zmm2
	vpaddd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpsubd zmm2, zmm5, zmm15
	vpminud zmm5, zmm5, zmm2
	vpaddd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vpsubd zmm2, zmm6, zmm15
	vpminud zmm6, zmm6, zmm2
	vmovdqu32 ZMMWORD PTR [rdx+448], zmm5
	vmovdqu32 ZMMWORD PTR [rdx+960], zmm6
	vzeroupper
	ret
	.p2align 6
