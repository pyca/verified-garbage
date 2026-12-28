// The functions of `src/internal/vg_p521_comb_cols_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb_cols_ifma:
20:
	vmovdqu64 ZMMWORD PTR [rdi+11648], zmm2
	vpermq zmm12, zmm4, 160
	vmovdqu64 ZMMWORD PTR [rdi+11712], zmm11
	vpermq zmm13, zmm3, 160
	vpermq zmm14, zmm5, 160
	vmovdqu64 ZMMWORD PTR [rdi+11776], zmm0
	vmovdqu64 ZMMWORD PTR [rdi+11840], zmm1
	vmovdqu64 ZMMWORD PTR [rdi+11904], zmm7
	valignq zmm15, zmm12, zmm13, 2
	vmovdqu64 ZMMWORD PTR [rdi+11968], zmm8
	valignq zmm16, zmm14, zmm12, 2
	vmovdqu64 ZMMWORD PTR [rdi+12032], zmm6
	valignq zmm17, zmm14, zmm12, 4
	vmovdqu64 ZMMWORD PTR [rdi+12096], zmm10
	valignq zmm18, zmm12, zmm13, 4
	valignq zmm19, zmm12, zmm13, 6
	vmovdqu64 ZMMWORD PTR [rdi+12160], zmm9
	vmovdqu64 ZMMWORD PTR [rdi+12224], zmm4
	vmovdqu64 ZMMWORD PTR [rdi+12288], zmm3
	vpaddq zmm20, zmm13, zmm13
	valignq zmm21, zmm14, zmm12, 6
	vmovdqu64 ZMMWORD PTR [rdi+12352], zmm5
	vbroadcasti32x4 zmm22, XMMWORD PTR [r11-3904]
	vbroadcasti32x4 zmm23, XMMWORD PTR [r11-3392]
	valignq zmm24, zmm20, zmm21, 2
	vbroadcasti32x4 zmm25, XMMWORD PTR [r11-3584]
	valignq zmm26, zmm20, zmm21, 4
	valignq zmm27, zmm20, zmm21, 6
	vpxord zmm28, zmm28, zmm28
	vpmadd52huq zmm28, zmm12, zmm22
	vmovdqu64 zmm29, ZMMWORD PTR [r10+2048]
	vpmadd52luq zmm29, zmm13, zmm22
	vmovdqu64 zmm30, ZMMWORD PTR [r10+2176]
	vpmadd52luq zmm30, zmm24, zmm22
	vpxord zmm31, zmm31, zmm31
	vpmadd52huq zmm31, zmm13, zmm22
	vpxord zmm14, zmm14, zmm14
	vpmadd52huq zmm14, zmm21, zmm22
	vmovdqu64 zmm20, ZMMWORD PTR [r10+2112]
	vpmadd52luq zmm20, zmm12, zmm22
	vbroadcasti32x4 zmm22, XMMWORD PTR [r11-3776]
	vpmadd52huq zmm28, zmm16, zmm23
	vpmadd52luq zmm29, zmm15, zmm23
	vpmadd52huq zmm31, zmm15, zmm23
	vpmadd52luq zmm30, zmm26, zmm23
	vpmadd52huq zmm14, zmm24, zmm23
	vpmadd52luq zmm20, zmm16, zmm23
	vbroadcasti32x4 zmm23, XMMWORD PTR [r11-3264]
	vpaddq zmm13, zmm13, zmm13
	vpmadd52huq zmm28, zmm17, zmm25
	vpmadd52luq zmm29, zmm18, zmm25
	vpmadd52luq zmm30, zmm27, zmm25
	vpmadd52huq zmm31, zmm18, zmm25
	vpmadd52luq zmm20, zmm17, zmm25
	vpmadd52huq zmm14, zmm26, zmm25
	vbroadcasti32x4 zmm25, XMMWORD PTR [r11-3456]
	vpaddq zmm15, zmm15, zmm15
	vpmadd52huq zmm28, zmm21, zmm22
	vpmadd52luq zmm29, zmm19, zmm22
	vpmadd52huq zmm31, zmm19, zmm22
	vpmadd52luq zmm30, zmm13, zmm22
	vpmadd52huq zmm14, zmm27, zmm22
	vpmadd52luq zmm20, zmm21, zmm22
	vbroadcasti32x4 zmm22, XMMWORD PTR [r11-3648]
	vpaddq zmm18, zmm18, zmm18
	vpmadd52huq zmm28, zmm24, zmm23
	vpmadd52luq zmm29, zmm12, zmm23
	vpmadd52huq zmm31, zmm12, zmm23
	vpmadd52luq zmm30, zmm15, zmm23
	vpmadd52huq zmm14, zmm13, zmm23
	vpmadd52luq zmm20, zmm24, zmm23
	vbroadcasti32x4 zmm23, XMMWORD PTR [r11-3840]
	vpaddq zmm19, zmm19, zmm19
	vpmadd52luq zmm29, zmm16, zmm25
	vpmadd52huq zmm28, zmm26, zmm25
	vpmadd52luq zmm30, zmm18, zmm25
	vpmadd52huq zmm31, zmm16, zmm25
	vpmadd52luq zmm20, zmm26, zmm25
	vpmadd52huq zmm14, zmm15, zmm25
	vbroadcasti32x4 zmm25, XMMWORD PTR [r11-3328]
	vpaddq zmm12, zmm12, zmm12
	vpmadd52huq zmm28, zmm27, zmm22
	vpmadd52luq zmm29, zmm17, zmm22
	vpmadd52huq zmm31, zmm17, zmm22
	vpmadd52luq zmm30, zmm19, zmm22
	vpmadd52huq zmm14, zmm18, zmm22
	vpmadd52luq zmm20, zmm27, zmm22
	vbroadcasti32x4 zmm22, XMMWORD PTR [r11-3520]
	vpaddq zmm16, zmm16, zmm16
	vpmadd52luq zmm29, zmm21, zmm23
	vpmadd52huq zmm28, zmm13, zmm23
	vpmadd52luq zmm30, zmm12, zmm23
	vpmadd52huq zmm31, zmm21, zmm23
	vpmadd52huq zmm14, zmm19, zmm23
	vpmadd52luq zmm20, zmm13, zmm23
	vbroadcasti32x4 zmm13, XMMWORD PTR [r11-3712]
	vpaddq zmm23, zmm17, zmm17
	vpmadd52luq zmm29, zmm24, zmm25
	vpmadd52huq zmm28, zmm15, zmm25
	vpmadd52huq zmm31, zmm24, zmm25
	vpmadd52luq zmm30, zmm16, zmm25
	vpmadd52luq zmm20, zmm15, zmm25
	vpmadd52huq zmm14, zmm12, zmm25
	vpaddq zmm17, zmm21, zmm21
	vpmadd52huq zmm28, zmm18, zmm22
	vpmadd52luq zmm29, zmm26, zmm22
	vpmadd52huq zmm31, zmm26, zmm22
	vpmadd52luq zmm30, zmm23, zmm22
	vpmadd52luq zmm20, zmm18, zmm22
	vpmadd52huq zmm14, zmm16, zmm22
	vpmadd52huq zmm28, zmm19, zmm13
	vpmadd52luq zmm29, zmm27, zmm13
	vpmadd52huq zmm31, zmm27, zmm13
	vpmadd52luq zmm30, zmm17, zmm13
	vpmadd52huq zmm14, zmm23, zmm13
	vpmadd52luq zmm20, zmm19, zmm13
	vpsllq zmm24, zmm28, 5
	vpsllq zmm15, zmm31, 5
	vpaddq zmm25, zmm30, zmm24
	vpaddq zmm12, zmm20, zmm15
	vpsllq zmm21, zmm14, 4
	vmovdqu64 zmm26, ZMMWORD PTR [r10+896]
	vmovdqu64 zmm18, ZMMWORD PTR [r10+2304]
	vpternlogq zmm26, zmm12, zmm18, 234
	vmovdqu64 zmm16, ZMMWORD PTR [r10+704]
	vpsrlvq zmm22, zmm12, zmm16
	vpaddq zmm27, zmm29, zmm21
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+11648]
	vmovdqu64 zmm23, ZMMWORD PTR [rdi+11840]
	vmovdqu64 zmm19, ZMMWORD PTR [r10+1024]
	vmovdqu64 zmm13, ZMMWORD PTR [r10+2368]
	vpternlogq zmm19, zmm25, zmm13, 234
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+11776]
	vpaddq zmm31, zmm19, zmm22
	vpsrlq zmm24, zmm27, 47
	vpaddq zmm30, zmm26, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+12416], zmm31
	vmovdqu64 zmm20, ZMMWORD PTR [r10+768]
	vmovdqu64 zmm15, ZMMWORD PTR [r10+2240]
	vpternlogq zmm20, zmm27, zmm15, 234
	vmovdqu64 ZMMWORD PTR [rdi+12480], zmm30
	vpsrlq zmm14, zmm25, 48
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+12032]
	valignq zmm16, zmm14, zmm22, 6
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+11968]
	vmovdqu64 zmm29, ZMMWORD PTR [rdi+11904]
	vpermq zmm21, zmm17, 177
	vpermq zmm13, zmm23, 177
	vpermq zmm19, zmm28, 177
	vpaddq zmm24, zmm20, zmm16
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+12096]
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+12160]
	vmovdqu64 ZMMWORD PTR [rdi+11904], zmm24
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+11712]
	vpsubq zmm12 {k6}, zmm17, zmm21
	vpsubq zmm29 {k6}, zmm23, zmm13
	vpsubq zmm18 {k6}, zmm28, zmm19
	valignq zmm15, zmm12, zmm29, 6
	vpaddq zmm30, zmm18, zmm18
	valignq zmm25, zmm29, zmm18, 2
	vpsubq zmm26 {k6}, zmm23, zmm13
	valignq zmm14, zmm12, zmm29, 2
	vpsubq zmm27 {k6}, zmm17, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+11712], zmm26
	valignq zmm22, zmm30, zmm15, 2
	vpaddq zmm16, zmm26, zmm26
	valignq zmm20, zmm30, zmm15, 4
	valignq zmm24, zmm12, zmm29, 4
	vpsubq zmm31 {k6}, zmm28, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+11968], zmm27
	vmovdqu64 ZMMWORD PTR [rdi+12032], zmm16
	valignq zmm23, zmm29, zmm18, 4
	vpaddq zmm13, zmm31, zmm31
	valignq zmm17, zmm30, zmm15, 6
	vmovdqu64 ZMMWORD PTR [rdi+12096], zmm13
	valignq zmm21, zmm29, zmm18, 6
	vmovdqu64 ZMMWORD PTR [rdi+12160], zmm31
	vbroadcasti32x4 zmm26, XMMWORD PTR [rdi+12000]
	vbroadcasti32x4 zmm19, XMMWORD PTR [rdi+11984]
	vbroadcasti32x4 zmm28, XMMWORD PTR [rdi+11968]
	vpxord zmm27, zmm27, zmm27
	vpmadd52huq zmm27, zmm18, zmm26
	vpxord zmm16, zmm16, zmm16
	vpmadd52huq zmm16, zmm29, zmm26
	vmovdqu64 zmm30, ZMMWORD PTR [r10+2816]
	vpmadd52luq zmm30, zmm29, zmm26
	vmovdqu64 zmm13, ZMMWORD PTR [r10+2880]
	vpmadd52luq zmm13, zmm22, zmm26
	vpxord zmm31, zmm31, zmm31
	vpmadd52huq zmm31, zmm15, zmm26
	vmovdqu64 zmm2, ZMMWORD PTR [r10+2752]
	vpmadd52luq zmm2, zmm18, zmm26
	vbroadcasti32x4 zmm26, XMMWORD PTR [rdi+11760]
	vpmadd52huq zmm16, zmm14, zmm19
	vpmadd52huq zmm27, zmm25, zmm19
	vpmadd52luq zmm30, zmm14, zmm19
	vpmadd52luq zmm13, zmm20, zmm19
	vpmadd52luq zmm2, zmm25, zmm19
	vpmadd52huq zmm31, zmm22, zmm19
	vbroadcasti32x4 zmm19, XMMWORD PTR [rdi+12080]
	vbroadcasti32x4 zmm11, XMMWORD PTR [rdi+12064]
	vbroadcasti32x4 zmm0, XMMWORD PTR [rdi+11744]
	vpmadd52huq zmm16, zmm24, zmm28
	vpmadd52huq zmm27, zmm23, zmm28
	vpmadd52luq zmm13, zmm17, zmm28
	vpmadd52luq zmm30, zmm24, zmm28
	vpmadd52luq zmm2, zmm23, zmm28
	vpmadd52huq zmm31, zmm20, zmm28
	vbroadcasti32x4 zmm28, XMMWORD PTR [rdi+12048]
	vpmadd52huq zmm16, zmm15, zmm26
	vpmadd52huq zmm27, zmm21, zmm26
	vpmadd52luq zmm13, zmm18, zmm19
	vpmadd52luq zmm30, zmm15, zmm26
	vpmadd52luq zmm2, zmm21, zmm26
	vpmadd52huq zmm31, zmm17, zmm26
	vbroadcasti32x4 zmm19, XMMWORD PTR [rdi+11728]
	vbroadcasti32x4 zmm26, XMMWORD PTR [rdi+12032]
	vpmadd52huq zmm16, zmm22, zmm0
	vpmadd52huq zmm27, zmm29, zmm0
	vpmadd52luq zmm13, zmm25, zmm11
	vpmadd52luq zmm30, zmm22, zmm0
	vpmadd52huq zmm31, zmm18, zmm11
	vbroadcasti32x4 zmm1, XMMWORD PTR [rdi+11712]
	vpmadd52luq zmm2, zmm29, zmm0
	vbroadcasti32x4 zmm7, XMMWORD PTR [rdi+12144]
	vpmadd52luq zmm13, zmm23, zmm28
	vpmadd52huq zmm16, zmm20, zmm19
	vpmadd52huq zmm27, zmm14, zmm19
	vpmadd52luq zmm30, zmm20, zmm19
	vpmadd52luq zmm2, zmm14, zmm19
	vpmadd52huq zmm31, zmm25, zmm28
	vbroadcasti32x4 zmm19, XMMWORD PTR [rdi+12208]
	vbroadcasti32x4 zmm28, XMMWORD PTR [rdi+12128]
	vpmadd52huq zmm16, zmm17, zmm1
	vpmadd52luq zmm13, zmm21, zmm26
	vpmadd52huq zmm27, zmm24, zmm1
	vpmadd52luq zmm30, zmm17, zmm1
	vpmadd52huq zmm31, zmm23, zmm26
	vbroadcasti32x4 zmm26, XMMWORD PTR [rdi+12192]
	vpmadd52luq zmm2, zmm24, zmm1
	vbroadcasti32x4 zmm8, XMMWORD PTR [rdi+12112]
	vpmadd52huq zmm16, zmm18, zmm7
	vpmadd52luq zmm13, zmm29, zmm7
	vpmadd52luq zmm30, zmm18, zmm7
	vpmadd52huq zmm27, zmm15, zmm19
	vpmadd52huq zmm31, zmm21, zmm7
	vbroadcasti32x4 zmm6, XMMWORD PTR [rdi+12176]
	vpmadd52luq zmm2, zmm15, zmm19
	vbroadcasti32x4 zmm19, XMMWORD PTR [rdi+12096]
	vpmadd52huq zmm16, zmm25, zmm28
	vpmadd52luq zmm13, zmm14, zmm28
	vpmadd52luq zmm30, zmm25, zmm28
	vpmadd52huq zmm27, zmm22, zmm26
	vpmadd52huq zmm31, zmm29, zmm28
	vbroadcasti32x4 zmm25, XMMWORD PTR [rdi+12160]
	vpmadd52luq zmm2, zmm22, zmm26
	vpmadd52huq zmm16, zmm23, zmm8
	vpmadd52luq zmm13, zmm24, zmm8
	vpmadd52huq zmm27, zmm20, zmm6
	vpmadd52luq zmm30, zmm23, zmm8
	vpmadd52luq zmm2, zmm20, zmm6
	vpmadd52huq zmm31, zmm14, zmm8
	vmovdqu64 zmm28, ZMMWORD PTR [rdi+11904]
	vmovdqu64 ZMMWORD PTR [rdi+11712], zmm12
	vmovdqu64 ZMMWORD PTR [rdi+11904], zmm29
	vpmadd52huq zmm16, zmm21, zmm19
	vpmadd52luq zmm13, zmm15, zmm19
	vmovdqu64 ZMMWORD PTR [rdi+11968], zmm18
	vpmadd52huq zmm27, zmm17, zmm25
	vpmadd52luq zmm30, zmm21, zmm19
	vpmadd52huq zmm31, zmm24, zmm19
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+12416]
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+12480]
	vpmadd52luq zmm2, zmm17, zmm25
	vpsllq zmm23, zmm16, 5
	vpsllq zmm20, zmm27, 5
	vpaddq zmm14, zmm13, zmm23
	vpaddq zmm12, zmm30, zmm20
	vpsllq zmm29, zmm31, 4
	vpsubq zmm12 {k7}, zmm12, zmm26
	vpsubq zmm14 {k7}, zmm14, zmm22
	vmovdqu64 zmm15, ZMMWORD PTR [r10+704]
	vpsrlvq zmm18, zmm12, zmm15
	vpsrlq zmm21, zmm14, 48
	vpaddq zmm19, zmm2, zmm29
	vpandq zmm24, zmm14, ZMMWORD PTR [r10+1024]
	vpaddq zmm17, zmm24, zmm18
	vpsubq zmm19 {k7}, zmm19, zmm28
	vpermq zmm25, zmm22, 177
	vmovdqu64 zmm16, ZMMWORD PTR [r10+2944]
	vpsllvq zmm27, zmm17, zmm16
	vpermq zmm13, zmm26, 177
	vpandq zmm23, zmm12, ZMMWORD PTR [r10+896]
	vpandq zmm20, zmm19, ZMMWORD PTR [r10+768]
	vpermq zmm30, zmm28, 177
	valignq zmm31, zmm21, zmm18, 6
	vpsrlq zmm15, zmm19, 47
	vmovdqu64 ZMMWORD PTR [rdi+12032], zmm27
	vpsubq zmm27 {k7}, zmm25, zmm17
	vpaddq zmm29, zmm23, zmm15
	vmovdqu64 zmm14, ZMMWORD PTR [r10+2944]
	vpsllvq zmm24, zmm29, zmm14
	vpaddq zmm22, zmm20, zmm31
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+11648]
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+11840]
	vmovdqa64 zmm12, zmm24
	vpsubq zmm12 {k7}, zmm13, zmm29
	vmovdqu64 ZMMWORD PTR [rdi+11648], zmm24
	vmovdqu64 zmm28, ZMMWORD PTR [r10+2944]
	vpsllvq zmm21, zmm22, zmm28
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+11776]
	vmovdqa64 zmm19, zmm21
	vpsubq zmm19 {k7}, zmm30, zmm22
	valignq zmm25, zmm27, zmm12, 2
	vmovdqu64 ZMMWORD PTR [rdi+11776], zmm21
	valignq zmm17, zmm27, zmm12, 6
	vpaddq zmm23, zmm19, zmm19
	valignq zmm15, zmm12, zmm19, 2
	vpermq zmm14, zmm16, 177
	valignq zmm20, zmm23, zmm17, 2
	vpermq zmm31, zmm26, 177
	vpaddq zmm13, zmm14, zmm14
	valignq zmm29, zmm27, zmm12, 4
	vmovdqa64 zmm24, zmm27
	vpaddq zmm24 {k6}, zmm16, zmm13
	valignq zmm28, zmm12, zmm19, 4
	vpaddq zmm30, zmm31, zmm31
	valignq zmm22, zmm12, zmm19, 6
	vmovdqa64 zmm21, zmm12
	vpaddq zmm21 {k6}, zmm26, zmm30
	vpermq zmm14, zmm18, 177
	valignq zmm13, zmm23, zmm17, 4
	valignq zmm16, zmm23, zmm17, 6
	vpaddq zmm31, zmm14, zmm14
	vpaddq zmm30, zmm21, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+11840], zmm21
	vmovdqa64 zmm26, zmm19
	vpaddq zmm26 {k6}, zmm18, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+12096], zmm24
	vmovdqu64 ZMMWORD PTR [rdi+12160], zmm30
	vpaddq zmm23, zmm26, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+12416], zmm26
	vmovdqu64 ZMMWORD PTR [rdi+12480], zmm23
	vbroadcasti32x4 zmm14, XMMWORD PTR [rdi+12128]
	vbroadcasti32x4 zmm21, XMMWORD PTR [rdi+12112]
	vbroadcasti32x4 zmm18, XMMWORD PTR [rdi+12096]
	vpxord zmm31, zmm31, zmm31
	vpmadd52huq zmm31, zmm19, zmm14
	vmovdqu64 zmm24, ZMMWORD PTR [r10+576]
	vpmadd52luq zmm24, zmm12, zmm14
	vpxord zmm30, zmm30, zmm30
	vpmadd52huq zmm30, zmm12, zmm14
	vmovdqu64 zmm26, ZMMWORD PTR [r10+640]
	vpmadd52luq zmm26, zmm20, zmm14
	vmovdqu64 zmm23, ZMMWORD PTR [r10+512]
	vpmadd52luq zmm23, zmm19, zmm14
	vpxord zmm10, zmm10, zmm10
	vpmadd52huq zmm10, zmm17, zmm14
	vbroadcasti32x4 zmm14, XMMWORD PTR [rdi+11888]
	vpmadd52huq zmm31, zmm15, zmm21
	vpmadd52luq zmm24, zmm25, zmm21
	vpmadd52huq zmm30, zmm25, zmm21
	vpmadd52luq zmm26, zmm13, zmm21
	vpmadd52huq zmm10, zmm20, zmm21
	vpmadd52luq zmm23, zmm15, zmm21
	vbroadcasti32x4 zmm21, XMMWORD PTR [rdi+12208]
	vbroadcasti32x4 zmm9, XMMWORD PTR [rdi+12192]
	vbroadcasti32x4 zmm4, XMMWORD PTR [rdi+11872]
	vpmadd52luq zmm24, zmm29, zmm18
	vpmadd52huq zmm31, zmm28, zmm18
	vpmadd52huq zmm30, zmm29, zmm18
	vpmadd52luq zmm26, zmm16, zmm18
	vpmadd52huq zmm10, zmm13, zmm18
	vpmadd52luq zmm23, zmm28, zmm18
	vbroadcasti32x4 zmm18, XMMWORD PTR [rdi+12176]
	vpmadd52luq zmm24, zmm17, zmm14
	vpmadd52huq zmm31, zmm22, zmm14
	vpmadd52luq zmm26, zmm19, zmm21
	vpmadd52huq zmm30, zmm17, zmm14
	vpmadd52luq zmm23, zmm22, zmm14
	vpmadd52huq zmm10, zmm16, zmm14
	vbroadcasti32x4 zmm21, XMMWORD PTR [rdi+11856]
	vbroadcasti32x4 zmm14, XMMWORD PTR [rdi+12160]
	vpmadd52huq zmm31, zmm12, zmm4
	vpmadd52luq zmm24, zmm20, zmm4
	vpmadd52huq zmm30, zmm20, zmm4
	vpmadd52luq zmm26, zmm15, zmm9
	vpmadd52huq zmm10, zmm19, zmm9
	vbroadcasti32x4 zmm3, XMMWORD PTR [rdi+11840]
	vpmadd52luq zmm23, zmm12, zmm4
	vbroadcasti32x4 zmm5, XMMWORD PTR [rdi+12528]
	vpmadd52huq zmm30, zmm13, zmm21
	vpmadd52huq zmm31, zmm25, zmm21
	vpmadd52luq zmm24, zmm13, zmm21
	vpmadd52luq zmm26, zmm28, zmm18
	vpmadd52huq zmm10, zmm15, zmm18
	vbroadcasti32x4 zmm18, XMMWORD PTR [rdi+12464]
	vpmadd52luq zmm23, zmm25, zmm21
	vbroadcasti32x4 zmm21, XMMWORD PTR [rdi+12512]
	vpmadd52huq zmm31, zmm29, zmm3
	vpmadd52huq zmm30, zmm16, zmm3
	vpmadd52luq zmm26, zmm22, zmm14
	vpmadd52luq zmm24, zmm16, zmm3
	vpmadd52huq zmm10, zmm28, zmm14
	vbroadcasti32x4 zmm14, XMMWORD PTR [rdi+12448]
	vpmadd52luq zmm23, zmm29, zmm3
	vbroadcasti32x4 zmm11, XMMWORD PTR [rdi+12496]
	vpmadd52huq zmm30, zmm19, zmm5
	vpmadd52huq zmm31, zmm17, zmm18
	vpmadd52luq zmm24, zmm19, zmm5
	vpmadd52luq zmm26, zmm12, zmm5
	vpmadd52luq zmm23, zmm17, zmm18
	vpmadd52huq zmm10, zmm22, zmm5
	vbroadcasti32x4 zmm18, XMMWORD PTR [rdi+12432]
	vbroadcasti32x4 zmm0, XMMWORD PTR [rdi+12480]
	vpmadd52huq zmm30, zmm15, zmm21
	vpmadd52huq zmm31, zmm20, zmm14
	vpmadd52luq zmm24, zmm15, zmm21
	vpmadd52luq zmm26, zmm25, zmm21
	vpmadd52luq zmm23, zmm20, zmm14
	vpmadd52huq zmm10, zmm12, zmm21
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdi+12416]
	vpmadd52huq zmm30, zmm28, zmm11
	vpmadd52luq zmm24, zmm28, zmm11
	vpmadd52huq zmm31, zmm13, zmm18
	vpmadd52luq zmm26, zmm29, zmm11
	vpmadd52huq zmm10, zmm25, zmm11
	vpmadd52luq zmm23, zmm13, zmm18
	vpmadd52huq zmm30, zmm22, zmm0
	vpmadd52luq zmm24, zmm22, zmm0
	vpmadd52huq zmm31, zmm16, zmm15
	vpmadd52luq zmm26, zmm17, zmm0
	vpmadd52luq zmm23, zmm16, zmm15
	vpmadd52huq zmm10, zmm29, zmm0
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+11776]
	vpsllq zmm14, zmm30, 5
	vpsllq zmm21, zmm31, 5
	vpaddq zmm28, zmm26, zmm14
	vmovdqu64 zmm25, ZMMWORD PTR [r10+1024]
	vmovdqu64 zmm13, ZMMWORD PTR [r10+1088]
	vpternlogq zmm25, zmm28, zmm13, 234
	vpsllq zmm18, zmm10, 4
	vmovdqu64 zmm22, ZMMWORD PTR [rdi+11648]
	vpaddq zmm17, zmm24, zmm21
	vpsrlq zmm16, zmm28, 48
	vmovdqu64 zmm15, ZMMWORD PTR [r10+704]
	vpsrlvq zmm29, zmm17, zmm15
	vpaddq zmm30, zmm23, zmm18
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+11712]
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+12032]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+11904]
	vpaddq zmm13, zmm25, zmm29
	vpsrlq zmm24, zmm30, 47
	vmovdqu64 zmm21, ZMMWORD PTR [rdi+11968]
	valignq zmm28, zmm16, zmm29, 6
	vmovdqu64 zmm15, ZMMWORD PTR [r10+896]
	vmovdqu64 zmm23, ZMMWORD PTR [r10+960]
	vpternlogq zmm15, zmm17, zmm23, 234
	vpaddq zmm18, zmm15, zmm24
	valignq zmm25, zmm22, zmm20, 2
	vmovdqu64 zmm16, ZMMWORD PTR [r10+768]
	vmovdqu64 zmm29, ZMMWORD PTR [r10+832]
	vpternlogq zmm16, zmm30, zmm29, 234
	valignq zmm23, zmm22, zmm20, 4
	valignq zmm17, zmm26, zmm22, 6
	vpaddq zmm15, zmm16, zmm28
	vmovdqu64 ZMMWORD PTR [rdi+11648], zmm31
	vpaddq zmm24, zmm20, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+11712], zmm14
	vpaddq zmm29, zmm14, zmm14
	valignq zmm30, zmm26, zmm22, 2
	vmovdqu64 ZMMWORD PTR [rdi+11776], zmm29
	vpaddq zmm16, zmm21, zmm21
	valignq zmm28, zmm24, zmm17, 2
	vmovdqu64 ZMMWORD PTR [rdi+11840], zmm21
	valignq zmm31, zmm24, zmm17, 4
	vmovdqu64 ZMMWORD PTR [rdi+11904], zmm16
	vpbroadcastq zmm14, QWORD PTR [rdi+11680]
	valignq zmm29, zmm24, zmm17, 6
	valignq zmm21, zmm26, zmm22, 4
	valignq zmm16, zmm22, zmm20, 6
	vpbroadcastq zmm24, QWORD PTR [rdi+11664]
	vpbroadcastq zmm1, QWORD PTR [rdi+11648]
	vpxord zmm7, zmm7, zmm7
	vpmadd52luq zmm7, zmm28, zmm14
	vpxord zmm6, zmm6, zmm6
	vpmadd52huq zmm6, zmm20, zmm14
	vpxord zmm8, zmm8, zmm8
	vpmadd52huq zmm8, zmm22, zmm14
	vpxord zmm2, zmm2, zmm2
	vpmadd52luq zmm2, zmm22, zmm14
	vpxord zmm9, zmm9, zmm9
	vpmadd52huq zmm9, zmm17, zmm14
	vpxord zmm4, zmm4, zmm4
	vpmadd52luq zmm4, zmm20, zmm14
	vpbroadcastq zmm14, QWORD PTR [rdi+11760]
	vpmadd52huq zmm6, zmm25, zmm24
	vpmadd52luq zmm7, zmm31, zmm24
	vpmadd52huq zmm8, zmm30, zmm24
	vpmadd52luq zmm2, zmm30, zmm24
	vpmadd52luq zmm4, zmm25, zmm24
	vpmadd52huq zmm9, zmm28, zmm24
	vpbroadcastq zmm24, QWORD PTR [rdi+11824]
	vpbroadcastq zmm3, QWORD PTR [rdi+11808]
	vpbroadcastq zmm5, QWORD PTR [rdi+11744]
	vpmadd52huq zmm6, zmm23, zmm1
	vpmadd52luq zmm7, zmm29, zmm1
	vpmadd52huq zmm8, zmm21, zmm1
	vpmadd52luq zmm2, zmm21, zmm1
	vpmadd52luq zmm4, zmm23, zmm1
	vpmadd52huq zmm9, zmm31, zmm1
	vpbroadcastq zmm11, QWORD PTR [rdi+11792]
	vpmadd52huq zmm6, zmm16, zmm14
	vpmadd52luq zmm7, zmm20, zmm24
	vpmadd52huq zmm8, zmm17, zmm14
	vpmadd52luq zmm2, zmm17, zmm14
	vpmadd52huq zmm9, zmm29, zmm14
	vpbroadcastq zmm24, QWORD PTR [rdi+11728]
	vpmadd52luq zmm4, zmm16, zmm14
	vpbroadcastq zmm14, QWORD PTR [rdi+11776]
	vpmadd52huq zmm6, zmm22, zmm5
	vpmadd52huq zmm8, zmm28, zmm5
	vpmadd52luq zmm7, zmm25, zmm3
	vpmadd52huq zmm9, zmm20, zmm3
	vpmadd52luq zmm2, zmm28, zmm5
	vpbroadcastq zmm0, QWORD PTR [rdi+11712]
	vpmadd52luq zmm4, zmm22, zmm5
	vpbroadcastq zmm10, QWORD PTR [rdi+11952]
	vpmadd52huq zmm8, zmm31, zmm24
	vpmadd52luq zmm7, zmm23, zmm11
	vpmadd52huq zmm9, zmm25, zmm11
	vpmadd52huq zmm6, zmm30, zmm24
	vpbroadcastq zmm1, QWORD PTR [rdi+11888]
	vpmadd52luq zmm4, zmm30, zmm24
	vpmadd52luq zmm2, zmm31, zmm24
	vpbroadcastq zmm24, QWORD PTR [rdi+11936]
	vpmadd52huq zmm8, zmm29, zmm0
	vpmadd52luq zmm7, zmm16, zmm14
	vpmadd52huq zmm9, zmm23, zmm14
	vpmadd52huq zmm6, zmm21, zmm0
	vpbroadcastq zmm14, QWORD PTR [rdi+11872]
	vpmadd52luq zmm2, zmm29, zmm0
	vpmadd52luq zmm4, zmm21, zmm0
	vpbroadcastq zmm3, QWORD PTR [rdi+11920]
	vpmadd52huq zmm8, zmm20, zmm10
	vpmadd52luq zmm7, zmm22, zmm10
	vpmadd52huq zmm6, zmm17, zmm1
	vpmadd52huq zmm9, zmm16, zmm10
	vpbroadcastq zmm5, QWORD PTR [rdi+11856]
	vpmadd52luq zmm4, zmm17, zmm1
	vpmadd52luq zmm2, zmm20, zmm10
	vpbroadcastq zmm11, QWORD PTR [rdi+11904]
	vpmadd52huq zmm8, zmm25, zmm24
	vpmadd52luq zmm7, zmm30, zmm24
	vpmadd52huq zmm6, zmm28, zmm14
	vpmadd52huq zmm9, zmm22, zmm24
	vpbroadcastq zmm0, QWORD PTR [rdi+11840]
	vpmadd52luq zmm2, zmm25, zmm24
	vpmadd52luq zmm4, zmm28, zmm14
	vpmadd52huq zmm8, zmm23, zmm3
	vpmadd52luq zmm7, zmm21, zmm3
	vpmadd52huq zmm6, zmm31, zmm5
	vpmadd52huq zmm9, zmm30, zmm3
	vpmadd52luq zmm2, zmm23, zmm3
	vpmadd52luq zmm4, zmm31, zmm5
	vpmadd52huq zmm8, zmm16, zmm11
	vpmadd52luq zmm7, zmm17, zmm11
	vpmadd52huq zmm6, zmm29, zmm0
	vpmadd52huq zmm9, zmm21, zmm11
	vpmadd52luq zmm4, zmm29, zmm0
	vpmadd52luq zmm2, zmm16, zmm11
	vpsllq zmm25, zmm8, 5
	vpsllq zmm24, zmm6, 5
	vpsllq zmm14, zmm9, 4
	vpaddq zmm28, zmm2, zmm24
	vpaddq zmm30, zmm4, zmm14
	vpermq zmm23, zmm13, 177
	vmovdqu64 zmm31, ZMMWORD PTR [r10+704]
	vpsrlvq zmm17, zmm28, zmm31
	vpermq zmm21, zmm18, 177
	vpandq zmm29, zmm28, ZMMWORD PTR [r10+896]
	vpermq zmm16, zmm15, 177
	vpaddq zmm24, zmm7, zmm25
	vpsrlq zmm14, zmm24, 48
	vpandq zmm31, zmm24, ZMMWORD PTR [r10+1024]
	valignq zmm28, zmm14, zmm17, 6
	vpaddq zmm25, zmm31, zmm17
	vpsubq zmm19 {k6}, zmm16, zmm15
	vpsrlq zmm24, zmm30, 47
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+12224]
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+12288]
	vmovdqu64 ZMMWORD PTR [rdi+11648], zmm25
	vpsubq zmm27 {k6}, zmm23, zmm13
	vpsubq zmm12 {k6}, zmm21, zmm18
	vpaddq zmm17, zmm29, zmm24
	vpandq zmm16, zmm30, ZMMWORD PTR [r10+768]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+12352]
	vpaddq zmm25, zmm16, zmm28
	vmovdqu64 ZMMWORD PTR [rdi+11712], zmm17
	vmovdqu64 ZMMWORD PTR [rdi+11776], zmm25
	vpaddq zmm13, zmm12, zmm12
	vpaddq zmm23, zmm19, zmm19
	vmovdqu64 zmm21, ZMMWORD PTR [r10+3008]
	vpermi2q zmm21, zmm19, zmm31
	vmovdqu64 ZMMWORD PTR [rdi+11840], zmm27
	vmovdqu64 zmm18, ZMMWORD PTR [r10+3008]
	vpermi2q zmm18, zmm12, zmm14
	vmovdqu64 ZMMWORD PTR [rdi+11904], zmm12
	vmovdqu64 zmm29, ZMMWORD PTR [r10+3008]
	vpermi2q zmm29, zmm27, zmm15
	vmovdqu64 ZMMWORD PTR [rdi+11968], zmm13
	vpaddq zmm24, zmm21, zmm21
	vmovdqu64 ZMMWORD PTR [rdi+12032], zmm19
	valignq zmm30, zmm18, zmm21, 2
	vmovdqu64 ZMMWORD PTR [rdi+12096], zmm23
	valignq zmm28, zmm29, zmm18, 6
	vpbroadcastq zmm16, QWORD PTR [rdi+11872]
	valignq zmm17, zmm29, zmm18, 2
	valignq zmm25, zmm29, zmm18, 4
	valignq zmm31, zmm24, zmm28, 2
	valignq zmm14, zmm24, zmm28, 4
	valignq zmm15, zmm24, zmm28, 6
	valignq zmm13, zmm18, zmm21, 4
	vpxord zmm23, zmm23, zmm23
	vpmadd52huq zmm23, zmm21, zmm16
	vpxord zmm29, zmm29, zmm29
	vpmadd52luq zmm29, zmm21, zmm16
	vpxord zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm28, zmm16
	valignq zmm1, zmm18, zmm21, 6
	vpbroadcastq zmm10, QWORD PTR [rdi+11856]
	vpbroadcastq zmm3, QWORD PTR [rdi+11840]
	vpxord zmm5, zmm5, zmm5
	vpmadd52huq zmm5, zmm18, zmm16
	vpxord zmm0, zmm0, zmm0
	vpmadd52luq zmm0, zmm18, zmm16
	vpbroadcastq zmm11, QWORD PTR [rdi+11952]
	vpxord zmm8, zmm8, zmm8
	vpmadd52luq zmm8, zmm31, zmm16
	vpmadd52huq zmm23, zmm30, zmm10
	vpmadd52luq zmm0, zmm17, zmm10
	vpmadd52luq zmm8, zmm14, zmm10
	vpmadd52huq zmm5, zmm17, zmm10
	vpmadd52luq zmm29, zmm30, zmm10
	vpmadd52huq zmm24, zmm31, zmm10
	vpbroadcastq zmm16, QWORD PTR [rdi+12016]
	vpbroadcastq zmm6, QWORD PTR [rdi+11936]
	vpbroadcastq zmm9, QWORD PTR [rdi+12000]
	vpmadd52huq zmm23, zmm13, zmm3
	vpmadd52luq zmm0, zmm25, zmm3
	vpmadd52huq zmm5, zmm25, zmm3
	vpmadd52luq zmm8, zmm15, zmm3
	vpmadd52huq zmm24, zmm14, zmm3
	vpmadd52luq zmm29, zmm13, zmm3
	vpbroadcastq zmm2, QWORD PTR [rdi+11984]
	vpmadd52huq zmm23, zmm1, zmm11
	vpmadd52luq zmm0, zmm28, zmm11
	vpmadd52luq zmm8, zmm21, zmm16
	vpmadd52huq zmm5, zmm28, zmm11
	vpmadd52luq zmm29, zmm1, zmm11
	vpmadd52huq zmm24, zmm15, zmm11
	vpbroadcastq zmm16, QWORD PTR [rdi+11920]
	vpbroadcastq zmm4, QWORD PTR [rdi+11968]
	vpmadd52luq zmm0, zmm31, zmm6
	vpmadd52huq zmm23, zmm18, zmm6
	vpmadd52luq zmm8, zmm30, zmm9
	vpmadd52huq zmm5, zmm31, zmm6
	vpmadd52huq zmm24, zmm21, zmm9
	vpmadd52luq zmm29, zmm18, zmm6
	vpbroadcastq zmm7, QWORD PTR [rdi+11904]
	vpbroadcastq zmm10, QWORD PTR [rdi+12144]
	vpmadd52huq zmm5, zmm14, zmm16
	vpmadd52huq zmm23, zmm17, zmm16
	vpmadd52luq zmm8, zmm13, zmm2
	vpmadd52huq zmm24, zmm30, zmm2
	vpbroadcastq zmm3, QWORD PTR [rdi+12080]
	vpmadd52luq zmm0, zmm14, zmm16
	vpmadd52luq zmm29, zmm17, zmm16
	vpbroadcastq zmm16, QWORD PTR [rdi+12128]
	vpmadd52huq zmm5, zmm15, zmm7
	vpmadd52huq zmm23, zmm25, zmm7
	vpmadd52luq zmm8, zmm1, zmm4
	vpmadd52huq zmm24, zmm13, zmm4
	vpbroadcastq zmm11, QWORD PTR [rdi+12064]
	vpmadd52luq zmm0, zmm15, zmm7
	vpmadd52luq zmm29, zmm25, zmm7
	vpbroadcastq zmm9, QWORD PTR [rdi+12112]
	vpmadd52huq zmm23, zmm28, zmm3
	vpmadd52huq zmm5, zmm21, zmm10
	vpmadd52luq zmm8, zmm18, zmm10
	vpmadd52huq zmm24, zmm1, zmm10
	vpbroadcastq zmm6, QWORD PTR [rdi+12048]
	vpmadd52luq zmm0, zmm21, zmm10
	vpmadd52luq zmm29, zmm28, zmm3
	vpbroadcastq zmm21, QWORD PTR [rdi+12096]
	vpmadd52huq zmm23, zmm31, zmm11
	vpmadd52huq zmm5, zmm30, zmm16
	vpmadd52huq zmm24, zmm18, zmm16
	vpbroadcastq zmm18, QWORD PTR [rdi+12032]
	vpmadd52luq zmm8, zmm17, zmm16
	vpmadd52luq zmm0, zmm30, zmm16
	vpmadd52luq zmm29, zmm31, zmm11
	vpmadd52huq zmm5, zmm13, zmm9
	vpmadd52huq zmm23, zmm14, zmm6
	vpmadd52luq zmm8, zmm25, zmm9
	vpmadd52huq zmm24, zmm17, zmm9
	vpmadd52luq zmm0, zmm13, zmm9
	vpmadd52luq zmm29, zmm14, zmm6
	vpmadd52huq zmm5, zmm1, zmm21
	vpmadd52huq zmm23, zmm15, zmm18
	vpmadd52huq zmm24, zmm25, zmm21
	vpmadd52luq zmm8, zmm28, zmm21
	vpmadd52luq zmm0, zmm1, zmm21
	vpmadd52luq zmm29, zmm15, zmm18
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+11776]
	vpsllq zmm30, zmm23, 5
	vpsllq zmm31, zmm5, 5
	vpaddq zmm17, zmm8, zmm31
	vpsllq zmm13, zmm24, 4
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+11712]
	vpandq zmm25, zmm17, ZMMWORD PTR [r10+1024]
	vpaddq zmm28, zmm0, zmm30
	vmovdqu64 zmm21, ZMMWORD PTR [r10+704]
	vpsrlvq zmm15, zmm28, zmm21
	vpsrlq zmm18, zmm17, 48
	vpaddq zmm23, zmm25, zmm15
	valignq zmm31, zmm18, zmm15, 6
	vpaddq zmm24, zmm29, zmm13
	vmovdqu64 zmm30, ZMMWORD PTR [rdi+11648]
	vpandq zmm21, zmm28, ZMMWORD PTR [r10+896]
	vmovdqu64 zmm17, ZMMWORD PTR [r10+1984]
	vpermi2q zmm17, zmm12, zmm14
	vpsrlq zmm25, zmm24, 47
	vmovdqu64 zmm15, ZMMWORD PTR [r10+3008]
	vpermi2q zmm15, zmm27, zmm26
	vpaddq zmm18, zmm21, zmm25
	vmovdqu64 zmm13, ZMMWORD PTR [r10+3008]
	vpermi2q zmm13, zmm12, zmm22
	vpandq zmm29, zmm24, ZMMWORD PTR [r10+768]
	vpaddq zmm28, zmm29, zmm31
	vmovdqu64 zmm25, ZMMWORD PTR [r10+1984]
	vpermi2q zmm25, zmm19, zmm16
	vmovdqu64 zmm21, ZMMWORD PTR [r10+1984]
	vpermi2q zmm21, zmm27, zmm30
	vmovdqu64 ZMMWORD PTR [rdi+11648], zmm13
	vpaddq zmm12, zmm13, zmm13
	vmovdqu64 zmm24, ZMMWORD PTR [r10+3008]
	vpermi2q zmm24, zmm19, zmm20
	vmovdqu64 ZMMWORD PTR [rdi+11712], zmm15
	vpaddq zmm29, zmm25, zmm25
	valignq zmm31, zmm17, zmm25, 2
	valignq zmm27, zmm21, zmm17, 6
	vmovdqu64 ZMMWORD PTR [rdi+11776], zmm12
	valignq zmm13, zmm21, zmm17, 2
	vpaddq zmm19, zmm24, zmm24
	vmovdqu64 ZMMWORD PTR [rdi+11840], zmm24
	valignq zmm15, zmm17, zmm25, 4
	vmovdqu64 ZMMWORD PTR [rdi+11904], zmm19
	valignq zmm12, zmm29, zmm27, 2
	vbroadcasti32x4 zmm24, XMMWORD PTR [rdi+11744]
	valignq zmm19, zmm29, zmm27, 4
	valignq zmm21, zmm21, zmm17, 4
	valignq zmm29, zmm29, zmm27, 6
	valignq zmm2, zmm17, zmm25, 6
	vbroadcasti32x4 zmm4, XMMWORD PTR [rdi+11728]
	vbroadcasti32x4 zmm7, XMMWORD PTR [rdi+11712]
	vpxord zmm10, zmm10, zmm10
	vpmadd52huq zmm10, zmm25, zmm24
	vpxord zmm3, zmm3, zmm3
	vpmadd52huq zmm3, zmm27, zmm24
	vpxord zmm11, zmm11, zmm11
	vpmadd52huq zmm11, zmm17, zmm24
	vpxord zmm9, zmm9, zmm9
	vpmadd52luq zmm9, zmm12, zmm24
	vpxord zmm6, zmm6, zmm6
	vpmadd52luq zmm6, zmm17, zmm24
	vpxord zmm1, zmm1, zmm1
	vpmadd52luq zmm1, zmm25, zmm24
	vbroadcasti32x4 zmm24, XMMWORD PTR [rdi+11696]
	vpmadd52huq zmm10, zmm31, zmm4
	vpmadd52huq zmm3, zmm12, zmm4
	vpmadd52luq zmm9, zmm19, zmm4
	vpmadd52huq zmm11, zmm13, zmm4
	vpmadd52luq zmm6, zmm13, zmm4
	vpmadd52luq zmm1, zmm31, zmm4
	vbroadcasti32x4 zmm5, XMMWORD PTR [rdi+11824]
	vbroadcasti32x4 zmm8, XMMWORD PTR [rdi+11808]
	vbroadcasti32x4 zmm0, XMMWORD PTR [rdi+11680]
	vpmadd52huq zmm10, zmm15, zmm7
	vpmadd52huq zmm3, zmm19, zmm7
	vpmadd52huq zmm11, zmm21, zmm7
	vpmadd52luq zmm9, zmm29, zmm7
	vpmadd52luq zmm1, zmm15, zmm7
	vpmadd52luq zmm6, zmm21, zmm7
	vbroadcasti32x4 zmm4, XMMWORD PTR [rdi+11792]
	vpmadd52huq zmm3, zmm29, zmm24
	vpmadd52huq zmm10, zmm2, zmm24
	vbroadcasti32x4 zmm7, XMMWORD PTR [rdi+11664]
	vpmadd52luq zmm9, zmm25, zmm5
	vpmadd52huq zmm11, zmm27, zmm24
	vpmadd52luq zmm1, zmm2, zmm24
	vpmadd52luq zmm6, zmm27, zmm24
	vbroadcasti32x4 zmm24, XMMWORD PTR [rdi+11776]
	vpmadd52huq zmm3, zmm25, zmm8
	vpmadd52huq zmm10, zmm17, zmm0
	vbroadcasti32x4 zmm5, XMMWORD PTR [rdi+11648]
	vpmadd52luq zmm9, zmm31, zmm8
	vpmadd52huq zmm11, zmm12, zmm0
	vpmadd52luq zmm6, zmm12, zmm0
	vpmadd52luq zmm1, zmm17, zmm0
	vbroadcasti32x4 zmm8, XMMWORD PTR [rdi+11952]
	vpmadd52huq zmm10, zmm13, zmm7
	vpmadd52huq zmm3, zmm31, zmm4
	vbroadcasti32x4 zmm0, XMMWORD PTR [rdi+11888]
	vpmadd52luq zmm9, zmm15, zmm4
	vpmadd52huq zmm11, zmm19, zmm7
	vpmadd52luq zmm6, zmm19, zmm7
	vpmadd52luq zmm1, zmm13, zmm7
	vbroadcasti32x4 zmm4, XMMWORD PTR [rdi+11936]
	vpmadd52huq zmm10, zmm21, zmm5
	vpmadd52huq zmm3, zmm15, zmm24
	vbroadcasti32x4 zmm7, XMMWORD PTR [rdi+11872]
	vpmadd52luq zmm9, zmm2, zmm24
	vpmadd52huq zmm11, zmm29, zmm5
	vpmadd52luq zmm6, zmm29, zmm5
	vpmadd52luq zmm1, zmm21, zmm5
	vbroadcasti32x4 zmm24, XMMWORD PTR [rdi+11920]
	vpmadd52huq zmm10, zmm27, zmm0
	vpmadd52huq zmm3, zmm2, zmm8
	vbroadcasti32x4 zmm5, XMMWORD PTR [rdi+11856]
	vpmadd52huq zmm11, zmm25, zmm8
	vpmadd52luq zmm9, zmm17, zmm8
	vpmadd52luq zmm6, zmm25, zmm8
	vpmadd52luq zmm1, zmm27, zmm0
	vbroadcasti32x4 zmm25, XMMWORD PTR [rdi+11904]
	vpmadd52huq zmm3, zmm17, zmm4
	vpmadd52huq zmm10, zmm12, zmm7
	vbroadcasti32x4 zmm17, XMMWORD PTR [rdi+11840]
	vpmadd52luq zmm9, zmm13, zmm4
	vpmadd52huq zmm11, zmm31, zmm4
	vpmadd52luq zmm6, zmm31, zmm4
	vpmadd52luq zmm1, zmm12, zmm7
	vpmadd52huq zmm10, zmm19, zmm5
	vpmadd52huq zmm3, zmm13, zmm24
	vpmadd52huq zmm11, zmm15, zmm24
	vpmadd52luq zmm9, zmm21, zmm24
	vpmadd52luq zmm6, zmm15, zmm24
	vpmadd52luq zmm1, zmm19, zmm5
	vpmadd52huq zmm10, zmm29, zmm17
	vpmadd52huq zmm3, zmm21, zmm25
	vpmadd52luq zmm9, zmm27, zmm25
	vpmadd52huq zmm11, zmm2, zmm25
	vpmadd52luq zmm6, zmm2, zmm25
	vpmadd52luq zmm1, zmm29, zmm17
	vmovdqu64 zmm31, ZMMWORD PTR [rdi+12288]
	vpsllq zmm12, zmm10, 5
	vpsllq zmm13, zmm3, 4
	vmovdqu64 zmm24, ZMMWORD PTR [rdi+12224]
	vpsllq zmm15, zmm11, 5
	vpaddq zmm19, zmm9, zmm15
	vpaddq zmm21, zmm1, zmm13
	vmovdqu64 zmm27, ZMMWORD PTR [rdi+12352]
	vmovdqu64 zmm25, ZMMWORD PTR [r10+1984]
	vpermi2q zmm25, zmm28, zmm31
	vpsrlq zmm17, zmm21, 47
	vpaddq zmm29, zmm6, zmm12
	vpsrlq zmm15, zmm19, 48
	vmovdqu64 zmm13, ZMMWORD PTR [r10+1984]
	vpermi2q zmm13, zmm18, zmm24
	vmovdqu64 zmm31, ZMMWORD PTR [r10+704]
	vpsrlvq zmm12, zmm29, zmm31
	vpandq zmm24, zmm19, ZMMWORD PTR [r10+1024]
	vpandq zmm31, zmm21, ZMMWORD PTR [r10+768]
	vmovdqu64 zmm19, ZMMWORD PTR [r10+1984]
	vpermi2q zmm19, zmm23, zmm27
	vpaddq zmm21, zmm24, zmm12
	valignq zmm27, zmm13, zmm25, 2
	vpandq zmm24, zmm29, ZMMWORD PTR [r10+896]
	valignq zmm29, zmm13, zmm25, 4
	vpaddq zmm24, zmm24, zmm17
	valignq zmm17, zmm19, zmm13, 2
	valignq zmm8, zmm19, zmm13, 4
	valignq zmm15, zmm15, zmm12, 6
	valignq zmm12, zmm19, zmm13, 6
	valignq zmm19, zmm13, zmm25, 6
	vpaddq zmm31, zmm31, zmm15
	vmovdqu64 ZMMWORD PTR [rdi+11648], zmm23
	vpaddq zmm15, zmm25, zmm25
	valignq zmm0, zmm15, zmm12, 2
	vmovdqu64 ZMMWORD PTR [rdi+11712], zmm18
	vpaddq zmm4, zmm18, zmm18
	vmovdqu64 ZMMWORD PTR [rdi+11776], zmm4
	valignq zmm7, zmm15, zmm12, 4
	vpaddq zmm5, zmm28, zmm28
	valignq zmm15, zmm15, zmm12, 6
	vmovdqu64 ZMMWORD PTR [rdi+11840], zmm28
	vmovdqu64 ZMMWORD PTR [rdi+11904], zmm5
	vpbroadcastq zmm2, QWORD PTR [rdi+11680]
	vpbroadcastq zmm10, QWORD PTR [rdi+11664]
	vpbroadcastq zmm3, QWORD PTR [rdi+11648]
	vpxord zmm11, zmm11, zmm11
	vpmadd52huq zmm11, zmm13, zmm2
	vpxord zmm9, zmm9, zmm9
	vpmadd52luq zmm9, zmm0, zmm2
	vpxord zmm1, zmm1, zmm1
	vpmadd52luq zmm1, zmm25, zmm2
	vpxord zmm6, zmm6, zmm6
	vpmadd52huq zmm6, zmm25, zmm2
	vpxord zmm4, zmm4, zmm4
	vpmadd52huq zmm4, zmm12, zmm2
	vpxord zmm5, zmm5, zmm5
	vpmadd52luq zmm5, zmm13, zmm2
	vpbroadcastq zmm2, QWORD PTR [rdi+11760]
	vpmadd52huq zmm11, zmm17, zmm10
	vpmadd52luq zmm9, zmm7, zmm10
	vpmadd52huq zmm6, zmm27, zmm10
	vpmadd52luq zmm1, zmm27, zmm10
	vpmadd52huq zmm4, zmm0, zmm10
	vpmadd52luq zmm5, zmm17, zmm10
	vpbroadcastq zmm10, QWORD PTR [rdi+11824]
	vpmadd52huq zmm11, zmm8, zmm3
	vpmadd52luq zmm9, zmm15, zmm3
	vpmadd52huq zmm6, zmm29, zmm3
	vpmadd52luq zmm1, zmm29, zmm3
	vpmadd52luq zmm5, zmm8, zmm3
	vpmadd52huq zmm4, zmm7, zmm3
	vpbroadcastq zmm3, QWORD PTR [rdi+11744]
	vpmadd52huq zmm11, zmm12, zmm2
	vpmadd52luq zmm9, zmm25, zmm10
	vpmadd52huq zmm6, zmm19, zmm2
	vpbroadcastq zmm10, QWORD PTR [rdi+11808]
	vpmadd52luq zmm5, zmm12, zmm2
	vpmadd52huq zmm4, zmm15, zmm2
	vpmadd52luq zmm1, zmm19, zmm2
	vpbroadcastq zmm2, QWORD PTR [rdi+11728]
	vpmadd52huq zmm11, zmm0, zmm3
	vpmadd52huq zmm6, zmm13, zmm3
	vpmadd52luq zmm5, zmm0, zmm3
	vpmadd52luq zmm1, zmm13, zmm3
	vpbroadcastq zmm3, QWORD PTR [rdi+11792]
	vpmadd52huq zmm4, zmm25, zmm10
	vpmadd52luq zmm9, zmm27, zmm10
	vpbroadcastq zmm10, QWORD PTR [rdi+11712]
	vpmadd52huq zmm11, zmm7, zmm2
	vpmadd52huq zmm6, zmm17, zmm2
	vpmadd52luq zmm5, zmm7, zmm2
	vpmadd52luq zmm1, zmm17, zmm2
	vpbroadcastq zmm2, QWORD PTR [rdi+11776]
	vpmadd52luq zmm9, zmm29, zmm3
	vpmadd52huq zmm4, zmm27, zmm3
	vpbroadcastq zmm3, QWORD PTR [rdi+11888]
	vpmadd52huq zmm11, zmm15, zmm10
	vpmadd52luq zmm5, zmm15, zmm10
	vpmadd52huq zmm6, zmm8, zmm10
	vpmadd52luq zmm1, zmm8, zmm10
	vpbroadcastq zmm10, QWORD PTR [rdi+11952]
	vpmadd52huq zmm4, zmm29, zmm2
	vpmadd52luq zmm9, zmm19, zmm2
	vpbroadcastq zmm2, QWORD PTR [rdi+11936]
	vpmadd52huq zmm6, zmm12, zmm3
	vpmadd52luq zmm1, zmm12, zmm3
	vpbroadcastq zmm3, QWORD PTR [rdi+11872]
	vpmadd52huq zmm11, zmm25, zmm10
	vpmadd52luq zmm5, zmm25, zmm10
	vpbroadcastq zmm25, QWORD PTR [rdi+11920]
	vpmadd52luq zmm9, zmm13, zmm10
	vpmadd52huq zmm4, zmm19, zmm10
	vpbroadcastq zmm10, QWORD PTR [rdi+11856]
	vpmadd52luq zmm5, zmm27, zmm2
	vpmadd52huq zmm11, zmm27, zmm2
	vpbroadcastq zmm27, QWORD PTR [rdi+11904]
	vpmadd52huq zmm4, zmm13, zmm2
	vpmadd52luq zmm9, zmm17, zmm2
	vpbroadcastq zmm13, QWORD PTR [rdi+11840]
	vpmadd52luq zmm1, zmm0, zmm3
	vpmadd52huq zmm6, zmm0, zmm3
	vpmadd52huq zmm11, zmm29, zmm25
	vpmadd52luq zmm5, zmm29, zmm25
	vpmadd52huq zmm4, zmm17, zmm25
	vpmadd52luq zmm9, zmm8, zmm25
	vpmadd52huq zmm6, zmm7, zmm10
	vpmadd52luq zmm1, zmm7, zmm10
	vpmadd52huq zmm11, zmm19, zmm27
	vpmadd52luq zmm5, zmm19, zmm27
	vpmadd52luq zmm9, zmm12, zmm27
	vpmadd52huq zmm4, zmm8, zmm27
	vpmadd52huq zmm6, zmm15, zmm13
	vpmadd52luq zmm1, zmm15, zmm13
	vpermq zmm29, zmm31, 177
	vpsllq zmm17, zmm11, 5
	vpaddq zmm25, zmm9, zmm17
	vpsllq zmm19, zmm4, 4
	vpermq zmm12, zmm24, 177
	vpandq zmm27, zmm25, ZMMWORD PTR [r10+1024]
	vpsllq zmm15, zmm6, 5
	vpaddq zmm13, zmm1, zmm19
	vpermq zmm17, zmm21, 177
	vpsrlq zmm19, zmm13, 47
	vpaddq zmm15, zmm5, zmm15
	vpaddq zmm7, zmm24, zmm12
	vmovdqu64 zmm24, ZMMWORD PTR [r10+704]
	vpsrlvq zmm24, zmm15, zmm24
	vpsrlq zmm25, zmm25, 48
	vpaddq zmm8, zmm21, zmm17
	vpaddq zmm5, zmm27, zmm24
	valignq zmm21, zmm25, zmm24, 6
	vpaddq zmm7 {k7}, zmm7, zmm12
	vpandq zmm27, zmm15, ZMMWORD PTR [r10+896]
	vpandq zmm24, zmm13, ZMMWORD PTR [r10+768]
	vmovdqu64 zmm25, ZMMWORD PTR [r10+1984]
	vpermi2q zmm25, zmm26, zmm30
	vpaddq zmm4, zmm27, zmm19
	vpaddq zmm3, zmm24, zmm21
	vpaddq zmm8 {k7}, zmm8, zmm17
	valignq zmm12, zmm8, zmm7, 6
	vpaddq zmm6, zmm31, zmm29
	vpaddq zmm6 {k7}, zmm6, zmm29
	vmovdqu64 zmm15, ZMMWORD PTR [r10+1984]
	vpermi2q zmm15, zmm22, zmm14
	vpaddq zmm13, zmm6, zmm6
	valignq zmm26, zmm7, zmm6, 2
	valignq zmm30, zmm13, zmm12, 2
	valignq zmm27, zmm8, zmm7, 2
	vmovdqu64 ZMMWORD PTR [rdi+11648], zmm15
	vpaddq zmm19, zmm15, zmm15
	valignq zmm24, zmm13, zmm12, 4
	valignq zmm21, zmm7, zmm6, 4
	valignq zmm17, zmm13, zmm12, 6
	valignq zmm31, zmm8, zmm7, 4
	valignq zmm29, zmm7, zmm6, 6
	vmovdqu64 zmm14, ZMMWORD PTR [r10+1984]
	vpermi2q zmm14, zmm20, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+11712], zmm25
	vmovdqu64 ZMMWORD PTR [rdi+11776], zmm19
	vpaddq zmm22, zmm14, zmm14
	vmovdqu64 ZMMWORD PTR [rdi+11840], zmm14
	vmovdqu64 ZMMWORD PTR [rdi+11904], zmm22
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdi+11744]
	vbroadcasti32x4 zmm13, XMMWORD PTR [rdi+11728]
	vbroadcasti32x4 zmm20, XMMWORD PTR [rdi+11712]
	vpxord zmm16, zmm16, zmm16
	vpmadd52huq zmm16, zmm7, zmm15
	vpxord zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm6, zmm15
	vpxord zmm19, zmm19, zmm19
	vpmadd52luq zmm19, zmm7, zmm15
	vpxord zmm14, zmm14, zmm14
	vpmadd52luq zmm14, zmm6, zmm15
	vpxord zmm22, zmm22, zmm22
	vpmadd52huq zmm22, zmm12, zmm15
	vpxord zmm2, zmm2, zmm2
	vpmadd52luq zmm2, zmm30, zmm15
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdi+11696]
	vpmadd52huq zmm16, zmm27, zmm13
	vpmadd52huq zmm25, zmm26, zmm13
	vpmadd52luq zmm19, zmm27, zmm13
	vpmadd52luq zmm14, zmm26, zmm13
	vpmadd52huq zmm22, zmm30, zmm13
	vpmadd52luq zmm2, zmm24, zmm13
	vbroadcasti32x4 zmm13, XMMWORD PTR [rdi+11824]
	vbroadcasti32x4 zmm0, XMMWORD PTR [rdi+11680]
	vbroadcasti32x4 zmm10, XMMWORD PTR [rdi+11808]
	vpmadd52huq zmm25, zmm21, zmm20
	vpmadd52huq zmm16, zmm31, zmm20
	vpmadd52luq zmm14, zmm21, zmm20
	vpmadd52luq zmm19, zmm31, zmm20
	vpmadd52luq zmm2, zmm17, zmm20
	vpmadd52huq zmm22, zmm24, zmm20
	vbroadcasti32x4 zmm20, XMMWORD PTR [rdi+11792]
	vpmadd52huq zmm16, zmm12, zmm15
	vpmadd52huq zmm25, zmm29, zmm15
	vpmadd52luq zmm19, zmm12, zmm15
	vpmadd52luq zmm14, zmm29, zmm15
	vpmadd52huq zmm22, zmm17, zmm15
	vpmadd52luq zmm2, zmm6, zmm13
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdi+11664]
	vbroadcasti32x4 zmm13, XMMWORD PTR [rdi+11776]
	vpmadd52huq zmm25, zmm7, zmm0
	vpmadd52huq zmm16, zmm30, zmm0
	vpmadd52luq zmm19, zmm30, zmm0
	vpmadd52luq zmm14, zmm7, zmm0
	vpmadd52huq zmm22, zmm6, zmm10
	vpmadd52luq zmm2, zmm26, zmm10
	vbroadcasti32x4 zmm11, XMMWORD PTR [rdi+11952]
	vbroadcasti32x4 zmm9, XMMWORD PTR [rdi+11648]
	vpmadd52huq zmm16, zmm24, zmm15
	vpmadd52huq zmm25, zmm27, zmm15
	vpmadd52huq zmm22, zmm26, zmm20
	vpmadd52luq zmm2, zmm21, zmm20
	vbroadcasti32x4 zmm20, XMMWORD PTR [rdi+11888]
	vpmadd52luq zmm14, zmm27, zmm15
	vpmadd52luq zmm19, zmm24, zmm15
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdi+11936]
	vpmadd52huq zmm25, zmm31, zmm9
	vpmadd52huq zmm16, zmm17, zmm9
	vpmadd52huq zmm22, zmm21, zmm13
	vpmadd52luq zmm2, zmm29, zmm13
	vbroadcasti32x4 zmm13, XMMWORD PTR [rdi+11872]
	vpmadd52luq zmm19, zmm17, zmm9
	vpmadd52luq zmm14, zmm31, zmm9
	vbroadcasti32x4 zmm1, XMMWORD PTR [rdi+11920]
	vpmadd52huq zmm16, zmm6, zmm11
	vpmadd52huq zmm25, zmm12, zmm20
	vpmadd52luq zmm2, zmm7, zmm11
	vpmadd52huq zmm22, zmm29, zmm11
	vbroadcasti32x4 zmm0, XMMWORD PTR [rdi+11856]
	vpmadd52luq zmm19, zmm6, zmm11
	vpmadd52luq zmm14, zmm12, zmm20
	vbroadcasti32x4 zmm20, XMMWORD PTR [rdi+11904]
	vpmadd52huq zmm16, zmm26, zmm15
	vpmadd52huq zmm25, zmm30, zmm13
	vpmadd52luq zmm2, zmm27, zmm15
	vpmadd52huq zmm22, zmm7, zmm15
	vbroadcasti32x4 zmm10, XMMWORD PTR [rdi+11840]
	vpmadd52luq zmm19, zmm26, zmm15
	vpmadd52luq zmm14, zmm30, zmm13
	vpmadd52huq zmm16, zmm21, zmm1
	vpmadd52huq zmm25, zmm24, zmm0
	vpmadd52huq zmm22, zmm27, zmm1
	vpmadd52luq zmm2, zmm31, zmm1
	vpmadd52luq zmm19, zmm21, zmm1
	vpmadd52luq zmm14, zmm24, zmm0
	vpmadd52huq zmm16, zmm29, zmm20
	vpmadd52huq zmm25, zmm17, zmm10
	vpmadd52huq zmm22, zmm31, zmm20
	vpmadd52luq zmm2, zmm12, zmm20
	vpmadd52luq zmm14, zmm17, zmm10
	vpmadd52luq zmm19, zmm29, zmm20
	vpermq zmm15, zmm3, 245
	vpsllq zmm26, zmm16, 5
	vpsllq zmm13, zmm25, 5
	vpaddq zmm30, zmm2, zmm26
	vpsllq zmm27, zmm22, 4
	vpermq zmm21, zmm4, 245
	vpaddq zmm24, zmm19, zmm13
	vpaddq zmm31, zmm14, zmm27
	vpermq zmm12, zmm5, 245
	vpsrlq zmm17, zmm31, 47
	vpandq zmm20, zmm30, ZMMWORD PTR [r10+1024]
	valignq zmm29, zmm21, zmm15, 2
	vpsrlq zmm16, zmm30, 48
	valignq zmm25, zmm12, zmm21, 2
	vmovdqu64 zmm26, ZMMWORD PTR [r10+704]
	vpsrlvq zmm22, zmm24, zmm26
	valignq zmm13, zmm12, zmm21, 6
	vpaddq zmm19, zmm15, zmm15
	valignq zmm27, zmm12, zmm21, 4
	vpandq zmm14, zmm24, ZMMWORD PTR [r10+896]
	valignq zmm30, zmm21, zmm15, 4
	vpaddq zmm26, zmm14, zmm17
	valignq zmm12, zmm21, zmm15, 6
	vpaddq zmm24, zmm20, zmm22
	valignq zmm17, zmm16, zmm22, 6
	vpandq zmm14, zmm31, ZMMWORD PTR [r10+768]
	valignq zmm20, zmm19, zmm13, 2
	valignq zmm22, zmm19, zmm13, 4
	vpaddq zmm16, zmm14, zmm17
	vbroadcasti32x4 zmm31, XMMWORD PTR [r11]
	vbroadcasti32x4 zmm14, XMMWORD PTR [r11+512]
	valignq zmm17, zmm19, zmm13, 6
	vbroadcasti32x4 zmm19, XMMWORD PTR [r11+320]
	vpxord zmm9, zmm9, zmm9
	vpmadd52huq zmm9, zmm15, zmm31
	vmovdqu64 zmm11, ZMMWORD PTR [r10+2176]
	vpmadd52luq zmm11, zmm20, zmm31
	vpxord zmm1, zmm1, zmm1
	vpmadd52huq zmm1, zmm13, zmm31
	vpxord zmm0, zmm0, zmm0
	vpmadd52huq zmm0, zmm21, zmm31
	vmovdqu64 zmm10, ZMMWORD PTR [r10+2112]
	vpmadd52luq zmm10, zmm21, zmm31
	vmovdqu64 zmm2, ZMMWORD PTR [r10+2048]
	vpmadd52luq zmm2, zmm15, zmm31
	vbroadcasti32x4 zmm31, XMMWORD PTR [r11+128]
	vpmadd52huq zmm9, zmm29, zmm14
	vpmadd52luq zmm11, zmm22, zmm14
	vpmadd52huq zmm0, zmm25, zmm14
	vpmadd52huq zmm1, zmm20, zmm14
	vpmadd52luq zmm10, zmm25, zmm14
	vpmadd52luq zmm2, zmm29, zmm14
	vbroadcasti32x4 zmm14, XMMWORD PTR [r11+640]
	vpaddq zmm15, zmm15, zmm15
	vpmadd52luq zmm11, zmm17, zmm19
	vpmadd52huq zmm9, zmm30, zmm19
	vpmadd52huq zmm0, zmm27, zmm19
	vpmadd52huq zmm1, zmm22, zmm19
	vpmadd52luq zmm10, zmm27, zmm19
	vpmadd52luq zmm2, zmm30, zmm19
	vbroadcasti32x4 zmm19, XMMWORD PTR [r11+448]
	vpaddq zmm29, zmm29, zmm29
	vpmadd52huq zmm9, zmm12, zmm31
	vpmadd52luq zmm11, zmm15, zmm31
	vpmadd52huq zmm0, zmm13, zmm31
	vpmadd52huq zmm1, zmm17, zmm31
	vpmadd52luq zmm10, zmm13, zmm31
	vpmadd52luq zmm2, zmm12, zmm31
	vbroadcasti32x4 zmm31, XMMWORD PTR [r11+256]
	vpaddq zmm30, zmm30, zmm30
	vpmadd52huq zmm9, zmm21, zmm14
	vpmadd52luq zmm11, zmm29, zmm14
	vpmadd52huq zmm1, zmm15, zmm14
	vpmadd52huq zmm0, zmm20, zmm14
	vpmadd52luq zmm10, zmm20, zmm14
	vpmadd52luq zmm2, zmm21, zmm14
	vbroadcasti32x4 zmm14, XMMWORD PTR [r11+64]
	vpaddq zmm12, zmm12, zmm12
	vpmadd52huq zmm9, zmm25, zmm19
	vpmadd52luq zmm11, zmm30, zmm19
	vpmadd52huq zmm0, zmm22, zmm19
	vpmadd52huq zmm1, zmm29, zmm19
	vpmadd52luq zmm2, zmm25, zmm19
	vpmadd52luq zmm10, zmm22, zmm19
	vbroadcasti32x4 zmm19, XMMWORD PTR [r11+576]
	vpaddq zmm21, zmm21, zmm21
	vpmadd52luq zmm11, zmm12, zmm31
	vpmadd52huq zmm9, zmm27, zmm31
	vpmadd52huq zmm0, zmm17, zmm31
	vpmadd52huq zmm1, zmm30, zmm31
	vpmadd52luq zmm10, zmm17, zmm31
	vpmadd52luq zmm2, zmm27, zmm31
	vbroadcasti32x4 zmm31, XMMWORD PTR [r11+384]
	vpaddq zmm25, zmm25, zmm25
	vpmadd52luq zmm11, zmm21, zmm14
	vpmadd52huq zmm9, zmm13, zmm14
	vpmadd52huq zmm0, zmm15, zmm14
	vpmadd52huq zmm1, zmm12, zmm14
	vpmadd52luq zmm10, zmm15, zmm14
	vpmadd52luq zmm2, zmm13, zmm14
	vbroadcasti32x4 zmm15, XMMWORD PTR [r11+192]
	vpaddq zmm14, zmm27, zmm27
	vpmadd52huq zmm9, zmm20, zmm19
	vpmadd52luq zmm11, zmm25, zmm19
	vpmadd52huq zmm1, zmm21, zmm19
	vpmadd52huq zmm0, zmm29, zmm19
	vpmadd52luq zmm10, zmm29, zmm19
	vpmadd52luq zmm2, zmm20, zmm19
	vpaddq zmm27, zmm13, zmm13
	vpmadd52huq zmm9, zmm22, zmm31
	vpmadd52luq zmm11, zmm14, zmm31
	vpmadd52huq zmm1, zmm25, zmm31
	vpmadd52huq zmm0, zmm30, zmm31
	vpmadd52luq zmm10, zmm30, zmm31
	vpmadd52luq zmm2, zmm22, zmm31
	vpmadd52huq zmm9, zmm17, zmm15
	vpmadd52luq zmm11, zmm27, zmm15
	vpmadd52huq zmm0, zmm12, zmm15
	vpmadd52huq zmm1, zmm14, zmm15
	vpmadd52luq zmm10, zmm12, zmm15
	vpmadd52luq zmm2, zmm17, zmm15
	vpsllq zmm21, zmm9, 5
	vpsllq zmm29, zmm0, 5
	vpsllq zmm20, zmm1, 4
	vpaddq zmm19, zmm10, zmm21
	vpaddq zmm13, zmm11, zmm29
	vpaddq zmm19 {k7}, zmm19, zmm26
	vpaddq zmm13 {k7}, zmm13, zmm24
	vmovdqu64 zmm25, ZMMWORD PTR [r10+704]
	vpsrlvq zmm30, zmm19, zmm25
	vpsrlq zmm31, zmm13, 48
	vmovdqu64 zmm22, ZMMWORD PTR [r10+1024]
	vmovdqu64 zmm27, ZMMWORD PTR [r10+2368]
	vpternlogq zmm22, zmm13, zmm27, 234
	valignq zmm14, zmm31, zmm30, 6
	vpaddq zmm12, zmm2, zmm20
	vpaddq zmm15, zmm18, zmm26
	vpaddq zmm17, zmm28, zmm16
	vpaddq zmm21, zmm23, zmm24
	vpermq zmm9, zmm17, 160
	vmovdqu64 zmm29, ZMMWORD PTR [r10+896]
	vmovdqu64 zmm25, ZMMWORD PTR [r10+2304]
	vpternlogq zmm29, zmm19, zmm25, 234
	vpaddq zmm12 {k7}, zmm12, zmm16
	vpermq zmm10, zmm15, 160
	vpermq zmm11, zmm21, 160
	vpaddq zmm2, zmm22, zmm30
	vmovdqu64 zmm13, ZMMWORD PTR [r10+768]
	vmovdqu64 zmm27, ZMMWORD PTR [r10+2240]
	vpternlogq zmm13, zmm12, zmm27, 234
	vpsrlq zmm31, zmm12, 47
	vpaddq zmm1, zmm29, zmm31
	vpaddq zmm0, zmm13, zmm14
	sub r11, 8
	sub r8, 1
	jne 20b
	ret
	.p2align 6
