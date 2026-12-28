// The functions of `src/internal/vg_p521_plane_dbls_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_plane_dbls_ifma:
	mov eax, 85
	kmovw k6, eax
	mov eax, 170
	kmovw k7, eax
	vmovdqu xmm0, XMMWORD PTR [rdi+4128]
	vmovdqu XMMWORD PTR [rdi+8000], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4144]
	vmovdqu XMMWORD PTR [rdi+8192], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4224]
	vmovdqu XMMWORD PTR [rdi+8016], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4240]
	vmovdqu XMMWORD PTR [rdi+8208], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4320]
	vmovdqu XMMWORD PTR [rdi+8032], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4336]
	vmovdqu XMMWORD PTR [rdi+8224], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4064]
	vmovdqu XMMWORD PTR [rdi+8048], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4080]
	vmovdqu XMMWORD PTR [rdi+8240], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4160]
	vmovdqu XMMWORD PTR [rdi+8064], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4176]
	vmovdqu XMMWORD PTR [rdi+8256], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4256]
	vmovdqu XMMWORD PTR [rdi+8080], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4272]
	vmovdqu XMMWORD PTR [rdi+8272], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4352]
	vmovdqu XMMWORD PTR [rdi+8096], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4368]
	vmovdqu XMMWORD PTR [rdi+8288], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4096]
	vmovdqu XMMWORD PTR [rdi+8112], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4112]
	vmovdqu XMMWORD PTR [rdi+8304], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4192]
	vmovdqu XMMWORD PTR [rdi+8128], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4208]
	vmovdqu XMMWORD PTR [rdi+8320], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4288]
	vmovdqu XMMWORD PTR [rdi+8144], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4304]
	vmovdqu XMMWORD PTR [rdi+8336], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4032]
	vmovdqu XMMWORD PTR [rdi+8160], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4048]
	vmovdqu XMMWORD PTR [rdi+8352], xmm0
	vmovdqu64 zmm9, ZMMWORD PTR [rdi+8256]
	vmovdqu64 zmm10, ZMMWORD PTR [rdi+8320]
	vmovdqu64 zmm11, ZMMWORD PTR [rdi+8192]
	vmovdqu64 zmm4, ZMMWORD PTR [rdi+8064]
	vmovdqu64 zmm5, ZMMWORD PTR [rdi+8128]
	vmovdqu64 zmm6, ZMMWORD PTR [r10+2880]
	vmovdqu64 zmm3, ZMMWORD PTR [rdi+8000]
	vmovdqu64 zmm8, ZMMWORD PTR [r10+2944]
	vmovdqu64 zmm7, ZMMWORD PTR [r10+2880]
	vpermq zmm12, zmm9, 177
	vpermq zmm13, zmm11, 177
	vpermq zmm14, zmm10, 177
	vpaddq zmm1, zmm12, ZMMWORD PTR [r10+2752]
	vpaddq zmm0, zmm13, ZMMWORD PTR [r10+2688]
	vpsubq zmm1 {k6}, zmm1, zmm9
	vpsubq zmm0 {k6}, zmm0, zmm11
	vpaddq zmm2, zmm14, ZMMWORD PTR [r10+2816]
	vpsubq zmm2 {k6}, zmm2, zmm10
20:
	vpermq zmm9, zmm5, 160
	vmovdqu64 ZMMWORD PTR [rdi+8000], zmm8
	vpermq zmm10, zmm4, 160
	vmovdqu64 ZMMWORD PTR [rdi+8064], zmm7
	vpermq zmm11, zmm3, 160
	vmovdqu64 ZMMWORD PTR [rdi+8128], zmm6
	vpsubq zmm9 {k6}, zmm2, zmm5
	vpermq zmm12, zmm2, 245
	vmovdqu64 ZMMWORD PTR [rdi+8192], zmm9
	vpsubq zmm10 {k6}, zmm1, zmm4
	vpermq zmm13, zmm1, 245
	valignq zmm14, zmm9, zmm10, 6
	vpsubq zmm11 {k6}, zmm0, zmm3
	vmovdqu64 ZMMWORD PTR [rdi+8256], zmm10
	vpaddq zmm15, zmm11, zmm11
	vpaddq zmm16, zmm10, zmm10
	vmovdqu64 ZMMWORD PTR [rdi+8320], zmm11
	valignq zmm17, zmm10, zmm11, 2
	vmovdqu64 ZMMWORD PTR [rdi+8384], zmm16
	vpaddq zmm12 {k6}, zmm9, zmm12
	valignq zmm18, zmm15, zmm14, 2
	vpaddq zmm13 {k6}, zmm10, zmm13
	vpbroadcastq zmm19, QWORD PTR [rdi+8224]
	vpbroadcastq zmm20, QWORD PTR [rdi+8208]
	valignq zmm21, zmm9, zmm10, 2
	vpaddq zmm22, zmm11, zmm11
	vpbroadcastq zmm23, QWORD PTR [rdi+8192]
	valignq zmm24, zmm15, zmm14, 4
	vpbroadcastq zmm25, QWORD PTR [rdi+8304]
	vmovdqu64 ZMMWORD PTR [rdi+8192], zmm22
	valignq zmm26, zmm9, zmm10, 4
	vpbroadcastq zmm27, QWORD PTR [rdi+8288]
	valignq zmm28, zmm10, zmm11, 4
	vpbroadcastq zmm29, QWORD PTR [rdi+8432]
	vpbroadcastq zmm30, QWORD PTR [rdi+8416]
	valignq zmm31, zmm15, zmm14, 6
	vpbroadcastq zmm16, QWORD PTR [rdi+8400]
	valignq zmm22, zmm10, zmm11, 6
	vpermq zmm9, zmm0, 245
	vpbroadcastq zmm15, QWORD PTR [rdi+8272]
	vpxord zmm8, zmm8, zmm8
	vpmadd52huq zmm8, zmm11, zmm19
	vpxord zmm7, zmm7, zmm7
	vpmadd52huq zmm7, zmm10, zmm19
	vmovdqu64 zmm6, ZMMWORD PTR [r10+896]
	vpmadd52luq zmm6, zmm18, zmm19
	vmovdqu64 zmm2, ZMMWORD PTR [r10+832]
	vpmadd52luq zmm2, zmm10, zmm19
	vpaddq zmm9 {k6}, zmm11, zmm9
	vpxord zmm1, zmm1, zmm1
	vpmadd52huq zmm1, zmm14, zmm19
	vmovdqu64 zmm0, ZMMWORD PTR [r10+768]
	vpmadd52luq zmm0, zmm11, zmm19
	vpmadd52huq zmm7, zmm21, zmm20
	vpmadd52huq zmm8, zmm17, zmm20
	vpmadd52luq zmm6, zmm24, zmm20
	vpmadd52luq zmm2, zmm21, zmm20
	vpmadd52huq zmm1, zmm18, zmm20
	vpmadd52luq zmm0, zmm17, zmm20
	vpbroadcastq zmm19, QWORD PTR [rdi+8256]
	vpmadd52huq zmm7, zmm26, zmm23
	vpmadd52huq zmm8, zmm28, zmm23
	vpmadd52luq zmm6, zmm31, zmm23
	vpmadd52luq zmm2, zmm26, zmm23
	vpmadd52huq zmm1, zmm24, zmm23
	vpmadd52luq zmm0, zmm28, zmm23
	vpbroadcastq zmm20, QWORD PTR [rdi+8384]
	vpmadd52huq zmm7, zmm14, zmm25
	vpmadd52huq zmm8, zmm22, zmm25
	vpmadd52luq zmm6, zmm11, zmm29
	vpmadd52luq zmm2, zmm14, zmm25
	vpbroadcastq zmm23, QWORD PTR [rdi+8240]
	vpmadd52huq zmm1, zmm31, zmm25
	vpmadd52luq zmm0, zmm22, zmm25
	vpbroadcastq zmm29, QWORD PTR [rdi+8368]
	vpmadd52huq zmm7, zmm18, zmm27
	vpmadd52huq zmm8, zmm10, zmm27
	vpmadd52luq zmm6, zmm17, zmm30
	vpmadd52luq zmm2, zmm18, zmm27
	vpmadd52huq zmm1, zmm11, zmm30
	vpbroadcastq zmm25, QWORD PTR [rdi+8352]
	vpmadd52luq zmm0, zmm10, zmm27
	valignq zmm30, zmm12, zmm13, 2
	vpmadd52huq zmm7, zmm24, zmm15
	vpmadd52huq zmm8, zmm21, zmm15
	vpmadd52luq zmm6, zmm28, zmm16
	vpmadd52luq zmm2, zmm24, zmm15
	vpmadd52huq zmm1, zmm17, zmm16
	valignq zmm27, zmm12, zmm13, 4
	vpmadd52luq zmm0, zmm21, zmm15
	valignq zmm16, zmm12, zmm13, 6
	vpbroadcastq zmm15, QWORD PTR [rdi+8224]
	vpmadd52huq zmm7, zmm31, zmm19
	vpmadd52huq zmm8, zmm26, zmm19
	vpmadd52luq zmm2, zmm31, zmm19
	vpmadd52luq zmm6, zmm22, zmm20
	vpmadd52huq zmm1, zmm28, zmm20
	vpaddq zmm12, zmm9, zmm9
	vpmadd52luq zmm0, zmm26, zmm19
	valignq zmm20, zmm12, zmm16, 2
	vpmadd52huq zmm7, zmm11, zmm23
	vpmadd52huq zmm8, zmm14, zmm29
	vpmadd52luq zmm2, zmm11, zmm23
	vpmadd52luq zmm6, zmm10, zmm23
	vpbroadcastq zmm19, QWORD PTR [rdi+8336]
	vpmadd52huq zmm1, zmm22, zmm23
	valignq zmm11, zmm12, zmm16, 4
	vpmadd52luq zmm0, zmm14, zmm29
	valignq zmm23, zmm12, zmm16, 6
	vpbroadcastq zmm29, QWORD PTR [rdi+8208]
	vpmadd52huq zmm7, zmm17, zmm15
	vpmadd52huq zmm8, zmm18, zmm25
	vpmadd52luq zmm2, zmm17, zmm15
	vpmadd52luq zmm6, zmm21, zmm15
	vpbroadcastq zmm12, QWORD PTR [rdi+8192]
	vpmadd52huq zmm1, zmm10, zmm15
	vpaddq zmm17, zmm16, zmm16
	vpbroadcastq zmm10, QWORD PTR [rdi+8320]
	vpmadd52luq zmm0, zmm18, zmm25
	vpxord zmm15, zmm15, zmm15
	vpmadd52huq zmm15, zmm30, zmm30
	vpmadd52huq zmm8, zmm24, zmm19
	vpxord zmm18, zmm18, zmm18
	vpmadd52huq zmm18, zmm11, zmm11
	vpmadd52huq zmm1, zmm21, zmm29
	vpmadd52huq zmm7, zmm28, zmm29
	vpmadd52luq zmm0, zmm24, zmm19
	vpmadd52luq zmm2, zmm28, zmm29
	vpmadd52luq zmm6, zmm26, zmm29
	vpxord zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm20, zmm17
	vpmadd52huq zmm8, zmm31, zmm10
	vmovdqu64 zmm21, ZMMWORD PTR [r10+1472]
	vpmadd52luq zmm21, zmm11, zmm11
	vpmadd52huq zmm1, zmm26, zmm12
	vpmadd52huq zmm7, zmm22, zmm12
	vpmadd52luq zmm0, zmm31, zmm10
	vmovdqu64 zmm19, ZMMWORD PTR [r10+1408]
	vpmadd52luq zmm19, zmm30, zmm30
	vpmadd52luq zmm2, zmm22, zmm12
	vmovdqu64 zmm24, ZMMWORD PTR [r10+1536]
	vpmadd52luq zmm24, zmm20, zmm17
	vpmadd52luq zmm6, zmm14, zmm12
	vpaddq zmm28, zmm13, zmm13
	vpaddq zmm29, zmm20, zmm20
	vpmadd52huq zmm15, zmm27, zmm28
	vpmadd52huq zmm18, zmm23, zmm29
	vpmadd52luq zmm21, zmm23, zmm29
	vpaddq zmm26, zmm27, zmm27
	vpmadd52luq zmm19, zmm27, zmm28
	valignq zmm10, zmm13, zmm9, 6
	vpmadd52huq zmm25, zmm11, zmm26
	vpmadd52luq zmm24, zmm11, zmm26
	vpaddq zmm31, zmm30, zmm30
	vpsllq zmm22, zmm8, 5
	vpsllq zmm14, zmm7, 5
	vpaddq zmm12, zmm6, zmm14
	vpaddq zmm29, zmm10, zmm10
	valignq zmm27, zmm13, zmm9, 4
	vpaddq zmm30, zmm2, zmm22
	vpmadd52huq zmm25, zmm23, zmm31
	vpmadd52huq zmm18, zmm28, zmm29
	vpmadd52huq zmm15, zmm16, zmm29
	vpmadd52luq zmm21, zmm28, zmm29
	vpmadd52luq zmm24, zmm23, zmm31
	vpmadd52luq zmm19, zmm16, zmm29
	vpaddq zmm14, zmm27, zmm27
	valignq zmm10, zmm13, zmm9, 2
	vpmadd52huq zmm25, zmm27, zmm14
	vpmadd52huq zmm18, zmm31, zmm14
	vpmadd52huq zmm15, zmm20, zmm14
	vpmadd52luq zmm21, zmm31, zmm14
	vpmadd52luq zmm24, zmm27, zmm14
	vpmadd52luq zmm19, zmm20, zmm14
	vpaddq zmm22, zmm10, zmm10
	vpaddq zmm16, zmm9, zmm9
	vpmadd52huq zmm18, zmm26, zmm22
	vpmadd52huq zmm25, zmm29, zmm22
	vpmadd52huq zmm15, zmm11, zmm22
	vpmadd52luq zmm21, zmm26, zmm22
	vpmadd52luq zmm19, zmm11, zmm22
	vpmadd52luq zmm24, zmm29, zmm22
	vmovdqu64 zmm13, ZMMWORD PTR [r10+1280]
	vmovdqu64 zmm31, ZMMWORD PTR [r10+1344]
	vpternlogq zmm13, zmm12, zmm31, 234
	vmovdqu64 zmm27, ZMMWORD PTR [r10+960]
	vpsrlvq zmm20, zmm30, zmm27
	vpaddq zmm14, zmm13, zmm20
	vpsllq zmm10, zmm1, 4
	vpmadd52huq zmm15, zmm23, zmm16
	vpaddq zmm9, zmm0, zmm10
	vpmadd52huq zmm18, zmm17, zmm16
	vpmadd52huq zmm25, zmm28, zmm16
	vpmadd52luq zmm21, zmm17, zmm16
	vpmadd52luq zmm19, zmm23, zmm16
	vpmadd52luq zmm24, zmm28, zmm16
	vpsrlq zmm26, zmm12, 48
	vmovdqu64 zmm11, ZMMWORD PTR [r10+1152]
	vmovdqu64 zmm29, ZMMWORD PTR [r10+1216]
	vpternlogq zmm11, zmm30, zmm29, 234
	valignq zmm22, zmm26, zmm20, 6
	vpsrlq zmm31, zmm9, 47
	vpsllq zmm27, zmm18, 4
	vpsllq zmm13, zmm15, 5
	vmovdqu64 zmm10, ZMMWORD PTR [r10+1600]
	vpsrlvq zmm17, zmm21, zmm10
	vmovdqu64 zmm23, ZMMWORD PTR [r10+1664]
	vpsllvq zmm28, zmm25, zmm23
	vpaddq zmm16, zmm11, zmm31
	vmovdqu64 zmm12, ZMMWORD PTR [r10+1024]
	vmovdqu64 zmm30, ZMMWORD PTR [r10+1088]
	vpternlogq zmm12, zmm9, zmm30, 234
	vmovdqu64 zmm29, ZMMWORD PTR [r10+1728]
	vpermi2q zmm29, zmm19, zmm17
	vpaddq zmm20, zmm12, zmm22
	vmovdqu64 zmm26, ZMMWORD PTR [rdi+8000]
	vmovdqu64 zmm18, ZMMWORD PTR [r10+1920]
	vpermi2q zmm18, zmm17, zmm24
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+8064]
	vmovdqu64 zmm10, ZMMWORD PTR [r10+1856]
	vpermi2q zmm10, zmm19, zmm24
	vpblendmq zmm21 {k7}, zmm14, zmm5
	vmovdqu64 zmm25, ZMMWORD PTR [rdi+8128]
	vmovdqu64 zmm23, ZMMWORD PTR [r10+1728]
	vpermi2q zmm23, zmm13, zmm27
	vpblendmq zmm11 {k7}, zmm16, zmm4
	vmovdqu64 zmm31, ZMMWORD PTR [r10+1984]
	vpermi2q zmm31, zmm13, zmm28
	vpblendmq zmm30 {k7}, zmm20, zmm3
	vmovdqu64 zmm9, ZMMWORD PTR [r10+1792]
	vpermi2q zmm9, zmm28, zmm27
	vpaddq zmm12, zmm30, zmm30
	vpaddq zmm22, zmm10, zmm23
	vmovdqu64 zmm17, ZMMWORD PTR [r10+2240]
	vpermi2q zmm17, zmm14, zmm26
	vpaddq zmm19, zmm18, zmm31
	vmovdqu64 zmm24, ZMMWORD PTR [r10+960]
	vpsrlvq zmm13, zmm22, zmm24
	vmovdqu64 zmm27, ZMMWORD PTR [r10+1280]
	vmovdqu64 zmm28, ZMMWORD PTR [r10+2176]
	vpternlogq zmm27, zmm19, zmm28, 234
	vpaddq zmm10, zmm29, zmm9
	vpaddq zmm23, zmm27, zmm13
	vpsrlq zmm26, zmm19, 48
	vmovdqu64 ZMMWORD PTR [rdi+8000], zmm17
	vpsrlq zmm18, zmm10, 47
	valignq zmm31, zmm26, zmm13, 6
	vmovdqu64 zmm24, ZMMWORD PTR [r10+1152]
	vmovdqu64 zmm28, ZMMWORD PTR [r10+2112]
	vpternlogq zmm24, zmm22, zmm28, 234
	vmovdqu64 zmm29, ZMMWORD PTR [r10+1024]
	vmovdqu64 zmm9, ZMMWORD PTR [r10+2048]
	vpternlogq zmm29, zmm10, zmm9, 234
	vpaddq zmm27, zmm24, zmm18
	valignq zmm19, zmm21, zmm11, 6
	vpaddq zmm17, zmm29, zmm31
	vmovdqu64 zmm26, ZMMWORD PTR [r10+2240]
	vpermi2q zmm26, zmm16, zmm15
	vbroadcasti32x4 zmm13, XMMWORD PTR [rdi+8032]
	vbroadcasti32x4 zmm28, XMMWORD PTR [rdi+8016]
	valignq zmm22, zmm11, zmm30, 2
	valignq zmm10, zmm12, zmm19, 2
	vbroadcasti32x4 zmm9, XMMWORD PTR [rdi+8000]
	vpaddq zmm24, zmm26, zmm26
	vmovdqu64 ZMMWORD PTR [rdi+8000], zmm26
	valignq zmm18, zmm21, zmm11, 2
	vmovdqu64 ZMMWORD PTR [rdi+8064], zmm24
	valignq zmm31, zmm12, zmm19, 4
	valignq zmm29, zmm21, zmm11, 4
	valignq zmm15, zmm11, zmm30, 4
	valignq zmm26, zmm12, zmm19, 6
	vpxord zmm24, zmm24, zmm24
	vpmadd52huq zmm24, zmm30, zmm13
	vpxord zmm21, zmm21, zmm21
	vpmadd52huq zmm21, zmm11, zmm13
	vbroadcasti32x4 zmm12, XMMWORD PTR [rdi+8048]
	vbroadcasti32x4 zmm8, XMMWORD PTR [rdi+8032]
	vpxord zmm7, zmm7, zmm7
	vpmadd52luq zmm7, zmm11, zmm13
	vpxord zmm6, zmm6, zmm6
	vpmadd52luq zmm6, zmm10, zmm13
	vbroadcasti32x4 zmm2, XMMWORD PTR [rdi+8112]
	vbroadcasti32x4 zmm1, XMMWORD PTR [rdi+8096]
	vmovdqu64 zmm0, ZMMWORD PTR [r10+2240]
	vpermi2q zmm0, zmm20, zmm25
	vpxord zmm25, zmm25, zmm25
	vpmadd52huq zmm25, zmm19, zmm13
	vbroadcasti32x4 zmm5, XMMWORD PTR [rdi+8016]
	vbroadcasti32x4 zmm4, XMMWORD PTR [rdi+8080]
	vpxord zmm3, zmm3, zmm3
	vpmadd52luq zmm3, zmm30, zmm13
	vpmadd52huq zmm24, zmm22, zmm28
	vpmadd52huq zmm21, zmm18, zmm28
	vpmadd52luq zmm6, zmm31, zmm28
	vpmadd52luq zmm7, zmm18, zmm28
	vmovdqu64 ZMMWORD PTR [rdi+8128], zmm0
	vpmadd52huq zmm25, zmm10, zmm28
	vpaddq zmm13, zmm0, zmm0
	vpmadd52luq zmm3, zmm22, zmm28
	vmovdqu64 ZMMWORD PTR [rdi+8192], zmm13
	valignq zmm28, zmm11, zmm30, 6
	vbroadcasti32x4 zmm13, XMMWORD PTR [rdi+8000]
	vpmadd52huq zmm24, zmm15, zmm9
	vpmadd52huq zmm21, zmm29, zmm9
	vpmadd52luq zmm6, zmm26, zmm9
	vpmadd52luq zmm7, zmm29, zmm9
	vpmadd52huq zmm25, zmm31, zmm9
	vpmadd52luq zmm3, zmm15, zmm9
	vbroadcasti32x4 zmm9, XMMWORD PTR [rdi+8064]
	vpmadd52huq zmm24, zmm28, zmm12
	vpmadd52huq zmm21, zmm19, zmm12
	vpmadd52luq zmm6, zmm30, zmm2
	vpmadd52luq zmm7, zmm19, zmm12
	vbroadcasti32x4 zmm0, XMMWORD PTR [rdi+8176]
	vpmadd52huq zmm25, zmm26, zmm12
	vpmadd52luq zmm3, zmm28, zmm12
	vbroadcasti32x4 zmm12, XMMWORD PTR [rdi+8240]
	vpmadd52huq zmm21, zmm10, zmm8
	vpmadd52huq zmm24, zmm11, zmm8
	vpmadd52luq zmm7, zmm10, zmm8
	vpmadd52luq zmm6, zmm22, zmm1
	vpmadd52huq zmm25, zmm30, zmm1
	vbroadcasti32x4 zmm2, XMMWORD PTR [rdi+8224]
	vpmadd52luq zmm3, zmm11, zmm8
	vpsubq zmm16, zmm16, zmm27
	vbroadcasti32x4 zmm1, XMMWORD PTR [rdi+8160]
	vpsubq zmm20, zmm20, zmm17
	vpmadd52huq zmm24, zmm18, zmm5
	vpmadd52huq zmm21, zmm31, zmm5
	vpmadd52luq zmm6, zmm15, zmm4
	vpmadd52huq zmm25, zmm22, zmm4
	vpsubq zmm8, zmm14, zmm23
	vbroadcasti32x4 zmm14, XMMWORD PTR [rdi+8144]
	vpmadd52luq zmm7, zmm31, zmm5
	vpmadd52luq zmm3, zmm18, zmm5
	vbroadcasti32x4 zmm4, XMMWORD PTR [rdi+8208]
	vpmadd52huq zmm24, zmm29, zmm13
	vpmadd52huq zmm21, zmm26, zmm13
	vpmadd52luq zmm6, zmm28, zmm9
	vpmadd52huq zmm25, zmm15, zmm9
	vpermq zmm9, zmm16, 245
	vpmadd52luq zmm7, zmm26, zmm13
	vpmadd52luq zmm3, zmm29, zmm13
	vbroadcasti32x4 zmm13, XMMWORD PTR [rdi+8192]
	vpmadd52huq zmm24, zmm19, zmm0
	vpsubq zmm9 {k6}, zmm27, zmm9
	vpermq zmm27, zmm8, 245
	vpmadd52huq zmm21, zmm30, zmm12
	vpmadd52luq zmm6, zmm11, zmm12
	vpmadd52luq zmm7, zmm30, zmm12
	vpmadd52huq zmm25, zmm28, zmm12
	vbroadcasti32x4 zmm30, XMMWORD PTR [rdi+8128]
	vpsubq zmm27 {k6}, zmm23, zmm27
	vpmadd52luq zmm3, zmm19, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+8000], zmm8
	vmovdqu64 ZMMWORD PTR [rdi+8064], zmm16
	vpermq zmm12, zmm20, 245
	vpaddq zmm23, zmm16, zmm16
	vmovdqu64 ZMMWORD PTR [rdi+8128], zmm23
	valignq zmm23, zmm27, zmm9, 6
	vpmadd52huq zmm21, zmm22, zmm2
	vpmadd52luq zmm7, zmm22, zmm2
	vpmadd52huq zmm25, zmm11, zmm2
	vmovdqu64 ZMMWORD PTR [rdi+8192], zmm20
	vpsubq zmm12 {k6}, zmm17, zmm12
	vpmadd52luq zmm6, zmm18, zmm2
	vpbroadcastq zmm22, QWORD PTR [rdi+8040]
	vpaddq zmm11, zmm12, zmm12
	valignq zmm17, zmm27, zmm9, 2
	valignq zmm27, zmm27, zmm9, 4
	vpmadd52huq zmm24, zmm10, zmm1
	vpmadd52luq zmm3, zmm10, zmm1
	vpmadd52huq zmm25, zmm18, zmm4
	vpbroadcastq zmm10, QWORD PTR [rdi+8024]
	valignq zmm18, zmm11, zmm23, 2
	vpmadd52huq zmm21, zmm15, zmm4
	vpmadd52luq zmm7, zmm15, zmm4
	vpmadd52luq zmm6, zmm29, zmm4
	valignq zmm15, zmm9, zmm12, 2
	vpmadd52huq zmm24, zmm31, zmm14
	vpmadd52luq zmm3, zmm31, zmm14
	vpbroadcastq zmm14, QWORD PTR [rdi+8008]
	vpmadd52huq zmm25, zmm29, zmm13
	vpxord zmm31, zmm31, zmm31
	vpmadd52huq zmm31, zmm12, zmm22
	vpxord zmm29, zmm29, zmm29
	vpmadd52huq zmm29, zmm9, zmm22
	vpmadd52luq zmm6, zmm19, zmm13
	vmovdqu64 zmm19, ZMMWORD PTR [r10+2368]
	vpmadd52luq zmm19, zmm9, zmm22
	vmovdqu64 zmm5, ZMMWORD PTR [r10+2432]
	vpmadd52luq zmm5, zmm18, zmm22
	valignq zmm0, zmm11, zmm23, 4
	valignq zmm11, zmm11, zmm23, 6
	vpxord zmm2, zmm2, zmm2
	vpmadd52huq zmm2, zmm23, zmm22
	vmovdqu64 zmm1, ZMMWORD PTR [r10+2304]
	vpmadd52luq zmm1, zmm12, zmm22
	vpmadd52huq zmm29, zmm17, zmm10
	vpmadd52huq zmm31, zmm15, zmm10
	vpmadd52luq zmm19, zmm17, zmm10
	vpmadd52luq zmm5, zmm0, zmm10
	valignq zmm22, zmm9, zmm12, 4
	vpmadd52huq zmm2, zmm18, zmm10
	vpmadd52huq zmm24, zmm26, zmm30
	vpmadd52luq zmm1, zmm15, zmm10
	vpmadd52luq zmm3, zmm26, zmm30
	vpmadd52huq zmm31, zmm22, zmm14
	vpmadd52huq zmm29, zmm27, zmm14
	vpmadd52luq zmm19, zmm27, zmm14
	valignq zmm10, zmm9, zmm12, 6
	vpmadd52huq zmm2, zmm0, zmm14
	vpmadd52huq zmm21, zmm28, zmm13
	vpmadd52luq zmm7, zmm28, zmm13
	vpmadd52luq zmm5, zmm11, zmm14
	vpbroadcastq zmm26, QWORD PTR [rdi+8120]
	vpmadd52luq zmm1, zmm22, zmm14
	vpsllq zmm30, zmm24, 5
	vpaddq zmm28, zmm20, zmm20
	vpsllq zmm13, zmm25, 4
	vmovdqu64 ZMMWORD PTR [rdi+8000], zmm28
	vpaddq zmm14, zmm3, zmm13
	vpsllq zmm24, zmm21, 5
	vpaddq zmm25, zmm6, zmm24
	vpaddq zmm28, zmm7, zmm30
	vpbroadcastq zmm13, QWORD PTR [rdi+8184]
	vmovdqu64 zmm21, ZMMWORD PTR [r10+960]
	vpsrlvq zmm24, zmm28, zmm21
	vpandq zmm30, zmm28, ZMMWORD PTR [r10+1152]
	vpsrlq zmm21, zmm25, 48
	vpandq zmm28, zmm25, ZMMWORD PTR [r10+1280]
	vpmadd52huq zmm29, zmm23, zmm26
	vpmadd52huq zmm31, zmm10, zmm26
	vpmadd52luq zmm19, zmm23, zmm26
	vpmadd52huq zmm2, zmm11, zmm26
	vpmadd52luq zmm1, zmm10, zmm26
	valignq zmm25, zmm21, zmm24, 6
	vpaddq zmm26, zmm28, zmm24
	vpandq zmm21, zmm14, ZMMWORD PTR [r10+1024]
	vpmadd52luq zmm5, zmm12, zmm13
	vpsrlq zmm24, zmm14, 47
	vpbroadcastq zmm28, QWORD PTR [rdi+8104]
	vpbroadcastq zmm13, QWORD PTR [rdi+8168]
	vpaddq zmm4, zmm30, zmm24
	vpaddq zmm3, zmm21, zmm25
	vpbroadcastq zmm14, QWORD PTR [rdi+8088]
	vpbroadcastq zmm30, QWORD PTR [rdi+8152]
	vpbroadcastq zmm24, QWORD PTR [rdi+8072]
	vpbroadcastq zmm21, QWORD PTR [rdi+8136]
	vpbroadcastq zmm25, QWORD PTR [rdi+8248]
	vpbroadcastq zmm6, QWORD PTR [rdi+8056]
	vpmadd52huq zmm31, zmm9, zmm28
	vpmadd52huq zmm29, zmm18, zmm28
	vpmadd52luq zmm19, zmm18, zmm28
	vpmadd52luq zmm1, zmm9, zmm28
	vpbroadcastq zmm28, QWORD PTR [rdi+8040]
	vpmadd52luq zmm5, zmm15, zmm13
	vpmadd52huq zmm2, zmm12, zmm13
	vpbroadcastq zmm13, QWORD PTR [rdi+8232]
	vpmadd52huq zmm29, zmm0, zmm14
	vpmadd52huq zmm31, zmm17, zmm14
	vpmadd52luq zmm19, zmm0, zmm14
	vpmadd52luq zmm1, zmm17, zmm14
	vpbroadcastq zmm14, QWORD PTR [rdi+8216]
	vpmadd52luq zmm5, zmm22, zmm30
	vpmadd52huq zmm2, zmm15, zmm30
	vpbroadcastq zmm30, QWORD PTR [rdi+8024]
	vpmadd52huq zmm31, zmm27, zmm24
	vpmadd52huq zmm29, zmm11, zmm24
	vpmadd52luq zmm19, zmm11, zmm24
	vpmadd52luq zmm1, zmm27, zmm24
	vpbroadcastq zmm24, QWORD PTR [rdi+8200]
	vpmadd52luq zmm5, zmm10, zmm21
	vpmadd52huq zmm2, zmm22, zmm21
	vpbroadcastq zmm21, QWORD PTR [rdi+8008]
	vpmadd52huq zmm31, zmm23, zmm25
	vpmadd52huq zmm29, zmm12, zmm6
	vpmadd52luq zmm19, zmm12, zmm6
	vpmadd52luq zmm1, zmm23, zmm25
	vpmadd52luq zmm5, zmm9, zmm6
	vpmadd52huq zmm2, zmm10, zmm6
	vpmadd52huq zmm31, zmm18, zmm13
	vpmadd52huq zmm29, zmm15, zmm28
	vpmadd52luq zmm1, zmm18, zmm13
	vpmadd52luq zmm19, zmm15, zmm28
	vpmadd52luq zmm5, zmm17, zmm28
	vpmadd52huq zmm2, zmm9, zmm28
	vpmadd52huq zmm29, zmm22, zmm30
	vpmadd52huq zmm31, zmm0, zmm14
	vpmadd52luq zmm19, zmm22, zmm30
	vpmadd52luq zmm1, zmm0, zmm14
	vpmadd52luq zmm5, zmm27, zmm30
	vpmadd52huq zmm2, zmm17, zmm30
	vpmadd52huq zmm29, zmm10, zmm21
	vpmadd52huq zmm31, zmm11, zmm24
	vpmadd52luq zmm19, zmm10, zmm21
	vpmadd52luq zmm1, zmm11, zmm24
	vpmadd52luq zmm5, zmm23, zmm21
	vpmadd52huq zmm2, zmm27, zmm21
	vpsllq zmm12, zmm31, 5
	vpsllq zmm25, zmm29, 5
	vpaddq zmm13, zmm19, zmm12
	vpaddq zmm18, zmm5, zmm25
	vmovdqu64 zmm15, ZMMWORD PTR [r10+960]
	vpsrlvq zmm28, zmm13, zmm15
	vpsrlq zmm9, zmm18, 48
	vpsllq zmm22, zmm2, 4
	valignq zmm14, zmm9, zmm28, 6
	vpaddq zmm17, zmm1, zmm22
	vpsrlq zmm30, zmm17, 47
	vmovdqu64 zmm10, ZMMWORD PTR [r10+1024]
	vmovdqu64 zmm11, ZMMWORD PTR [r10+2496]
	vpternlogq zmm10, zmm17, zmm11, 234
	vmovdqu64 zmm24, ZMMWORD PTR [r10+1152]
	vmovdqu64 zmm23, ZMMWORD PTR [r10+2560]
	vpternlogq zmm24, zmm13, zmm23, 234
	vmovdqu64 zmm27, ZMMWORD PTR [r10+1280]
	vmovdqu64 zmm21, ZMMWORD PTR [r10+2624]
	vpternlogq zmm27, zmm18, zmm21, 234
	vpaddq zmm2, zmm27, zmm28
	vpaddq zmm1, zmm24, zmm30
	vpaddq zmm0, zmm10, zmm14
	vmovdqa64 zmm5, zmm26
	vmovdqa64 zmm6, zmm20
	vmovdqa64 zmm7, zmm16
	sub rbx, 1
	test rbx, rbx
	jne 20b
	vmovdqu64 zmm9, ZMMWORD PTR [r10+2880]
	vmovdqu64 zmm10, ZMMWORD PTR [r10+2880]
	vpermq zmm11, zmm1, 177
	vmovdqu64 ZMMWORD PTR [rdi+8000], zmm3
	vpermq zmm12, zmm2, 177
	vmovdqu64 zmm13, ZMMWORD PTR [r10+2944]
	vmovdqu64 ZMMWORD PTR [rdi+8128], zmm5
	vpermq zmm14, zmm0, 177
	vmovdqu64 ZMMWORD PTR [rdi+8064], zmm4
	vpaddq zmm11 {k7}, zmm11, zmm1
	vpaddq zmm12 {k7}, zmm12, zmm2
	vmovdqu64 ZMMWORD PTR [rdi+8256], zmm11
	vpblendmq zmm15 {k7}, zmm9, zmm7
	vmovdqu64 ZMMWORD PTR [rdi+8320], zmm12
	vpaddq zmm14 {k7}, zmm14, zmm0
	vmovdqu64 ZMMWORD PTR [rdi+8192], zmm14
	vpblendmq zmm16 {k7}, zmm13, zmm8
	vpblendmq zmm17 {k7}, zmm10, zmm6
	vmovdqu64 ZMMWORD PTR [rdi+8384], zmm17
	vmovdqu64 ZMMWORD PTR [rdi+8448], zmm15
	vmovdqu64 ZMMWORD PTR [rdi+8512], zmm16
	vmovdqu xmm0, XMMWORD PTR [rdi+8000]
	vmovdqu XMMWORD PTR [rdi+4128], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8192]
	vmovdqu XMMWORD PTR [rdi+4144], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8384]
	vmovdqu XMMWORD PTR [rdi+7744], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8016]
	vmovdqu XMMWORD PTR [rdi+4224], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8208]
	vmovdqu XMMWORD PTR [rdi+4240], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8400]
	vmovdqu XMMWORD PTR [rdi+7840], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8032]
	vmovdqu XMMWORD PTR [rdi+4320], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8224]
	vmovdqu XMMWORD PTR [rdi+4336], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8416]
	vmovdqu XMMWORD PTR [rdi+7936], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8048]
	vmovdqu XMMWORD PTR [rdi+4064], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8240]
	vmovdqu XMMWORD PTR [rdi+4080], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8432]
	vmovdqu XMMWORD PTR [rdi+7680], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8064]
	vmovdqu XMMWORD PTR [rdi+4160], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8256]
	vmovdqu XMMWORD PTR [rdi+4176], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8448]
	vmovdqu XMMWORD PTR [rdi+7776], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8080]
	vmovdqu XMMWORD PTR [rdi+4256], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8272]
	vmovdqu XMMWORD PTR [rdi+4272], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8464]
	vmovdqu XMMWORD PTR [rdi+7872], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8096]
	vmovdqu XMMWORD PTR [rdi+4352], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8288]
	vmovdqu XMMWORD PTR [rdi+4368], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8480]
	vmovdqu XMMWORD PTR [rdi+7968], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8112]
	vmovdqu XMMWORD PTR [rdi+4096], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8304]
	vmovdqu XMMWORD PTR [rdi+4112], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8496]
	vmovdqu XMMWORD PTR [rdi+7712], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8128]
	vmovdqu XMMWORD PTR [rdi+4192], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8320]
	vmovdqu XMMWORD PTR [rdi+4208], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8512]
	vmovdqu XMMWORD PTR [rdi+7808], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8144]
	vmovdqu XMMWORD PTR [rdi+4288], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8336]
	vmovdqu XMMWORD PTR [rdi+4304], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8528]
	vmovdqu XMMWORD PTR [rdi+7904], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8160]
	vmovdqu XMMWORD PTR [rdi+4032], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8352]
	vmovdqu XMMWORD PTR [rdi+4048], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+8544]
	vmovdqu XMMWORD PTR [rdi+7648], xmm0
	ret
	.p2align 6
