#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_mul8_ifma() {
    core::arch::naked_asm!(
        r#"vg_p384_mul8_ifma:
vpaddq zmm0, zmm0, QWORD PTR [r10+304]{{1to8}}
vpaddq zmm1, zmm1, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm2, zmm2, QWORD PTR [r10+320]{{1to8}}
vpaddq zmm3, zmm3, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm4, zmm4, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm5, zmm5, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm6, zmm6, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm7, zmm7, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm8, zmm8, QWORD PTR [r10+304]{{1to8}}
vpaddq zmm9, zmm9, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm10, zmm10, QWORD PTR [r10+320]{{1to8}}
vpaddq zmm11, zmm11, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm12, zmm12, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm13, zmm13, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm14, zmm14, QWORD PTR [r10+312]{{1to8}}
vpaddq zmm15, zmm15, QWORD PTR [r10+312]{{1to8}}
vpxorq zmm31, zmm31, zmm31
vpmadd52luq zmm31, zmm7, zmm9
vpxorq zmm30, zmm30, zmm30
vpmadd52huq zmm30, zmm7, zmm9
vpxorq zmm29, zmm29, zmm29
vpmadd52luq zmm29, zmm7, zmm10
vpxorq zmm28, zmm28, zmm28
vpmadd52huq zmm28, zmm7, zmm10
vpxorq zmm27, zmm27, zmm27
vpmadd52luq zmm27, zmm7, zmm11
vpxorq zmm26, zmm26, zmm26
vpmadd52huq zmm26, zmm7, zmm11
vpxorq zmm25, zmm25, zmm25
vpmadd52luq zmm25, zmm7, zmm12
vpxorq zmm24, zmm24, zmm24
vpmadd52huq zmm24, zmm7, zmm12
vpxorq zmm23, zmm23, zmm23
vpmadd52luq zmm23, zmm7, zmm13
vpxorq zmm22, zmm22, zmm22
vpmadd52huq zmm22, zmm7, zmm13
vpxorq zmm21, zmm21, zmm21
vpmadd52luq zmm21, zmm7, zmm14
vpxorq zmm20, zmm20, zmm20
vpmadd52huq zmm20, zmm7, zmm14
vpxorq zmm19, zmm19, zmm19
vpmadd52luq zmm19, zmm7, zmm15
vpxorq zmm18, zmm18, zmm18
vpmadd52huq zmm18, zmm7, zmm15
vpxorq zmm17, zmm17, zmm17
vpmadd52huq zmm17, zmm7, zmm8
vpmadd52luq zmm31, zmm6, zmm10
vpmadd52huq zmm30, zmm6, zmm10
vpmadd52luq zmm29, zmm6, zmm11
vpmadd52huq zmm28, zmm6, zmm11
vpmadd52luq zmm27, zmm6, zmm12
vpmadd52huq zmm26, zmm6, zmm12
vpmadd52luq zmm25, zmm6, zmm13
vpmadd52huq zmm24, zmm6, zmm13
vpmadd52luq zmm23, zmm6, zmm14
vpmadd52huq zmm22, zmm6, zmm14
vpmadd52luq zmm21, zmm6, zmm15
vpmadd52huq zmm20, zmm6, zmm15
vpmadd52huq zmm17, zmm6, zmm9
vpmadd52luq zmm31, zmm5, zmm11
vpmadd52huq zmm30, zmm5, zmm11
vpmadd52luq zmm29, zmm5, zmm12
vpmadd52huq zmm28, zmm5, zmm12
vpmadd52luq zmm27, zmm5, zmm13
vpmadd52huq zmm26, zmm5, zmm13
vpmadd52luq zmm25, zmm5, zmm14
vpmadd52huq zmm24, zmm5, zmm14
vpmadd52luq zmm23, zmm5, zmm15
vpmadd52huq zmm22, zmm5, zmm15
vpmadd52huq zmm17, zmm5, zmm10
vpmadd52luq zmm31, zmm4, zmm12
vpmadd52huq zmm30, zmm4, zmm12
vpmadd52luq zmm29, zmm4, zmm13
vpmadd52huq zmm28, zmm4, zmm13
vpmadd52luq zmm27, zmm4, zmm14
vpmadd52huq zmm26, zmm4, zmm14
vpmadd52luq zmm25, zmm4, zmm15
vpmadd52huq zmm24, zmm4, zmm15
vpmadd52huq zmm17, zmm4, zmm11
vpmadd52luq zmm31, zmm3, zmm13
vpmadd52huq zmm30, zmm3, zmm13
vpmadd52luq zmm29, zmm3, zmm14
vpmadd52huq zmm28, zmm3, zmm14
vpmadd52luq zmm27, zmm3, zmm15
vpmadd52huq zmm26, zmm3, zmm15
vpmadd52huq zmm17, zmm3, zmm12
vpmadd52luq zmm31, zmm2, zmm14
vpmadd52huq zmm30, zmm2, zmm14
vpmadd52luq zmm29, zmm2, zmm15
vpmadd52huq zmm28, zmm2, zmm15
vpmadd52huq zmm17, zmm2, zmm13
vpmadd52luq zmm31, zmm1, zmm15
vpmadd52huq zmm30, zmm1, zmm15
vpmadd52huq zmm17, zmm1, zmm14
vpmadd52huq zmm17, zmm0, zmm15
vpsllq zmm17, zmm17, 4
vpaddq zmm31, zmm31, zmm17
vpsllq zmm30, zmm30, 4
vpaddq zmm30, zmm29, zmm30
vpsllq zmm29, zmm28, 4
vpaddq zmm29, zmm27, zmm29
vpsllq zmm28, zmm26, 4
vpaddq zmm28, zmm25, zmm28
vpsllq zmm27, zmm24, 4
vpaddq zmm27, zmm23, zmm27
vpsllq zmm26, zmm22, 4
vpaddq zmm26, zmm21, zmm26
vpsllq zmm25, zmm20, 4
vpaddq zmm25, zmm19, zmm25
vpsllq zmm24, zmm18, 4
vbroadcasti64x4 zmm23, YMMWORD PTR [r10+208]
vpshufb zmm23, zmm25, zmm23
vpsrlq zmm22, zmm26, 16
vpaddq zmm23, zmm23, zmm22
vbroadcasti64x4 zmm22, YMMWORD PTR [r10+208]
vpshufb zmm22, zmm24, zmm22
vpsrlq zmm21, zmm25, 16
vpaddq zmm22, zmm22, zmm21
vpsrlq zmm21, zmm24, 16
vpaddq zmm20, zmm25, zmm23
vpsubq zmm20, zmm20, zmm21
vpaddq zmm31, zmm31, zmm20
vpaddq zmm20, zmm24, zmm22
vpaddq zmm30, zmm30, zmm20
vpaddq zmm29, zmm29, zmm21
vbroadcasti64x4 zmm21, YMMWORD PTR [r10+208]
vpshufb zmm21, zmm31, zmm21
vpsubq zmm20, zmm31, zmm21
vpaddq zmm21, zmm31, zmm21
vbroadcasti64x4 zmm19, YMMWORD PTR [r10+208]
vpshufb zmm19, zmm30, zmm19
vpsraq zmm31, zmm31, 16
vpaddq zmm31, zmm19, zmm31
vpsubq zmm19, zmm30, zmm31
vpaddq zmm31, zmm30, zmm31
vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
vpshufb zmm18, zmm29, zmm18
vpsrlq zmm30, zmm30, 16
vpaddq zmm30, zmm18, zmm30
vpsubq zmm18, zmm29, zmm30
vpaddq zmm30, zmm29, zmm30
vpaddq zmm21, zmm18, zmm21
vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
vpshufb zmm18, zmm28, zmm18
vpsrlq zmm29, zmm29, 16
vpaddq zmm29, zmm18, zmm29
vpsubq zmm18, zmm28, zmm29
vpaddq zmm29, zmm28, zmm29
vpaddq zmm31, zmm18, zmm31
vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
vpshufb zmm18, zmm27, zmm18
vpsrlq zmm28, zmm28, 16
vpaddq zmm28, zmm18, zmm28
vpsubq zmm18, zmm27, zmm28
vpaddq zmm28, zmm27, zmm28
vpaddq zmm30, zmm18, zmm30
vbroadcasti64x4 zmm18, YMMWORD PTR [r10+208]
vpshufb zmm18, zmm26, zmm18
vpsrlq zmm27, zmm27, 16
vpaddq zmm27, zmm18, zmm27
vpsubq zmm18, zmm26, zmm27
vpaddq zmm27, zmm26, zmm27
vpaddq zmm29, zmm18, zmm29
vpsubq zmm26, zmm25, zmm23
vpaddq zmm28, zmm26, zmm28
vpsubq zmm26, zmm24, zmm22
vpaddq zmm27, zmm26, zmm27
vpxorq zmm26, zmm26, zmm26
vpmadd52luq zmm26, zmm4, zmm8
vpxorq zmm25, zmm25, zmm25
vpmadd52huq zmm25, zmm4, zmm8
vpxorq zmm24, zmm24, zmm24
vpmadd52luq zmm24, zmm5, zmm8
vpxorq zmm23, zmm23, zmm23
vpmadd52huq zmm23, zmm5, zmm8
vpxorq zmm22, zmm22, zmm22
vpmadd52luq zmm22, zmm6, zmm8
vpxorq zmm18, zmm18, zmm18
vpmadd52huq zmm18, zmm6, zmm8
vpxorq zmm17, zmm17, zmm17
vpmadd52luq zmm17, zmm7, zmm8
vpmadd52luq zmm26, zmm3, zmm9
vpmadd52huq zmm25, zmm3, zmm9
vpmadd52luq zmm24, zmm4, zmm9
vpmadd52huq zmm23, zmm4, zmm9
vpmadd52luq zmm22, zmm5, zmm9
vpmadd52huq zmm18, zmm5, zmm9
vpmadd52luq zmm17, zmm6, zmm9
vpmadd52luq zmm26, zmm2, zmm10
vpmadd52huq zmm25, zmm2, zmm10
vpmadd52luq zmm24, zmm3, zmm10
vpmadd52huq zmm23, zmm3, zmm10
vpmadd52luq zmm22, zmm4, zmm10
vpmadd52huq zmm18, zmm4, zmm10
vpmadd52luq zmm17, zmm5, zmm10
vpmadd52luq zmm26, zmm1, zmm11
vpmadd52huq zmm25, zmm1, zmm11
vpmadd52luq zmm24, zmm2, zmm11
vpmadd52huq zmm23, zmm2, zmm11
vpmadd52luq zmm22, zmm3, zmm11
vpmadd52huq zmm18, zmm3, zmm11
vpmadd52luq zmm17, zmm4, zmm11
vpmadd52luq zmm26, zmm0, zmm12
vpmadd52huq zmm25, zmm0, zmm12
vpmadd52luq zmm24, zmm1, zmm12
vpmadd52huq zmm23, zmm1, zmm12
vpmadd52luq zmm22, zmm2, zmm12
vpmadd52huq zmm18, zmm2, zmm12
vpmadd52luq zmm17, zmm3, zmm12
vpmadd52luq zmm24, zmm0, zmm13
vpmadd52huq zmm23, zmm0, zmm13
vpmadd52luq zmm22, zmm1, zmm13
vpmadd52huq zmm18, zmm1, zmm13
vpmadd52luq zmm17, zmm2, zmm13
vpmadd52luq zmm22, zmm0, zmm14
vpmadd52huq zmm18, zmm0, zmm14
vpmadd52luq zmm17, zmm1, zmm14
vpmadd52luq zmm17, zmm0, zmm15
vpsllq zmm25, zmm25, 4
vpaddq zmm25, zmm24, zmm25
vpaddq zmm5, zmm25, zmm29
vpsllq zmm29, zmm23, 4
vpaddq zmm29, zmm22, zmm29
vpaddq zmm6, zmm29, zmm28
vpsllq zmm29, zmm18, 4
vpaddq zmm29, zmm17, zmm29
vpaddq zmm7, zmm29, zmm27
vpxorq zmm29, zmm29, zmm29
vpmadd52luq zmm29, zmm0, zmm8
vpxorq zmm28, zmm28, zmm28
vpmadd52huq zmm28, zmm0, zmm8
vpxorq zmm27, zmm27, zmm27
vpmadd52luq zmm27, zmm1, zmm8
vpxorq zmm25, zmm25, zmm25
vpmadd52huq zmm25, zmm1, zmm8
vpxorq zmm24, zmm24, zmm24
vpmadd52luq zmm24, zmm2, zmm8
vpxorq zmm23, zmm23, zmm23
vpmadd52huq zmm23, zmm2, zmm8
vpxorq zmm22, zmm22, zmm22
vpmadd52luq zmm22, zmm3, zmm8
vpxorq zmm18, zmm18, zmm18
vpmadd52huq zmm18, zmm3, zmm8
vpmadd52luq zmm27, zmm0, zmm9
vpmadd52huq zmm25, zmm0, zmm9
vpmadd52luq zmm24, zmm1, zmm9
vpmadd52huq zmm23, zmm1, zmm9
vpmadd52luq zmm22, zmm2, zmm9
vpmadd52huq zmm18, zmm2, zmm9
vpmadd52luq zmm24, zmm0, zmm10
vpmadd52huq zmm23, zmm0, zmm10
vpmadd52luq zmm22, zmm1, zmm10
vpmadd52huq zmm18, zmm1, zmm10
vpmadd52luq zmm22, zmm0, zmm11
vpmadd52huq zmm18, zmm0, zmm11
vpaddq zmm0, zmm29, zmm20
vpsllq zmm29, zmm28, 4
vpaddq zmm29, zmm27, zmm29
vpaddq zmm1, zmm29, zmm19
vpsllq zmm29, zmm25, 4
vpaddq zmm29, zmm24, zmm29
vpaddq zmm2, zmm29, zmm21
vpsllq zmm29, zmm23, 4
vpaddq zmm29, zmm22, zmm29
vpaddq zmm3, zmm29, zmm31
vpsllq zmm31, zmm18, 4
vpaddq zmm31, zmm26, zmm31
vpaddq zmm4, zmm31, zmm30
vpsrlq zmm16, zmm7, 48
vpsrlq zmm17, zmm0, 48
vpsrlq zmm18, zmm1, 48
vpsrlq zmm19, zmm2, 48
vpsrlq zmm20, zmm3, 48
vpsrlq zmm21, zmm4, 48
vpsrlq zmm22, zmm5, 48
vpsrlq zmm23, zmm6, 48
vpandq zmm0, zmm0, QWORD PTR [r10+96]{{1to8}}
vpandq zmm1, zmm1, QWORD PTR [r10+96]{{1to8}}
vpandq zmm2, zmm2, QWORD PTR [r10+96]{{1to8}}
vpandq zmm3, zmm3, QWORD PTR [r10+96]{{1to8}}
vpandq zmm4, zmm4, QWORD PTR [r10+96]{{1to8}}
vpandq zmm5, zmm5, QWORD PTR [r10+96]{{1to8}}
vpandq zmm6, zmm6, QWORD PTR [r10+96]{{1to8}}
vpandq zmm7, zmm7, QWORD PTR [r10+96]{{1to8}}
vpaddq zmm1, zmm1, zmm17
vpaddq zmm2, zmm2, zmm18
vpaddq zmm3, zmm3, zmm19
vpaddq zmm4, zmm4, zmm20
vpaddq zmm5, zmm5, zmm21
vpaddq zmm6, zmm6, zmm22
vpaddq zmm7, zmm7, zmm23
vpsllq zmm24, zmm16, 32
vpaddq zmm0, zmm0, zmm16
vpsubq zmm0, zmm0, zmm24
vpaddq zmm2, zmm2, zmm16
vpaddq zmm2, zmm2, zmm24
ret
.p2align 6"#,
    )
}
