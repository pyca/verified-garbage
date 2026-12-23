#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_proto_mulk() {
    core::arch::naked_asm!(
        r#"vpaddq ymm31, ymm0, ymm4
vpaddq ymm30, ymm1, ymm5
vpaddq ymm29, ymm2, ymm6
vpaddq ymm28, ymm3, ymm7
vpaddq ymm27, ymm8, ymm12
vpaddq ymm26, ymm9, ymm13
vpaddq ymm25, ymm10, ymm14
vpaddq ymm24, ymm11, ymm15
vmovdqu64 ymm23, ymmword ptr [r10+1184]
vpmadd52huq ymm23, ymm7, ymm15
vpsllq ymm23, ymm23, 4
vmovdqu64 ymm22, ymmword ptr [r10+1152]
vpmadd52huq ymm22, ymm6, ymm15
vpmadd52huq ymm22, ymm7, ymm14
vpsllq ymm22, ymm22, 4
vpmadd52luq ymm22, ymm7, ymm15
vmovdqu64 ymm21, ymmword ptr [r10+1120]
vpmadd52huq ymm21, ymm5, ymm15
vpmadd52huq ymm21, ymm6, ymm14
vpmadd52huq ymm21, ymm7, ymm13
vpsllq ymm21, ymm21, 4
vpmadd52luq ymm21, ymm6, ymm15
vpmadd52luq ymm21, ymm7, ymm14
vmovdqu64 ymm20, ymmword ptr [r10+1088]
vpmadd52huq ymm20, ymm4, ymm15
vpmadd52huq ymm20, ymm5, ymm14
vpmadd52huq ymm20, ymm6, ymm13
vpmadd52huq ymm20, ymm7, ymm12
vpsllq ymm20, ymm20, 4
vpmadd52luq ymm20, ymm5, ymm15
vpmadd52luq ymm20, ymm6, ymm14
vpmadd52luq ymm20, ymm7, ymm13
vmovdqu64 ymm19, ymmword ptr [r10+1504]
vpmadd52huq ymm19, ymm28, ymm24
vmovdqa64 ymm18, ymm19
vpmadd52huq ymm18, ymm4, ymm14
vpmadd52huq ymm18, ymm5, ymm13
vpmadd52huq ymm18, ymm6, ymm12
vmovdqu64 ymm17, ymmword ptr [r10+1312]
vpmadd52huq ymm17, ymm3, ymm11
vpsubq ymm18, ymm18, ymm17
vpsllq ymm18, ymm18, 4
vpxorq ymm17, ymm17, ymm17
vpmadd52luq ymm17, ymm4, ymm15
vpmadd52luq ymm17, ymm5, ymm14
vpmadd52luq ymm17, ymm6, ymm13
vpmadd52luq ymm17, ymm7, ymm12
vpsubq ymm17, ymm17, ymm23
vpaddq ymm18, ymm17, ymm18
vmovdqu64 ymm17, ymmword ptr [r10+1440]
vpmadd52huq ymm17, ymm0, ymm10
vpmadd52huq ymm17, ymm1, ymm9
vpmadd52huq ymm17, ymm2, ymm8
vpsllq ymm17, ymm17, 4
vpmadd52luq ymm17, ymm0, ymm11
vpmadd52luq ymm17, ymm1, ymm10
vpmadd52luq ymm17, ymm2, ymm9
vpmadd52luq ymm17, ymm3, ymm8
vpaddq ymm17, ymm18, ymm17
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm31, ymm24
vpmadd52luq ymm16, ymm30, ymm25
vpmadd52luq ymm16, ymm29, ymm26
vpmadd52luq ymm16, ymm28, ymm27
vpmadd52huq ymm19, ymm31, ymm25
vpmadd52huq ymm19, ymm30, ymm26
vpmadd52huq ymm19, ymm29, ymm27
vpsllq ymm19, ymm19, 4
vpaddq ymm19, ymm16, ymm19
vpaddq ymm19, ymm19, ymm21
vpsubq ymm19, ymm19, ymm17
vpsraq ymm16, ymm23, 20
vpmadd52huq ymm16, ymm29, ymm24
vpmadd52huq ymm16, ymm28, ymm25
vmovdqa64 ymm15, ymm16
vpmadd52huq ymm15, ymm4, ymm13
vpmadd52huq ymm15, ymm5, ymm12
vmovdqu64 ymm7, ymmword ptr [r10+1280]
vpmadd52huq ymm7, ymm2, ymm11
vpmadd52huq ymm7, ymm3, ymm10
vpsubq ymm15, ymm15, ymm7
vpsllq ymm15, ymm15, 4
vmovdqu64 ymm7, ymmword ptr [r10+1568]
vpmadd52luq ymm7, ymm28, ymm24
vmovdqu64 ymmword ptr [rdi+19968], ymm17
vmovdqa64 ymm17, ymm7
vpmadd52luq ymm17, ymm4, ymm14
vpmadd52luq ymm17, ymm5, ymm13
vpmadd52luq ymm17, ymm6, ymm12
vmovdqa64 ymm14, ymm22
vpmadd52luq ymm14, ymm3, ymm11
vpsubq ymm17, ymm17, ymm14
vpaddq ymm17, ymm17, ymm15
vmovdqu64 ymm15, ymmword ptr [r10+1408]
vpmadd52huq ymm15, ymm0, ymm9
vpmadd52huq ymm15, ymm1, ymm8
vpsllq ymm15, ymm15, 4
vpmadd52luq ymm15, ymm0, ymm10
vpmadd52luq ymm15, ymm1, ymm9
vpmadd52luq ymm15, ymm2, ymm8
vpaddq ymm15, ymm17, ymm15
vpmadd52luq ymm7, ymm31, ymm25
vpmadd52luq ymm7, ymm30, ymm26
vpmadd52luq ymm7, ymm29, ymm27
vpmadd52huq ymm16, ymm31, ymm26
vpmadd52huq ymm16, ymm30, ymm27
vpsllq ymm16, ymm16, 4
vpaddq ymm16, ymm7, ymm16
vpaddq ymm16, ymm16, ymm20
vpsubq ymm16, ymm16, ymm15
vpsraq ymm14, ymm22, 20
vpmadd52huq ymm14, ymm30, ymm24
vpmadd52huq ymm14, ymm29, ymm25
vpmadd52huq ymm14, ymm28, ymm26
vmovdqa64 ymm7, ymm14
vpmadd52huq ymm7, ymm4, ymm12
vmovdqu64 ymm6, ymmword ptr [r10+1248]
vpmadd52huq ymm6, ymm1, ymm11
vpmadd52huq ymm6, ymm2, ymm10
vpmadd52huq ymm6, ymm3, ymm9
vpsubq ymm7, ymm7, ymm6
vpsllq ymm7, ymm7, 4
vmovdqa64 ymm6, ymm23
vpmadd52luq ymm6, ymm23, ymmword ptr [r10+1024]
vpmadd52luq ymm6, ymm29, ymm24
vpmadd52luq ymm6, ymm28, ymm25
vmovdqu64 ymmword ptr [rdi+20000], ymm16
vmovdqa64 ymm16, ymm6
vpmadd52luq ymm16, ymm4, ymm13
vpmadd52luq ymm16, ymm5, ymm12
vmovdqa64 ymm13, ymm21
vpmadd52luq ymm13, ymm2, ymm11
vpmadd52luq ymm13, ymm3, ymm10
vpsubq ymm16, ymm16, ymm13
vpaddq ymm16, ymm16, ymm7
vmovdqu64 ymm13, ymmword ptr [r10+1376]
vpmadd52huq ymm13, ymm0, ymm8
vpsllq ymm13, ymm13, 4
vpmadd52luq ymm13, ymm0, ymm9
vpmadd52luq ymm13, ymm1, ymm8
vpaddq ymm13, ymm16, ymm13
vpmadd52luq ymm6, ymm31, ymm26
vpmadd52luq ymm6, ymm30, ymm27
vpmadd52huq ymm14, ymm31, ymm27
vpsllq ymm14, ymm14, 4
vpaddq ymm14, ymm6, ymm14
vmovdqu64 ymm7, ymmword ptr [r10+1536]
vpaddq ymm7, ymm14, ymm7
vpaddq ymm14, ymm7, ymm18
vpsubq ymm14, ymm14, ymm13
vmovdqu64 ymm7, ymmword ptr [r10+1472]
vpmadd52huq ymm7, ymm31, ymm24
vpmadd52huq ymm7, ymm30, ymm25
vpmadd52huq ymm7, ymm29, ymm26
vpmadd52huq ymm7, ymm28, ymm27
vmovdqu64 ymm6, ymmword ptr [r10+1216]
vpmadd52huq ymm6, ymm0, ymm11
vpmadd52huq ymm6, ymm1, ymm10
vpmadd52huq ymm6, ymm2, ymm9
vpmadd52huq ymm6, ymm3, ymm8
vpsubq ymm6, ymm7, ymm6
vpsllq ymm6, ymm6, 4
vmovdqa64 ymm5, ymm22
vpmadd52luq ymm5, ymm22, ymmword ptr [r10+1024]
vpmadd52luq ymm5, ymm30, ymm24
vpmadd52luq ymm5, ymm29, ymm25
vpmadd52luq ymm5, ymm28, ymm26
vpsraq ymm30, ymm19, 32
vpsubq ymm29, ymm21, ymm23
vpaddq ymm30, ymm30, ymm29
vpsrlq ymm29, ymm30, 16
vpaddq ymm28, ymm6, ymm29
vpaddq ymm29, ymm17, ymm29
vmovdqa64 ymm26, ymm5
vpmadd52luq ymm26, ymm4, ymm12
vmovdqa64 ymm25, ymm20
vpmadd52luq ymm25, ymm1, ymm11
vpmadd52luq ymm25, ymm2, ymm10
vpmadd52luq ymm25, ymm3, ymm9
vpsubq ymm26, ymm26, ymm25
vpaddq ymm28, ymm26, ymm28
vmovdqa64 ymm26, ymm28
vpmadd52luq ymm26, ymm0, ymm8
vpmadd52luq ymm5, ymm31, ymm27
vpsllq ymm31, ymm7, 4
vpaddq ymm31, ymm5, ymm31
vpaddq ymm31, ymm31, ymm29
vpsubq ymm31, ymm31, ymm26
vpaddq ymm29, ymm15, ymm28
vmovdqu64 ymm27, ymmword ptr [rdi+19968]
vpaddq ymm27, ymm27, ymm16
vpsraq ymm25, ymm26, 32
vpsubq ymm25, ymm25, ymm28
vmovdqu64 ymm24, ymmword ptr [r10+1056]
vpandq ymm24, ymm26, ymm24
vmovdqu64 ymm26, ymmword ptr [r10+2432]
vpshufb ymm26, ymm25, ymm26
vpaddq ymm0, ymm24, ymm26
vpsraq ymm26, ymm13, 32
vpsubq ymm26, ymm26, ymm16
vmovdqu64 ymm24, ymmword ptr [r10+1056]
vpandq ymm24, ymm13, ymm24
vmovdqu64 ymm23, ymmword ptr [r10+2432]
vpshufb ymm23, ymm26, ymm23
vpaddq ymm24, ymm24, ymm23
vpsrlq ymm25, ymm25, 16
vpaddq ymm1, ymm24, ymm25
vpsraq ymm25, ymm29, 32
vpsubq ymm28, ymm28, ymm17
vpaddq ymm28, ymm25, ymm28
vmovdqu64 ymm25, ymmword ptr [r10+1056]
vpandq ymm25, ymm29, ymm25
vmovdqu64 ymm29, ymmword ptr [r10+2432]
vpshufb ymm29, ymm28, ymm29
vpaddq ymm29, ymm25, ymm29
vpsrlq ymm26, ymm26, 16
vpaddq ymm2, ymm29, ymm26
vpsraq ymm29, ymm27, 32
vpsubq ymm26, ymm16, ymm18
vpaddq ymm29, ymm29, ymm26
vmovdqu64 ymm26, ymmword ptr [r10+1056]
vpandq ymm26, ymm27, ymm26
vmovdqu64 ymm27, ymmword ptr [r10+2432]
vpshufb ymm27, ymm29, ymm27
vpaddq ymm27, ymm26, ymm27
vpsrlq ymm28, ymm28, 16
vpaddq ymm3, ymm27, ymm28
vpsraq ymm28, ymm31, 32
vpsubq ymm27, ymm17, ymm20
vpaddq ymm28, ymm28, ymm27
vmovdqu64 ymm27, ymmword ptr [r10+1056]
vpandq ymm27, ymm31, ymm27
vmovdqu64 ymm31, ymmword ptr [r10+2432]
vpshufb ymm31, ymm28, ymm31
vpaddq ymm31, ymm27, ymm31
vpsrlq ymm29, ymm29, 16
vpaddq ymm4, ymm31, ymm29
vpsraq ymm31, ymm14, 32
vpsubq ymm29, ymm18, ymm21
vpaddq ymm31, ymm31, ymm29
vmovdqu64 ymm29, ymmword ptr [r10+1056]
vpandq ymm29, ymm14, ymm29
vmovdqu64 ymm27, ymmword ptr [r10+2432]
vpshufb ymm27, ymm31, ymm27
vpaddq ymm29, ymm29, ymm27
vpsrlq ymm28, ymm28, 16
vpaddq ymm5, ymm29, ymm28
vmovdqu64 ymm29, ymmword ptr [rdi+20000]
vpsraq ymm28, ymm29, 32
vpsubq ymm27, ymm20, ymm22
vpaddq ymm28, ymm28, ymm27
vmovdqu64 ymm27, ymmword ptr [r10+1056]
vpandq ymm27, ymm29, ymm27
vmovdqu64 ymm29, ymmword ptr [r10+2432]
vpshufb ymm29, ymm28, ymm29
vpaddq ymm29, ymm27, ymm29
vpsrlq ymm31, ymm31, 16
vpaddq ymm6, ymm29, ymm31
vmovdqu64 ymm31, ymmword ptr [r10+1056]
vpandq ymm31, ymm19, ymm31
vmovdqu64 ymm29, ymmword ptr [r10+2432]
vpshufb ymm29, ymm30, ymm29
vpaddq ymm31, ymm31, ymm29
vpsrlq ymm30, ymm28, 16
vpaddq ymm7, ymm31, ymm30
ret
.p2align 6"#,
    )
}
