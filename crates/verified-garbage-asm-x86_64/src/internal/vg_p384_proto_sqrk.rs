#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_proto_sqrk() {
    core::arch::naked_asm!(
        r#"vpaddq ymm31, ymm0, ymm4
vpaddq ymm30, ymm1, ymm5
vpaddq ymm29, ymm2, ymm6
vpaddq ymm28, ymm3, ymm7
vmovdqu64 ymm27, ymmword ptr [r10+1184]
vpmadd52huq ymm27, ymm7, ymm7
vpsllq ymm27, ymm27, 4
vmovdqu64 ymm26, ymmword ptr [r10+1152]
vpmadd52huq ymm26, ymm6, ymm7
vpmadd52huq ymm26, ymm7, ymm6
vpsllq ymm26, ymm26, 4
vpmadd52luq ymm26, ymm7, ymm7
vmovdqu64 ymm25, ymmword ptr [r10+1120]
vpmadd52huq ymm25, ymm5, ymm7
vpmadd52huq ymm25, ymm6, ymm6
vpmadd52huq ymm25, ymm7, ymm5
vpsllq ymm25, ymm25, 4
vpmadd52luq ymm25, ymm6, ymm7
vpmadd52luq ymm25, ymm7, ymm6
vmovdqu64 ymm24, ymmword ptr [r10+1088]
vpmadd52huq ymm24, ymm4, ymm7
vpmadd52huq ymm24, ymm5, ymm6
vpmadd52huq ymm24, ymm6, ymm5
vpmadd52huq ymm24, ymm7, ymm4
vpsllq ymm24, ymm24, 4
vpmadd52luq ymm24, ymm5, ymm7
vpmadd52luq ymm24, ymm6, ymm6
vpmadd52luq ymm24, ymm7, ymm5
vmovdqu64 ymm23, ymmword ptr [r10+1504]
vpmadd52huq ymm23, ymm28, ymm28
vmovdqa64 ymm22, ymm23
vpmadd52huq ymm22, ymm4, ymm6
vpmadd52huq ymm22, ymm5, ymm5
vpmadd52huq ymm22, ymm6, ymm4
vmovdqu64 ymm21, ymmword ptr [r10+1312]
vpmadd52huq ymm21, ymm3, ymm3
vpsubq ymm22, ymm22, ymm21
vpsllq ymm22, ymm22, 4
vpxorq ymm21, ymm21, ymm21
vpmadd52luq ymm21, ymm4, ymm7
vpmadd52luq ymm21, ymm5, ymm6
vpmadd52luq ymm21, ymm6, ymm5
vpmadd52luq ymm21, ymm7, ymm4
vpsubq ymm21, ymm21, ymm27
vpaddq ymm22, ymm21, ymm22
vmovdqu64 ymm21, ymmword ptr [r10+1440]
vpmadd52huq ymm21, ymm0, ymm2
vpmadd52huq ymm21, ymm1, ymm1
vpmadd52huq ymm21, ymm2, ymm0
vpsllq ymm21, ymm21, 4
vpmadd52luq ymm21, ymm0, ymm3
vpmadd52luq ymm21, ymm1, ymm2
vpmadd52luq ymm21, ymm2, ymm1
vpmadd52luq ymm21, ymm3, ymm0
vpaddq ymm21, ymm22, ymm21
vpxorq ymm20, ymm20, ymm20
vpmadd52luq ymm20, ymm31, ymm28
vpmadd52luq ymm20, ymm30, ymm29
vpmadd52luq ymm20, ymm29, ymm30
vpmadd52luq ymm20, ymm28, ymm31
vpmadd52huq ymm23, ymm31, ymm29
vpmadd52huq ymm23, ymm30, ymm30
vpmadd52huq ymm23, ymm29, ymm31
vpsllq ymm23, ymm23, 4
vpaddq ymm23, ymm20, ymm23
vpaddq ymm23, ymm23, ymm25
vpsubq ymm23, ymm23, ymm21
vpsraq ymm20, ymm27, 20
vpmadd52huq ymm20, ymm29, ymm28
vpmadd52huq ymm20, ymm28, ymm29
vmovdqa64 ymm19, ymm20
vpmadd52huq ymm19, ymm4, ymm5
vpmadd52huq ymm19, ymm5, ymm4
vmovdqu64 ymm18, ymmword ptr [r10+1280]
vpmadd52huq ymm18, ymm2, ymm3
vpmadd52huq ymm18, ymm3, ymm2
vpsubq ymm19, ymm19, ymm18
vpsllq ymm19, ymm19, 4
vmovdqu64 ymm18, ymmword ptr [r10+1568]
vpmadd52luq ymm18, ymm28, ymm28
vmovdqa64 ymm17, ymm18
vpmadd52luq ymm17, ymm4, ymm6
vpmadd52luq ymm17, ymm5, ymm5
vpmadd52luq ymm17, ymm6, ymm4
vmovdqa64 ymm16, ymm26
vpmadd52luq ymm16, ymm3, ymm3
vpsubq ymm17, ymm17, ymm16
vpaddq ymm19, ymm17, ymm19
vmovdqu64 ymm17, ymmword ptr [r10+1408]
vpmadd52huq ymm17, ymm0, ymm1
vpmadd52huq ymm17, ymm1, ymm0
vpsllq ymm17, ymm17, 4
vpmadd52luq ymm17, ymm0, ymm2
vpmadd52luq ymm17, ymm1, ymm1
vpmadd52luq ymm17, ymm2, ymm0
vpaddq ymm17, ymm19, ymm17
vpmadd52luq ymm18, ymm31, ymm29
vpmadd52luq ymm18, ymm30, ymm30
vpmadd52luq ymm18, ymm29, ymm31
vpmadd52huq ymm20, ymm31, ymm30
vpmadd52huq ymm20, ymm30, ymm31
vpsllq ymm20, ymm20, 4
vpaddq ymm20, ymm18, ymm20
vpaddq ymm20, ymm20, ymm24
vpsubq ymm20, ymm20, ymm17
vpsraq ymm18, ymm26, 20
vpmadd52huq ymm18, ymm30, ymm28
vpmadd52huq ymm18, ymm29, ymm29
vpmadd52huq ymm18, ymm28, ymm30
vmovdqa64 ymm16, ymm18
vpmadd52huq ymm16, ymm4, ymm4
vmovdqu64 ymm15, ymmword ptr [r10+1248]
vpmadd52huq ymm15, ymm1, ymm3
vpmadd52huq ymm15, ymm2, ymm2
vpmadd52huq ymm15, ymm3, ymm1
vpsubq ymm16, ymm16, ymm15
vpsllq ymm16, ymm16, 4
vmovdqa64 ymm15, ymm27
vpmadd52luq ymm15, ymm27, ymmword ptr [r10+1024]
vpmadd52luq ymm15, ymm29, ymm28
vpmadd52luq ymm15, ymm28, ymm29
vmovdqa64 ymm14, ymm15
vpmadd52luq ymm14, ymm4, ymm5
vpmadd52luq ymm14, ymm5, ymm4
vmovdqa64 ymm13, ymm25
vpmadd52luq ymm13, ymm2, ymm3
vpmadd52luq ymm13, ymm3, ymm2
vpsubq ymm14, ymm14, ymm13
vpaddq ymm16, ymm14, ymm16
vmovdqu64 ymm14, ymmword ptr [r10+1376]
vpmadd52huq ymm14, ymm0, ymm0
vpsllq ymm14, ymm14, 4
vpmadd52luq ymm14, ymm0, ymm1
vpmadd52luq ymm14, ymm1, ymm0
vpaddq ymm14, ymm16, ymm14
vpmadd52luq ymm15, ymm31, ymm30
vpmadd52luq ymm15, ymm30, ymm31
vpmadd52huq ymm18, ymm31, ymm31
vpsllq ymm18, ymm18, 4
vpaddq ymm18, ymm15, ymm18
vmovdqu64 ymm15, ymmword ptr [r10+1536]
vpaddq ymm15, ymm18, ymm15
vpaddq ymm18, ymm15, ymm22
vpsubq ymm18, ymm18, ymm14
vmovdqu64 ymm15, ymmword ptr [r10+1472]
vpmadd52huq ymm15, ymm31, ymm28
vpmadd52huq ymm15, ymm30, ymm29
vpmadd52huq ymm15, ymm29, ymm30
vpmadd52huq ymm15, ymm28, ymm31
vmovdqu64 ymm13, ymmword ptr [r10+1216]
vpmadd52huq ymm13, ymm0, ymm3
vpmadd52huq ymm13, ymm1, ymm2
vpmadd52huq ymm13, ymm2, ymm1
vpmadd52huq ymm13, ymm3, ymm0
vpsubq ymm13, ymm15, ymm13
vpsllq ymm13, ymm13, 4
vmovdqa64 ymm12, ymm26
vpmadd52luq ymm12, ymm26, ymmword ptr [r10+1024]
vpmadd52luq ymm12, ymm30, ymm28
vpmadd52luq ymm12, ymm29, ymm29
vpmadd52luq ymm12, ymm28, ymm30
vpsraq ymm30, ymm23, 32
vpsubq ymm29, ymm25, ymm27
vpaddq ymm30, ymm30, ymm29
vpsrlq ymm29, ymm30, 16
vpaddq ymm28, ymm13, ymm29
vpaddq ymm29, ymm19, ymm29
vmovdqa64 ymm27, ymm12
vpmadd52luq ymm27, ymm4, ymm4
vmovdqa64 ymm13, ymm24
vpmadd52luq ymm13, ymm1, ymm3
vpmadd52luq ymm13, ymm2, ymm2
vpmadd52luq ymm13, ymm3, ymm1
vpsubq ymm27, ymm27, ymm13
vpaddq ymm28, ymm27, ymm28
vmovdqa64 ymm27, ymm28
vpmadd52luq ymm27, ymm0, ymm0
vpmadd52luq ymm12, ymm31, ymm31
vpsllq ymm31, ymm15, 4
vpaddq ymm31, ymm12, ymm31
vpaddq ymm31, ymm31, ymm29
vpsubq ymm31, ymm31, ymm27
vpaddq ymm29, ymm17, ymm28
vpaddq ymm21, ymm21, ymm16
vpsraq ymm17, ymm27, 32
vpsubq ymm17, ymm17, ymm28
vmovdqu64 ymm15, ymmword ptr [r10+1056]
vpandq ymm15, ymm27, ymm15
vmovdqu64 ymm27, ymmword ptr [r10+2432]
vpshufb ymm27, ymm17, ymm27
vpaddq ymm0, ymm15, ymm27
vpsraq ymm27, ymm14, 32
vpsubq ymm27, ymm27, ymm16
vmovdqu64 ymm15, ymmword ptr [r10+1056]
vpandq ymm15, ymm14, ymm15
vmovdqu64 ymm14, ymmword ptr [r10+2432]
vpshufb ymm14, ymm27, ymm14
vpaddq ymm15, ymm15, ymm14
vpsrlq ymm17, ymm17, 16
vpaddq ymm1, ymm15, ymm17
vpsraq ymm17, ymm29, 32
vpsubq ymm28, ymm28, ymm19
vpaddq ymm28, ymm17, ymm28
vmovdqu64 ymm17, ymmword ptr [r10+1056]
vpandq ymm17, ymm29, ymm17
vmovdqu64 ymm29, ymmword ptr [r10+2432]
vpshufb ymm29, ymm28, ymm29
vpaddq ymm29, ymm17, ymm29
vpsrlq ymm27, ymm27, 16
vpaddq ymm2, ymm29, ymm27
vpsraq ymm29, ymm21, 32
vpsubq ymm27, ymm16, ymm22
vpaddq ymm29, ymm29, ymm27
vmovdqu64 ymm27, ymmword ptr [r10+1056]
vpandq ymm27, ymm21, ymm27
vmovdqu64 ymm21, ymmword ptr [r10+2432]
vpshufb ymm21, ymm29, ymm21
vpaddq ymm27, ymm27, ymm21
vpsrlq ymm28, ymm28, 16
vpaddq ymm3, ymm27, ymm28
vpsraq ymm28, ymm31, 32
vpsubq ymm27, ymm19, ymm24
vpaddq ymm28, ymm28, ymm27
vmovdqu64 ymm27, ymmword ptr [r10+1056]
vpandq ymm27, ymm31, ymm27
vmovdqu64 ymm31, ymmword ptr [r10+2432]
vpshufb ymm31, ymm28, ymm31
vpaddq ymm31, ymm27, ymm31
vpsrlq ymm29, ymm29, 16
vpaddq ymm4, ymm31, ymm29
vpsraq ymm31, ymm18, 32
vpsubq ymm29, ymm22, ymm25
vpaddq ymm31, ymm31, ymm29
vmovdqu64 ymm29, ymmword ptr [r10+1056]
vpandq ymm29, ymm18, ymm29
vmovdqu64 ymm27, ymmword ptr [r10+2432]
vpshufb ymm27, ymm31, ymm27
vpaddq ymm29, ymm29, ymm27
vpsrlq ymm28, ymm28, 16
vpaddq ymm5, ymm29, ymm28
vpsraq ymm29, ymm20, 32
vpsubq ymm28, ymm24, ymm26
vpaddq ymm29, ymm29, ymm28
vmovdqu64 ymm28, ymmword ptr [r10+1056]
vpandq ymm28, ymm20, ymm28
vmovdqu64 ymm27, ymmword ptr [r10+2432]
vpshufb ymm27, ymm29, ymm27
vpaddq ymm28, ymm28, ymm27
vpsrlq ymm31, ymm31, 16
vpaddq ymm6, ymm28, ymm31
vmovdqu64 ymm31, ymmword ptr [r10+1056]
vpandq ymm31, ymm23, ymm31
vmovdqu64 ymm28, ymmword ptr [r10+2432]
vpshufb ymm28, ymm30, ymm28
vpaddq ymm31, ymm31, ymm28
vpsrlq ymm30, ymm29, 16
vpaddq ymm7, ymm31, ymm30
ret
.p2align 6"#,
    )
}
