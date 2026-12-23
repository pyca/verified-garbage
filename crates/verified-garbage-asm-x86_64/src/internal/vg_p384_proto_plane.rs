#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_proto_plane() {
    core::arch::naked_asm!(
        r#"vpermq ymm31, ymm0, 255
vmovdqu64 ymm30, ymmword ptr [r10+1600]
vpaddq ymm30, ymm31, ymm30
vpermq ymm31, ymm0, 0
vpsubq ymm31, ymm30, ymm31
vpermq ymm30, ymm0, 170
vpsubq ymm30, ymm31, ymm30
vpermq ymm29, ymm0, 128
vmovdqu64 ymm28, ymmword ptr [r10+2112]
vmovdqa64 ymm27, ymm29
vpternlogq ymm27, ymm30, ymm28, 216
vmovdqu64 ymm28, ymmword ptr [r10+2176]
vpternlogq ymm27, ymm31, ymm28, 216
vmovdqu64 ymm28, ymmword ptr [r10+2176]
vpternlogq ymm30, ymm31, ymm28, 216
vmovdqu64 ymm31, ymmword ptr [r10+2240]
vpternlogq ymm30, ymm29, ymm31, 216
vpermq ymm31, ymm1, 255
vmovdqu64 ymm29, ymmword ptr [r10+1632]
vpaddq ymm29, ymm31, ymm29
vpermq ymm31, ymm1, 0
vpsubq ymm31, ymm29, ymm31
vpermq ymm29, ymm1, 170
vpsubq ymm29, ymm31, ymm29
vpermq ymm28, ymm1, 128
vmovdqu64 ymm26, ymmword ptr [r10+2112]
vmovdqa64 ymm25, ymm28
vpternlogq ymm25, ymm29, ymm26, 216
vmovdqu64 ymm26, ymmword ptr [r10+2176]
vpternlogq ymm25, ymm31, ymm26, 216
vmovdqu64 ymm26, ymmword ptr [r10+2176]
vpternlogq ymm29, ymm31, ymm26, 216
vmovdqu64 ymm31, ymmword ptr [r10+2240]
vpternlogq ymm29, ymm28, ymm31, 216
vpermq ymm31, ymm2, 255
vmovdqu64 ymm28, ymmword ptr [r10+1664]
vpaddq ymm28, ymm31, ymm28
vpermq ymm31, ymm2, 0
vpsubq ymm31, ymm28, ymm31
vpermq ymm28, ymm2, 170
vpsubq ymm28, ymm31, ymm28
vpermq ymm26, ymm2, 128
vmovdqu64 ymm24, ymmword ptr [r10+2112]
vmovdqa64 ymm23, ymm26
vpternlogq ymm23, ymm28, ymm24, 216
vmovdqu64 ymm24, ymmword ptr [r10+2176]
vpternlogq ymm23, ymm31, ymm24, 216
vmovdqu64 ymm24, ymmword ptr [r10+2176]
vpternlogq ymm28, ymm31, ymm24, 216
vmovdqu64 ymm31, ymmword ptr [r10+2240]
vpternlogq ymm28, ymm26, ymm31, 216
vpermq ymm31, ymm3, 255
vmovdqu64 ymm26, ymmword ptr [r10+1696]
vpaddq ymm26, ymm31, ymm26
vpermq ymm31, ymm3, 0
vpsubq ymm31, ymm26, ymm31
vpermq ymm26, ymm3, 170
vpsubq ymm26, ymm31, ymm26
vpermq ymm24, ymm3, 128
vmovdqu64 ymm22, ymmword ptr [r10+2112]
vmovdqa64 ymm21, ymm24
vpternlogq ymm21, ymm26, ymm22, 216
vmovdqu64 ymm22, ymmword ptr [r10+2176]
vpternlogq ymm21, ymm31, ymm22, 216
vmovdqu64 ymm22, ymmword ptr [r10+2176]
vpternlogq ymm26, ymm31, ymm22, 216
vmovdqu64 ymm31, ymmword ptr [r10+2240]
vpternlogq ymm26, ymm24, ymm31, 216
vpermq ymm31, ymm4, 255
vmovdqu64 ymm24, ymmword ptr [r10+1696]
vpaddq ymm24, ymm31, ymm24
vpermq ymm31, ymm4, 0
vpsubq ymm31, ymm24, ymm31
vpermq ymm24, ymm4, 170
vpsubq ymm24, ymm31, ymm24
vpermq ymm22, ymm4, 128
vmovdqu64 ymm20, ymmword ptr [r10+2112]
vmovdqa64 ymm19, ymm22
vpternlogq ymm19, ymm24, ymm20, 216
vmovdqu64 ymm20, ymmword ptr [r10+2176]
vpternlogq ymm19, ymm31, ymm20, 216
vmovdqu64 ymm20, ymmword ptr [r10+2176]
vpternlogq ymm24, ymm31, ymm20, 216
vmovdqu64 ymm31, ymmword ptr [r10+2240]
vpternlogq ymm24, ymm22, ymm31, 216
vpermq ymm31, ymm5, 255
vmovdqu64 ymm22, ymmword ptr [r10+1696]
vpaddq ymm22, ymm31, ymm22
vpermq ymm31, ymm5, 0
vpsubq ymm31, ymm22, ymm31
vpermq ymm22, ymm5, 170
vpsubq ymm22, ymm31, ymm22
vpermq ymm20, ymm5, 128
vmovdqu64 ymm18, ymmword ptr [r10+2112]
vmovdqa64 ymm17, ymm20
vpternlogq ymm17, ymm22, ymm18, 216
vmovdqu64 ymm18, ymmword ptr [r10+2176]
vpternlogq ymm17, ymm31, ymm18, 216
vmovdqu64 ymm18, ymmword ptr [r10+2176]
vpternlogq ymm22, ymm31, ymm18, 216
vmovdqu64 ymm31, ymmword ptr [r10+2240]
vpternlogq ymm22, ymm20, ymm31, 216
vpermq ymm31, ymm6, 255
vmovdqu64 ymm20, ymmword ptr [r10+1696]
vpaddq ymm20, ymm31, ymm20
vpermq ymm31, ymm6, 0
vpsubq ymm31, ymm20, ymm31
vpermq ymm20, ymm6, 170
vpsubq ymm20, ymm31, ymm20
vpermq ymm18, ymm6, 128
vmovdqu64 ymm16, ymmword ptr [r10+2112]
vmovdqa64 ymm15, ymm18
vpternlogq ymm15, ymm20, ymm16, 216
vmovdqu64 ymm16, ymmword ptr [r10+2176]
vpternlogq ymm15, ymm31, ymm16, 216
vmovdqu64 ymm16, ymmword ptr [r10+2176]
vpternlogq ymm20, ymm31, ymm16, 216
vmovdqu64 ymm31, ymmword ptr [r10+2240]
vpternlogq ymm20, ymm18, ymm31, 216
vpermq ymm31, ymm7, 255
vmovdqu64 ymm18, ymmword ptr [r10+1824]
vpaddq ymm18, ymm31, ymm18
vpermq ymm31, ymm7, 0
vpsubq ymm31, ymm18, ymm31
vpermq ymm18, ymm7, 170
vpsubq ymm18, ymm31, ymm18
vpermq ymm16, ymm7, 128
vmovdqu64 ymm14, ymmword ptr [r10+2112]
vmovdqa64 ymm13, ymm16
vpternlogq ymm13, ymm18, ymm14, 216
vmovdqu64 ymm14, ymmword ptr [r10+2176]
vpternlogq ymm13, ymm31, ymm14, 216
vmovdqu64 ymm14, ymmword ptr [r10+2176]
vpternlogq ymm18, ymm31, ymm14, 216
vmovdqu64 ymm31, ymmword ptr [r10+2240]
vpternlogq ymm18, ymm16, ymm31, 216
vpaddq ymm31, ymm27, ymm19
vpaddq ymm16, ymm25, ymm17
vpaddq ymm14, ymm23, ymm15
vpaddq ymm12, ymm21, ymm13
vpaddq ymm11, ymm30, ymm24
vpaddq ymm10, ymm29, ymm22
vpaddq ymm9, ymm28, ymm20
vpaddq ymm8, ymm26, ymm18
vmovdqu64 ymmword ptr [rdi+19968], ymm7
vmovdqu64 ymm7, ymmword ptr [r10+1184]
vpmadd52huq ymm7, ymm13, ymm18
vpsllq ymm7, ymm7, 4
vmovdqu64 ymmword ptr [rdi+20000], ymm6
vmovdqu64 ymm6, ymmword ptr [r10+1152]
vpmadd52huq ymm6, ymm15, ymm18
vpmadd52huq ymm6, ymm13, ymm20
vpsllq ymm6, ymm6, 4
vpmadd52luq ymm6, ymm13, ymm18
vmovdqu64 ymmword ptr [rdi+20032], ymm5
vmovdqu64 ymm5, ymmword ptr [r10+1120]
vpmadd52huq ymm5, ymm17, ymm18
vpmadd52huq ymm5, ymm15, ymm20
vpmadd52huq ymm5, ymm13, ymm22
vpsllq ymm5, ymm5, 4
vpmadd52luq ymm5, ymm15, ymm18
vpmadd52luq ymm5, ymm13, ymm20
vmovdqu64 ymmword ptr [rdi+20064], ymm4
vmovdqu64 ymm4, ymmword ptr [r10+1088]
vpmadd52huq ymm4, ymm19, ymm18
vpmadd52huq ymm4, ymm17, ymm20
vpmadd52huq ymm4, ymm15, ymm22
vpmadd52huq ymm4, ymm13, ymm24
vpsllq ymm4, ymm4, 4
vpmadd52luq ymm4, ymm17, ymm18
vpmadd52luq ymm4, ymm15, ymm20
vpmadd52luq ymm4, ymm13, ymm22
vmovdqu64 ymmword ptr [rdi+20096], ymm3
vmovdqu64 ymm3, ymmword ptr [r10+1504]
vpmadd52huq ymm3, ymm12, ymm8
vmovdqu64 ymmword ptr [rdi+20128], ymm2
vmovdqa64 ymm2, ymm3
vpmadd52huq ymm2, ymm19, ymm20
vpmadd52huq ymm2, ymm17, ymm22
vpmadd52huq ymm2, ymm15, ymm24
vmovdqu64 ymmword ptr [rdi+20160], ymm1
vmovdqu64 ymm1, ymmword ptr [r10+1312]
vpmadd52huq ymm1, ymm21, ymm26
vpsubq ymm2, ymm2, ymm1
vpsllq ymm2, ymm2, 4
vpxorq ymm1, ymm1, ymm1
vpmadd52luq ymm1, ymm19, ymm18
vpmadd52luq ymm1, ymm17, ymm20
vpmadd52luq ymm1, ymm15, ymm22
vpmadd52luq ymm1, ymm13, ymm24
vpsubq ymm18, ymm1, ymm7
vpaddq ymm18, ymm18, ymm2
vmovdqu64 ymm13, ymmword ptr [r10+1440]
vpmadd52huq ymm13, ymm27, ymm28
vpmadd52huq ymm13, ymm25, ymm29
vpmadd52huq ymm13, ymm23, ymm30
vpsllq ymm13, ymm13, 4
vpmadd52luq ymm13, ymm27, ymm26
vpmadd52luq ymm13, ymm25, ymm28
vpmadd52luq ymm13, ymm23, ymm29
vpmadd52luq ymm13, ymm21, ymm30
vpaddq ymm13, ymm18, ymm13
vpxorq ymm2, ymm2, ymm2
vpmadd52luq ymm2, ymm31, ymm8
vpmadd52luq ymm2, ymm16, ymm9
vpmadd52luq ymm2, ymm14, ymm10
vpmadd52luq ymm2, ymm12, ymm11
vpmadd52huq ymm3, ymm31, ymm9
vpmadd52huq ymm3, ymm16, ymm10
vpmadd52huq ymm3, ymm14, ymm11
vpsllq ymm3, ymm3, 4
vpaddq ymm3, ymm2, ymm3
vpaddq ymm3, ymm3, ymm5
vpsubq ymm3, ymm3, ymm13
vpsraq ymm2, ymm7, 20
vpmadd52huq ymm2, ymm14, ymm8
vpmadd52huq ymm2, ymm12, ymm9
vmovdqa64 ymm1, ymm2
vpmadd52huq ymm1, ymm19, ymm22
vpmadd52huq ymm1, ymm17, ymm24
vmovdqu64 ymmword ptr [rdi+20192], ymm0
vmovdqu64 ymm0, ymmword ptr [r10+1280]
vpmadd52huq ymm0, ymm23, ymm26
vpmadd52huq ymm0, ymm21, ymm28
vpsubq ymm1, ymm1, ymm0
vpsllq ymm1, ymm1, 4
vmovdqu64 ymm0, ymmword ptr [r10+1568]
vpmadd52luq ymm0, ymm12, ymm8
vmovdqu64 ymmword ptr [rdi+20224], ymm13
vmovdqa64 ymm13, ymm0
vpmadd52luq ymm13, ymm19, ymm20
vpmadd52luq ymm13, ymm17, ymm22
vpmadd52luq ymm13, ymm15, ymm24
vmovdqa64 ymm20, ymm6
vpmadd52luq ymm20, ymm21, ymm26
vpsubq ymm20, ymm13, ymm20
vpaddq ymm20, ymm20, ymm1
vmovdqu64 ymm15, ymmword ptr [r10+1408]
vpmadd52huq ymm15, ymm27, ymm29
vpmadd52huq ymm15, ymm25, ymm30
vpsllq ymm15, ymm15, 4
vpmadd52luq ymm15, ymm27, ymm28
vpmadd52luq ymm15, ymm25, ymm29
vpmadd52luq ymm15, ymm23, ymm30
vpaddq ymm15, ymm20, ymm15
vpmadd52luq ymm0, ymm31, ymm9
vpmadd52luq ymm0, ymm16, ymm10
vpmadd52luq ymm0, ymm14, ymm11
vpmadd52huq ymm2, ymm31, ymm10
vpmadd52huq ymm2, ymm16, ymm11
vpsllq ymm13, ymm2, 4
vpaddq ymm13, ymm0, ymm13
vpaddq ymm13, ymm13, ymm4
vpsubq ymm13, ymm13, ymm15
vpsraq ymm2, ymm6, 20
vpmadd52huq ymm2, ymm16, ymm8
vpmadd52huq ymm2, ymm14, ymm9
vpmadd52huq ymm2, ymm12, ymm10
vmovdqa64 ymm1, ymm2
vpmadd52huq ymm1, ymm19, ymm24
vmovdqu64 ymm0, ymmword ptr [r10+1248]
vpmadd52huq ymm0, ymm25, ymm26
vpmadd52huq ymm0, ymm23, ymm28
vpmadd52huq ymm0, ymm21, ymm29
vpsubq ymm1, ymm1, ymm0
vpsllq ymm1, ymm1, 4
vmovdqa64 ymm0, ymm7
vpmadd52luq ymm0, ymm7, ymmword ptr [r10+1024]
vpmadd52luq ymm0, ymm14, ymm8
vpmadd52luq ymm0, ymm12, ymm9
vmovdqu64 ymmword ptr [rdi+20256], ymm13
vmovdqa64 ymm13, ymm0
vpmadd52luq ymm13, ymm19, ymm22
vpmadd52luq ymm13, ymm17, ymm24
vmovdqa64 ymm22, ymm5
vpmadd52luq ymm22, ymm23, ymm26
vpmadd52luq ymm22, ymm21, ymm28
vpsubq ymm22, ymm13, ymm22
vpaddq ymm22, ymm22, ymm1
vmovdqu64 ymm17, ymmword ptr [r10+1376]
vpmadd52huq ymm17, ymm27, ymm30
vpsllq ymm17, ymm17, 4
vpmadd52luq ymm17, ymm27, ymm29
vpmadd52luq ymm17, ymm25, ymm30
vpaddq ymm17, ymm22, ymm17
vpmadd52luq ymm0, ymm31, ymm10
vpmadd52luq ymm0, ymm16, ymm11
vpmadd52huq ymm2, ymm31, ymm11
vpsllq ymm13, ymm2, 4
vpaddq ymm13, ymm0, ymm13
vmovdqu64 ymm2, ymmword ptr [r10+1536]
vpaddq ymm2, ymm13, ymm2
vpaddq ymm13, ymm2, ymm18
vpsubq ymm13, ymm13, ymm17
vmovdqu64 ymm2, ymmword ptr [r10+1472]
vpmadd52huq ymm2, ymm31, ymm8
vpmadd52huq ymm2, ymm16, ymm9
vpmadd52huq ymm2, ymm14, ymm10
vpmadd52huq ymm2, ymm12, ymm11
vmovdqu64 ymm1, ymmword ptr [r10+1216]
vpmadd52huq ymm1, ymm27, ymm26
vpmadd52huq ymm1, ymm25, ymm28
vpmadd52huq ymm1, ymm23, ymm29
vpmadd52huq ymm1, ymm21, ymm30
vpsubq ymm1, ymm2, ymm1
vpsllq ymm1, ymm1, 4
vmovdqa64 ymm0, ymm6
vpmadd52luq ymm0, ymm6, ymmword ptr [r10+1024]
vpmadd52luq ymm0, ymm16, ymm8
vpmadd52luq ymm0, ymm14, ymm9
vpmadd52luq ymm0, ymm12, ymm10
vpsraq ymm16, ymm3, 32
vpsubq ymm14, ymm5, ymm7
vpaddq ymm16, ymm16, ymm14
vpsrlq ymm14, ymm16, 16
vpaddq ymm12, ymm1, ymm14
vpaddq ymm14, ymm20, ymm14
vmovdqa64 ymm10, ymm0
vpmadd52luq ymm10, ymm19, ymm24
vmovdqa64 ymm24, ymm4
vpmadd52luq ymm24, ymm25, ymm26
vpmadd52luq ymm24, ymm23, ymm28
vpmadd52luq ymm24, ymm21, ymm29
vpsubq ymm29, ymm10, ymm24
vpaddq ymm29, ymm29, ymm12
vmovdqa64 ymm28, ymm29
vpmadd52luq ymm28, ymm27, ymm30
vpmadd52luq ymm0, ymm31, ymm11
vpsllq ymm31, ymm2, 4
vpaddq ymm31, ymm0, ymm31
vpaddq ymm31, ymm31, ymm14
vpsubq ymm31, ymm31, ymm28
vpaddq ymm30, ymm15, ymm29
vmovdqu64 ymm27, ymmword ptr [rdi+20224]
vpaddq ymm27, ymm27, ymm22
vpsraq ymm26, ymm28, 32
vpsubq ymm26, ymm26, ymm29
vmovdqu64 ymm25, ymmword ptr [r10+1056]
vpandq ymm25, ymm28, ymm25
vmovdqu64 ymm28, ymmword ptr [r10+2432]
vpshufb ymm28, ymm26, ymm28
vpaddq ymm28, ymm25, ymm28
vpsraq ymm25, ymm17, 32
vpsubq ymm25, ymm25, ymm22
vmovdqu64 ymm24, ymmword ptr [r10+1056]
vpandq ymm24, ymm17, ymm24
vmovdqu64 ymm23, ymmword ptr [r10+2432]
vpshufb ymm23, ymm25, ymm23
vpaddq ymm24, ymm24, ymm23
vpsrlq ymm26, ymm26, 16
vpaddq ymm26, ymm24, ymm26
vpsraq ymm24, ymm30, 32
vpsubq ymm29, ymm29, ymm20
vpaddq ymm29, ymm24, ymm29
vmovdqu64 ymm24, ymmword ptr [r10+1056]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm30, ymmword ptr [r10+2432]
vpshufb ymm30, ymm29, ymm30
vpaddq ymm30, ymm24, ymm30
vpsrlq ymm25, ymm25, 16
vpaddq ymm30, ymm30, ymm25
vpsraq ymm25, ymm27, 32
vpsubq ymm24, ymm22, ymm18
vpaddq ymm25, ymm25, ymm24
vmovdqu64 ymm24, ymmword ptr [r10+1056]
vpandq ymm24, ymm27, ymm24
vmovdqu64 ymm27, ymmword ptr [r10+2432]
vpshufb ymm27, ymm25, ymm27
vpaddq ymm27, ymm24, ymm27
vpsrlq ymm29, ymm29, 16
vpaddq ymm29, ymm27, ymm29
vpsraq ymm27, ymm31, 32
vpsubq ymm24, ymm20, ymm4
vpaddq ymm27, ymm27, ymm24
vmovdqu64 ymm24, ymmword ptr [r10+1056]
vpandq ymm24, ymm31, ymm24
vmovdqu64 ymm31, ymmword ptr [r10+2432]
vpshufb ymm31, ymm27, ymm31
vpaddq ymm31, ymm24, ymm31
vpsrlq ymm25, ymm25, 16
vpaddq ymm31, ymm31, ymm25
vpsraq ymm25, ymm13, 32
vpsubq ymm24, ymm18, ymm5
vpaddq ymm25, ymm25, ymm24
vmovdqu64 ymm24, ymmword ptr [r10+1056]
vpandq ymm24, ymm13, ymm24
vmovdqu64 ymm23, ymmword ptr [r10+2432]
vpshufb ymm23, ymm25, ymm23
vpaddq ymm24, ymm24, ymm23
vpsrlq ymm27, ymm27, 16
vpaddq ymm27, ymm24, ymm27
vmovdqu64 ymm24, ymmword ptr [rdi+20256]
vpsraq ymm23, ymm24, 32
vpsubq ymm22, ymm4, ymm6
vpaddq ymm23, ymm23, ymm22
vmovdqu64 ymm22, ymmword ptr [r10+1056]
vpandq ymm22, ymm24, ymm22
vmovdqu64 ymm24, ymmword ptr [r10+2432]
vpshufb ymm24, ymm23, ymm24
vpaddq ymm24, ymm22, ymm24
vpsrlq ymm25, ymm25, 16
vpaddq ymm25, ymm24, ymm25
vmovdqu64 ymm24, ymmword ptr [r10+1056]
vpandq ymm24, ymm3, ymm24
vmovdqu64 ymm22, ymmword ptr [r10+2432]
vpshufb ymm22, ymm16, ymm22
vpaddq ymm24, ymm24, ymm22
vpsrlq ymm23, ymm23, 16
vpaddq ymm24, ymm24, ymm23
vpermq ymm23, ymm28, 85
vmovdqu64 ymm22, ymmword ptr [r10+1856]
vpaddq ymm22, ymm23, ymm22
vpermq ymm21, ymm28, 170
vpsubq ymm22, ymm22, ymm21
vmovdqu64 ymm21, ymmword ptr [r10+2208]
vpternlogq ymm28, ymm22, ymm21, 216
vmovdqu64 ymm21, ymmword ptr [rdi+20192]
vmovdqu64 ymm20, ymmword ptr [r10+2144]
vpternlogq ymm23, ymm21, ymm20, 216
vmovdqu64 ymm21, ymmword ptr [r10+2272]
vpternlogq ymm23, ymm22, ymm21, 216
vpermq ymm22, ymm26, 85
vmovdqu64 ymm21, ymmword ptr [r10+1888]
vpaddq ymm21, ymm22, ymm21
vpermq ymm20, ymm26, 170
vpsubq ymm21, ymm21, ymm20
vmovdqu64 ymm20, ymmword ptr [r10+2208]
vpternlogq ymm26, ymm21, ymm20, 216
vmovdqu64 ymm20, ymmword ptr [rdi+20160]
vmovdqu64 ymm19, ymmword ptr [r10+2144]
vpternlogq ymm22, ymm20, ymm19, 216
vmovdqu64 ymm20, ymmword ptr [r10+2272]
vpternlogq ymm22, ymm21, ymm20, 216
vpermq ymm21, ymm30, 85
vmovdqu64 ymm20, ymmword ptr [r10+1920]
vpaddq ymm20, ymm21, ymm20
vpermq ymm19, ymm30, 170
vpsubq ymm20, ymm20, ymm19
vmovdqu64 ymm19, ymmword ptr [r10+2208]
vpternlogq ymm30, ymm20, ymm19, 216
vmovdqu64 ymm19, ymmword ptr [rdi+20128]
vmovdqu64 ymm18, ymmword ptr [r10+2144]
vpternlogq ymm21, ymm19, ymm18, 216
vmovdqu64 ymm19, ymmword ptr [r10+2272]
vpternlogq ymm21, ymm20, ymm19, 216
vpermq ymm20, ymm29, 85
vmovdqu64 ymm19, ymmword ptr [r10+1632]
vpaddq ymm19, ymm20, ymm19
vpermq ymm18, ymm29, 170
vpsubq ymm19, ymm19, ymm18
vmovdqu64 ymm18, ymmword ptr [r10+2208]
vpternlogq ymm29, ymm19, ymm18, 216
vmovdqu64 ymm18, ymmword ptr [rdi+20096]
vmovdqu64 ymm17, ymmword ptr [r10+2144]
vpternlogq ymm20, ymm18, ymm17, 216
vmovdqu64 ymm18, ymmword ptr [r10+2272]
vpternlogq ymm20, ymm19, ymm18, 216
vpermq ymm19, ymm31, 85
vmovdqu64 ymm18, ymmword ptr [r10+1632]
vpaddq ymm18, ymm19, ymm18
vpermq ymm17, ymm31, 170
vpsubq ymm18, ymm18, ymm17
vmovdqu64 ymm17, ymmword ptr [r10+2208]
vpternlogq ymm31, ymm18, ymm17, 216
vmovdqu64 ymm17, ymmword ptr [rdi+20064]
vmovdqu64 ymm16, ymmword ptr [r10+2144]
vpternlogq ymm19, ymm17, ymm16, 216
vmovdqu64 ymm17, ymmword ptr [r10+2272]
vpternlogq ymm19, ymm18, ymm17, 216
vpermq ymm18, ymm27, 85
vmovdqu64 ymm17, ymmword ptr [r10+1632]
vpaddq ymm17, ymm18, ymm17
vpermq ymm16, ymm27, 170
vpsubq ymm17, ymm17, ymm16
vmovdqu64 ymm16, ymmword ptr [r10+2208]
vpternlogq ymm27, ymm17, ymm16, 216
vmovdqu64 ymm16, ymmword ptr [rdi+20032]
vmovdqu64 ymm15, ymmword ptr [r10+2144]
vpternlogq ymm18, ymm16, ymm15, 216
vmovdqu64 ymm16, ymmword ptr [r10+2272]
vpternlogq ymm18, ymm17, ymm16, 216
vpermq ymm17, ymm25, 85
vmovdqu64 ymm16, ymmword ptr [r10+1632]
vpaddq ymm16, ymm17, ymm16
vpermq ymm15, ymm25, 170
vpsubq ymm16, ymm16, ymm15
vmovdqu64 ymm15, ymmword ptr [r10+2208]
vpternlogq ymm25, ymm16, ymm15, 216
vmovdqu64 ymm15, ymmword ptr [rdi+20000]
vmovdqu64 ymm14, ymmword ptr [r10+2144]
vpternlogq ymm17, ymm15, ymm14, 216
vmovdqu64 ymm15, ymmword ptr [r10+2272]
vpternlogq ymm17, ymm16, ymm15, 216
vpermq ymm16, ymm24, 85
vmovdqu64 ymm15, ymmword ptr [r10+2080]
vpaddq ymm15, ymm16, ymm15
vpermq ymm14, ymm24, 170
vpsubq ymm15, ymm15, ymm14
vmovdqu64 ymm14, ymmword ptr [r10+2208]
vpternlogq ymm24, ymm15, ymm14, 216
vmovdqu64 ymm14, ymmword ptr [rdi+19968]
vmovdqu64 ymm13, ymmword ptr [r10+2144]
vpternlogq ymm16, ymm14, ymm13, 216
vmovdqu64 ymm14, ymmword ptr [r10+2272]
vpternlogq ymm16, ymm15, ymm14, 216
vpaddq ymm15, ymm28, ymm31
vpaddq ymm14, ymm26, ymm27
vpaddq ymm13, ymm30, ymm25
vpaddq ymm12, ymm29, ymm24
vpaddq ymm11, ymm23, ymm19
vpaddq ymm10, ymm22, ymm18
vpaddq ymm9, ymm21, ymm17
vpaddq ymm8, ymm20, ymm16
vmovdqu64 ymm7, ymmword ptr [r10+1184]
vpmadd52huq ymm7, ymm24, ymm16
vpsllq ymm7, ymm7, 4
vmovdqu64 ymm6, ymmword ptr [r10+1152]
vpmadd52huq ymm6, ymm25, ymm16
vpmadd52huq ymm6, ymm24, ymm17
vpsllq ymm6, ymm6, 4
vpmadd52luq ymm6, ymm24, ymm16
vmovdqu64 ymm5, ymmword ptr [r10+1120]
vpmadd52huq ymm5, ymm27, ymm16
vpmadd52huq ymm5, ymm25, ymm17
vpmadd52huq ymm5, ymm24, ymm18
vpsllq ymm5, ymm5, 4
vpmadd52luq ymm5, ymm25, ymm16
vpmadd52luq ymm5, ymm24, ymm17
vmovdqu64 ymm4, ymmword ptr [r10+1088]
vpmadd52huq ymm4, ymm31, ymm16
vpmadd52huq ymm4, ymm27, ymm17
vpmadd52huq ymm4, ymm25, ymm18
vpmadd52huq ymm4, ymm24, ymm19
vpsllq ymm4, ymm4, 4
vpmadd52luq ymm4, ymm27, ymm16
vpmadd52luq ymm4, ymm25, ymm17
vpmadd52luq ymm4, ymm24, ymm18
vmovdqu64 ymm3, ymmword ptr [r10+1504]
vpmadd52huq ymm3, ymm12, ymm8
vmovdqa64 ymm2, ymm3
vpmadd52huq ymm2, ymm31, ymm17
vpmadd52huq ymm2, ymm27, ymm18
vpmadd52huq ymm2, ymm25, ymm19
vmovdqu64 ymm1, ymmword ptr [r10+1312]
vpmadd52huq ymm1, ymm29, ymm20
vpsubq ymm2, ymm2, ymm1
vpsllq ymm2, ymm2, 4
vpxorq ymm1, ymm1, ymm1
vpmadd52luq ymm1, ymm31, ymm16
vpmadd52luq ymm1, ymm27, ymm17
vpmadd52luq ymm1, ymm25, ymm18
vpmadd52luq ymm1, ymm24, ymm19
vpsubq ymm24, ymm1, ymm7
vpaddq ymm24, ymm24, ymm2
vmovdqu64 ymm16, ymmword ptr [r10+1440]
vpmadd52huq ymm16, ymm28, ymm21
vpmadd52huq ymm16, ymm26, ymm22
vpmadd52huq ymm16, ymm30, ymm23
vpsllq ymm16, ymm16, 4
vpmadd52luq ymm16, ymm28, ymm20
vpmadd52luq ymm16, ymm26, ymm21
vpmadd52luq ymm16, ymm30, ymm22
vpmadd52luq ymm16, ymm29, ymm23
vpaddq ymm16, ymm24, ymm16
vpxorq ymm2, ymm2, ymm2
vpmadd52luq ymm2, ymm15, ymm8
vpmadd52luq ymm2, ymm14, ymm9
vpmadd52luq ymm2, ymm13, ymm10
vpmadd52luq ymm2, ymm12, ymm11
vpmadd52huq ymm3, ymm15, ymm9
vpmadd52huq ymm3, ymm14, ymm10
vpmadd52huq ymm3, ymm13, ymm11
vpsllq ymm3, ymm3, 4
vpaddq ymm3, ymm2, ymm3
vpaddq ymm3, ymm3, ymm5
vpsubq ymm3, ymm3, ymm16
vpsraq ymm2, ymm7, 20
vpmadd52huq ymm2, ymm13, ymm8
vpmadd52huq ymm2, ymm12, ymm9
vmovdqa64 ymm1, ymm2
vpmadd52huq ymm1, ymm31, ymm18
vpmadd52huq ymm1, ymm27, ymm19
vmovdqu64 ymm0, ymmword ptr [r10+1280]
vpmadd52huq ymm0, ymm30, ymm20
vpmadd52huq ymm0, ymm29, ymm21
vpsubq ymm1, ymm1, ymm0
vpsllq ymm1, ymm1, 4
vmovdqu64 ymm0, ymmword ptr [r10+1568]
vpmadd52luq ymm0, ymm12, ymm8
vmovdqu64 ymmword ptr [rdi+20288], ymm16
vmovdqa64 ymm16, ymm0
vpmadd52luq ymm16, ymm31, ymm17
vpmadd52luq ymm16, ymm27, ymm18
vpmadd52luq ymm16, ymm25, ymm19
vmovdqa64 ymm25, ymm6
vpmadd52luq ymm25, ymm29, ymm20
vpsubq ymm25, ymm16, ymm25
vpaddq ymm25, ymm25, ymm1
vmovdqu64 ymm17, ymmword ptr [r10+1408]
vpmadd52huq ymm17, ymm28, ymm22
vpmadd52huq ymm17, ymm26, ymm23
vpsllq ymm17, ymm17, 4
vpmadd52luq ymm17, ymm28, ymm21
vpmadd52luq ymm17, ymm26, ymm22
vpmadd52luq ymm17, ymm30, ymm23
vpaddq ymm17, ymm25, ymm17
vpmadd52luq ymm0, ymm15, ymm9
vpmadd52luq ymm0, ymm14, ymm10
vpmadd52luq ymm0, ymm13, ymm11
vpmadd52huq ymm2, ymm15, ymm10
vpmadd52huq ymm2, ymm14, ymm11
vpsllq ymm16, ymm2, 4
vpaddq ymm16, ymm0, ymm16
vpaddq ymm16, ymm16, ymm4
vpsubq ymm16, ymm16, ymm17
vpsraq ymm2, ymm6, 20
vpmadd52huq ymm2, ymm14, ymm8
vpmadd52huq ymm2, ymm13, ymm9
vpmadd52huq ymm2, ymm12, ymm10
vmovdqa64 ymm1, ymm2
vpmadd52huq ymm1, ymm31, ymm19
vmovdqu64 ymm0, ymmword ptr [r10+1248]
vpmadd52huq ymm0, ymm26, ymm20
vpmadd52huq ymm0, ymm30, ymm21
vpmadd52huq ymm0, ymm29, ymm22
vpsubq ymm1, ymm1, ymm0
vpsllq ymm1, ymm1, 4
vmovdqa64 ymm0, ymm7
vpmadd52luq ymm0, ymm7, ymmword ptr [r10+1024]
vpmadd52luq ymm0, ymm13, ymm8
vpmadd52luq ymm0, ymm12, ymm9
vmovdqu64 ymmword ptr [rdi+20320], ymm16
vmovdqa64 ymm16, ymm0
vpmadd52luq ymm16, ymm31, ymm18
vpmadd52luq ymm16, ymm27, ymm19
vmovdqa64 ymm27, ymm5
vpmadd52luq ymm27, ymm30, ymm20
vpmadd52luq ymm27, ymm29, ymm21
vpsubq ymm27, ymm16, ymm27
vpaddq ymm27, ymm27, ymm1
vmovdqu64 ymm18, ymmword ptr [r10+1376]
vpmadd52huq ymm18, ymm28, ymm23
vpsllq ymm18, ymm18, 4
vpmadd52luq ymm18, ymm28, ymm22
vpmadd52luq ymm18, ymm26, ymm23
vpaddq ymm18, ymm27, ymm18
vpmadd52luq ymm0, ymm15, ymm10
vpmadd52luq ymm0, ymm14, ymm11
vpmadd52huq ymm2, ymm15, ymm11
vpsllq ymm16, ymm2, 4
vpaddq ymm16, ymm0, ymm16
vmovdqu64 ymm2, ymmword ptr [r10+1536]
vpaddq ymm2, ymm16, ymm2
vpaddq ymm16, ymm2, ymm24
vpsubq ymm16, ymm16, ymm18
vmovdqu64 ymm2, ymmword ptr [r10+1472]
vpmadd52huq ymm2, ymm15, ymm8
vpmadd52huq ymm2, ymm14, ymm9
vpmadd52huq ymm2, ymm13, ymm10
vpmadd52huq ymm2, ymm12, ymm11
vmovdqu64 ymm1, ymmword ptr [r10+1216]
vpmadd52huq ymm1, ymm28, ymm20
vpmadd52huq ymm1, ymm26, ymm21
vpmadd52huq ymm1, ymm30, ymm22
vpmadd52huq ymm1, ymm29, ymm23
vpsubq ymm1, ymm2, ymm1
vpsllq ymm1, ymm1, 4
vmovdqa64 ymm0, ymm6
vpmadd52luq ymm0, ymm6, ymmword ptr [r10+1024]
vpmadd52luq ymm0, ymm14, ymm8
vpmadd52luq ymm0, ymm13, ymm9
vpmadd52luq ymm0, ymm12, ymm10
vpsraq ymm14, ymm3, 32
vpsubq ymm13, ymm5, ymm7
vpaddq ymm14, ymm14, ymm13
vpsrlq ymm13, ymm14, 16
vpaddq ymm12, ymm1, ymm13
vpaddq ymm13, ymm25, ymm13
vmovdqa64 ymm10, ymm0
vpmadd52luq ymm10, ymm31, ymm19
vmovdqa64 ymm31, ymm4
vpmadd52luq ymm31, ymm26, ymm20
vpmadd52luq ymm31, ymm30, ymm21
vpmadd52luq ymm31, ymm29, ymm22
vpsubq ymm31, ymm10, ymm31
vpaddq ymm31, ymm31, ymm12
vmovdqa64 ymm30, ymm31
vpmadd52luq ymm30, ymm28, ymm23
vpmadd52luq ymm0, ymm15, ymm11
vpsllq ymm29, ymm2, 4
vpaddq ymm29, ymm0, ymm29
vpaddq ymm29, ymm29, ymm13
vpsubq ymm29, ymm29, ymm30
vpaddq ymm28, ymm17, ymm31
vmovdqu64 ymm26, ymmword ptr [rdi+20288]
vpaddq ymm26, ymm26, ymm27
vpsraq ymm23, ymm30, 32
vpsubq ymm23, ymm23, ymm31
vmovdqu64 ymm22, ymmword ptr [r10+1056]
vpandq ymm22, ymm30, ymm22
vmovdqu64 ymm30, ymmword ptr [r10+2432]
vpshufb ymm30, ymm23, ymm30
vpaddq ymm0, ymm22, ymm30
vpsraq ymm30, ymm18, 32
vpsubq ymm30, ymm30, ymm27
vmovdqu64 ymm22, ymmword ptr [r10+1056]
vpandq ymm22, ymm18, ymm22
vmovdqu64 ymm21, ymmword ptr [r10+2432]
vpshufb ymm21, ymm30, ymm21
vpaddq ymm22, ymm22, ymm21
vpsrlq ymm23, ymm23, 16
vpaddq ymm1, ymm22, ymm23
vpsraq ymm23, ymm28, 32
vpsubq ymm31, ymm31, ymm25
vpaddq ymm31, ymm23, ymm31
vmovdqu64 ymm23, ymmword ptr [r10+1056]
vpandq ymm23, ymm28, ymm23
vmovdqu64 ymm28, ymmword ptr [r10+2432]
vpshufb ymm28, ymm31, ymm28
vpaddq ymm28, ymm23, ymm28
vpsrlq ymm30, ymm30, 16
vpaddq ymm2, ymm28, ymm30
vpsraq ymm30, ymm26, 32
vpsubq ymm28, ymm27, ymm24
vpaddq ymm30, ymm30, ymm28
vmovdqu64 ymm28, ymmword ptr [r10+1056]
vpandq ymm28, ymm26, ymm28
vmovdqu64 ymm27, ymmword ptr [r10+2432]
vpshufb ymm27, ymm30, ymm27
vpaddq ymm28, ymm28, ymm27
vpsrlq ymm31, ymm31, 16
vpaddq ymm31, ymm28, ymm31
vpsraq ymm28, ymm29, 32
vpsubq ymm27, ymm25, ymm4
vpaddq ymm28, ymm28, ymm27
vmovdqu64 ymm27, ymmword ptr [r10+1056]
vpandq ymm27, ymm29, ymm27
vmovdqu64 ymm29, ymmword ptr [r10+2432]
vpshufb ymm29, ymm28, ymm29
vpaddq ymm29, ymm27, ymm29
vpsrlq ymm30, ymm30, 16
vpaddq ymm30, ymm29, ymm30
vpsraq ymm29, ymm16, 32
vpsubq ymm27, ymm24, ymm5
vpaddq ymm29, ymm29, ymm27
vmovdqu64 ymm27, ymmword ptr [r10+1056]
vpandq ymm27, ymm16, ymm27
vmovdqu64 ymm26, ymmword ptr [r10+2432]
vpshufb ymm26, ymm29, ymm26
vpaddq ymm27, ymm27, ymm26
vpsrlq ymm28, ymm28, 16
vpaddq ymm5, ymm27, ymm28
vmovdqu64 ymm28, ymmword ptr [rdi+20320]
vpsraq ymm27, ymm28, 32
vpsubq ymm26, ymm4, ymm6
vpaddq ymm27, ymm27, ymm26
vmovdqu64 ymm26, ymmword ptr [r10+1056]
vpandq ymm26, ymm28, ymm26
vmovdqu64 ymm28, ymmword ptr [r10+2432]
vpshufb ymm28, ymm27, ymm28
vpaddq ymm28, ymm26, ymm28
vpsrlq ymm29, ymm29, 16
vpaddq ymm6, ymm28, ymm29
vmovdqu64 ymm29, ymmword ptr [r10+1056]
vpandq ymm29, ymm3, ymm29
vmovdqu64 ymm28, ymmword ptr [r10+2432]
vpshufb ymm28, ymm14, ymm28
vpaddq ymm29, ymm29, ymm28
vpsrlq ymm28, ymm27, 16
vpaddq ymm7, ymm29, ymm28
vmovdqa64 ymm3, ymm31
vmovdqa64 ymm4, ymm30
ret
.p2align 6"#,
    )
}
