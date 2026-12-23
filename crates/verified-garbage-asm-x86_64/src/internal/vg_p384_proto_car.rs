#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_proto_car() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm31, ymmword ptr [r10+2304]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, ymmword ptr [r10+2336]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, ymmword ptr [r10+2368]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, ymmword ptr [r10+2336]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, ymmword ptr [r10+2336]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, ymmword ptr [r10+2336]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, ymmword ptr [r10+2336]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, ymmword ptr [r10+2336]
vpaddq ymm24, ymm7, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, ymmword ptr [r10+2400]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm0, ymmword ptr [r10+2400]
vpandq ymm0, ymm31, ymm0
vmovdqu64 ymm24, ymmword ptr [r10+2400]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, ymmword ptr [r10+2400]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, ymmword ptr [r10+2400]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, ymmword ptr [r10+2400]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, ymmword ptr [r10+2400]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, ymmword ptr [r10+2400]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm1, ymm24, ymm31
vpaddq ymm2, ymm23, ymm30
vpaddq ymm3, ymm22, ymm29
vpaddq ymm4, ymm20, ymm28
vpaddq ymm5, ymm19, ymm27
vpaddq ymm6, ymm18, ymm26
vpaddq ymm7, ymm21, ymm25
ret
.p2align 6"#,
    )
}
