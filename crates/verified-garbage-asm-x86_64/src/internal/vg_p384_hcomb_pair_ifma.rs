#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_hcomb_pair_ifma() {
    core::arch::naked_asm!(
        r#"add rbx, 17
call {vg_p384_hcomb_sel_ifma}
mov QWORD PTR [rdi+8088], r9
mov r13, r12
vmovdqu64 zmm0, ZMMWORD PTR [rdi+3648]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+3680]
vmovdqu64 ZMMWORD PTR [rdi+7952], zmm0
vmovdqu64 ZMMWORD PTR [rdi+7984], zmm1
sub rbx, 16
call {vg_p384_hcomb_sel_ifma}
mov QWORD PTR [rdi+8056], r9
xchg r12, r13
sub rbx, 1
vmovdqu64 zmm30, ZMMWORD PTR [rdi+8048]
vbroadcasti64x4 zmm29, YMMWORD PTR [r10+136]
vpbroadcastq ymm0, QWORD PTR [rdi+3648]
vpbroadcastq ymm16, QWORD PTR [rdi+7952]
vinserti64x4 zmm0, zmm0, ymm16, 1
vpbroadcastq ymm17, QWORD PTR [rdi+3696]
vpbroadcastq ymm18, QWORD PTR [rdi+8000]
vinserti64x4 zmm17, zmm17, ymm18, 1
vpternlogq zmm0, zmm17, zmm29, 216
vpandq zmm0, zmm0, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm0, zmm0, zmm30
vpsubq zmm0, zmm0, zmm30
vmovdqu64 ZMMWORD PTR [rsp+8], zmm0
vpbroadcastq ymm1, QWORD PTR [rdi+3654]
vpbroadcastq ymm16, QWORD PTR [rdi+7958]
vinserti64x4 zmm1, zmm1, ymm16, 1
vpbroadcastq ymm17, QWORD PTR [rdi+3702]
vpbroadcastq ymm18, QWORD PTR [rdi+8006]
vinserti64x4 zmm17, zmm17, ymm18, 1
vpternlogq zmm1, zmm17, zmm29, 216
vpandq zmm1, zmm1, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm1, zmm1, zmm30
vpsubq zmm1, zmm1, zmm30
vmovdqu64 ZMMWORD PTR [rsp+72], zmm1
vpbroadcastq ymm2, QWORD PTR [rdi+3660]
vpbroadcastq ymm16, QWORD PTR [rdi+7964]
vinserti64x4 zmm2, zmm2, ymm16, 1
vpbroadcastq ymm17, QWORD PTR [rdi+3708]
vpbroadcastq ymm18, QWORD PTR [rdi+8012]
vinserti64x4 zmm17, zmm17, ymm18, 1
vpternlogq zmm2, zmm17, zmm29, 216
vpandq zmm2, zmm2, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm2, zmm2, zmm30
vpsubq zmm2, zmm2, zmm30
vmovdqu64 ZMMWORD PTR [rsp+136], zmm2
vpbroadcastq ymm3, QWORD PTR [rdi+3666]
vpbroadcastq ymm16, QWORD PTR [rdi+7970]
vinserti64x4 zmm3, zmm3, ymm16, 1
vpbroadcastq ymm17, QWORD PTR [rdi+3714]
vpbroadcastq ymm18, QWORD PTR [rdi+8018]
vinserti64x4 zmm17, zmm17, ymm18, 1
vpternlogq zmm3, zmm17, zmm29, 216
vpandq zmm3, zmm3, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm3, zmm3, zmm30
vpsubq zmm3, zmm3, zmm30
vmovdqu64 ZMMWORD PTR [rsp+200], zmm3
vpbroadcastq ymm4, QWORD PTR [rdi+3672]
vpbroadcastq ymm16, QWORD PTR [rdi+7976]
vinserti64x4 zmm4, zmm4, ymm16, 1
vpbroadcastq ymm17, QWORD PTR [rdi+3720]
vpbroadcastq ymm18, QWORD PTR [rdi+8024]
vinserti64x4 zmm17, zmm17, ymm18, 1
vpternlogq zmm4, zmm17, zmm29, 216
vpandq zmm4, zmm4, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm4, zmm4, zmm30
vpsubq zmm4, zmm4, zmm30
vmovdqu64 ZMMWORD PTR [rsp+264], zmm4
vpbroadcastq ymm5, QWORD PTR [rdi+3678]
vpbroadcastq ymm16, QWORD PTR [rdi+7982]
vinserti64x4 zmm5, zmm5, ymm16, 1
vpbroadcastq ymm17, QWORD PTR [rdi+3726]
vpbroadcastq ymm18, QWORD PTR [rdi+8030]
vinserti64x4 zmm17, zmm17, ymm18, 1
vpternlogq zmm5, zmm17, zmm29, 216
vpandq zmm5, zmm5, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm5, zmm5, zmm30
vpsubq zmm5, zmm5, zmm30
vmovdqu64 ZMMWORD PTR [rsp+328], zmm5
vpbroadcastq ymm6, QWORD PTR [rdi+3684]
vpbroadcastq ymm16, QWORD PTR [rdi+7988]
vinserti64x4 zmm6, zmm6, ymm16, 1
vpbroadcastq ymm17, QWORD PTR [rdi+3732]
vpbroadcastq ymm18, QWORD PTR [rdi+8036]
vinserti64x4 zmm17, zmm17, ymm18, 1
vpternlogq zmm6, zmm17, zmm29, 216
vpandq zmm6, zmm6, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm6, zmm6, zmm30
vpsubq zmm6, zmm6, zmm30
vmovdqu64 ZMMWORD PTR [rsp+392], zmm6
vpbroadcastq ymm7, QWORD PTR [rdi+3688]
vpbroadcastq ymm16, QWORD PTR [rdi+7992]
vinserti64x4 zmm7, zmm7, ymm16, 1
vpbroadcastq ymm17, QWORD PTR [rdi+3736]
vpbroadcastq ymm18, QWORD PTR [rdi+8040]
vinserti64x4 zmm17, zmm17, ymm18, 1
vpternlogq zmm7, zmm17, zmm29, 216
vpsrlq zmm7, zmm7, 16
vpxorq zmm7, zmm7, zmm30
vpsubq zmm7, zmm7, zmm30
vmovdqu64 ZMMWORD PTR [rsp+456], zmm7
ret
.p2align 6"#,
        vg_p384_hcomb_sel_ifma = sym crate::ec_p384::vg_p384_hcomb_sel_ifma::vg_p384_hcomb_sel_ifma,
    )
}
