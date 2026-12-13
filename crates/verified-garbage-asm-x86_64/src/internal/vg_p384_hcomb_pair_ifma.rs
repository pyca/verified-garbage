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
mov eax, 240
kmovw k6, eax
mov eax, 34
kmovw k7, eax
vmovdqu64 zmm30, ZMMWORD PTR [rdi+8048]
vpbroadcastq zmm0, QWORD PTR [rdi+3648]
vpbroadcastq zmm0{{k6}}, QWORD PTR [rdi+7952]
vpbroadcastq zmm16, QWORD PTR [rdi+3696]
vpbroadcastq zmm16{{k6}}, QWORD PTR [rdi+8000]
vpblendmq zmm0{{k7}}, zmm0, zmm16
vpandq zmm0, zmm0, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm0, zmm0, zmm30
vpsubq zmm0, zmm0, zmm30
vmovdqu64 ZMMWORD PTR [rsp+8], zmm0
vpbroadcastq zmm1, QWORD PTR [rdi+3654]
vpbroadcastq zmm1{{k6}}, QWORD PTR [rdi+7958]
vpbroadcastq zmm16, QWORD PTR [rdi+3702]
vpbroadcastq zmm16{{k6}}, QWORD PTR [rdi+8006]
vpblendmq zmm1{{k7}}, zmm1, zmm16
vpandq zmm1, zmm1, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm1, zmm1, zmm30
vpsubq zmm1, zmm1, zmm30
vmovdqu64 ZMMWORD PTR [rsp+72], zmm1
vpbroadcastq zmm2, QWORD PTR [rdi+3660]
vpbroadcastq zmm2{{k6}}, QWORD PTR [rdi+7964]
vpbroadcastq zmm16, QWORD PTR [rdi+3708]
vpbroadcastq zmm16{{k6}}, QWORD PTR [rdi+8012]
vpblendmq zmm2{{k7}}, zmm2, zmm16
vpandq zmm2, zmm2, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm2, zmm2, zmm30
vpsubq zmm2, zmm2, zmm30
vmovdqu64 ZMMWORD PTR [rsp+136], zmm2
vpbroadcastq zmm3, QWORD PTR [rdi+3666]
vpbroadcastq zmm3{{k6}}, QWORD PTR [rdi+7970]
vpbroadcastq zmm16, QWORD PTR [rdi+3714]
vpbroadcastq zmm16{{k6}}, QWORD PTR [rdi+8018]
vpblendmq zmm3{{k7}}, zmm3, zmm16
vpandq zmm3, zmm3, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm3, zmm3, zmm30
vpsubq zmm3, zmm3, zmm30
vmovdqu64 ZMMWORD PTR [rsp+200], zmm3
vpbroadcastq zmm4, QWORD PTR [rdi+3672]
vpbroadcastq zmm4{{k6}}, QWORD PTR [rdi+7976]
vpbroadcastq zmm16, QWORD PTR [rdi+3720]
vpbroadcastq zmm16{{k6}}, QWORD PTR [rdi+8024]
vpblendmq zmm4{{k7}}, zmm4, zmm16
vpandq zmm4, zmm4, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm4, zmm4, zmm30
vpsubq zmm4, zmm4, zmm30
vmovdqu64 ZMMWORD PTR [rsp+264], zmm4
vpbroadcastq zmm5, QWORD PTR [rdi+3678]
vpbroadcastq zmm5{{k6}}, QWORD PTR [rdi+7982]
vpbroadcastq zmm16, QWORD PTR [rdi+3726]
vpbroadcastq zmm16{{k6}}, QWORD PTR [rdi+8030]
vpblendmq zmm5{{k7}}, zmm5, zmm16
vpandq zmm5, zmm5, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm5, zmm5, zmm30
vpsubq zmm5, zmm5, zmm30
vmovdqu64 ZMMWORD PTR [rsp+328], zmm5
vpbroadcastq zmm6, QWORD PTR [rdi+3684]
vpbroadcastq zmm6{{k6}}, QWORD PTR [rdi+7988]
vpbroadcastq zmm16, QWORD PTR [rdi+3732]
vpbroadcastq zmm16{{k6}}, QWORD PTR [rdi+8036]
vpblendmq zmm6{{k7}}, zmm6, zmm16
vpandq zmm6, zmm6, QWORD PTR [r10+96]{{1to8}}
vpxorq zmm6, zmm6, zmm30
vpsubq zmm6, zmm6, zmm30
vmovdqu64 ZMMWORD PTR [rsp+392], zmm6
vpbroadcastq zmm7, QWORD PTR [rdi+3688]
vpbroadcastq zmm7{{k6}}, QWORD PTR [rdi+7992]
vpbroadcastq zmm16, QWORD PTR [rdi+3736]
vpbroadcastq zmm16{{k6}}, QWORD PTR [rdi+8040]
vpblendmq zmm7{{k7}}, zmm7, zmm16
vpsrlq zmm7, zmm7, 16
vpxorq zmm7, zmm7, zmm30
vpsubq zmm7, zmm7, zmm30
vmovdqu64 ZMMWORD PTR [rsp+456], zmm7
ret
.p2align 6"#,
        vg_p384_hcomb_sel_ifma = sym crate::ec_p384::vg_p384_hcomb_sel_ifma::vg_p384_hcomb_sel_ifma,
    )
}
