#![allow(dead_code)]
#[allow(clippy::unreadable_literal)]
pub(crate) static VG_P384_ECDH_IFMA: [u64; 204] = [21474770420889, 21474770420889, 21474770420889, 21474770420889, 15045402493565, 15045402493565, 15045402493565, 15045402493565, 13086696144269, 13086696144269, 13086696144269, 13086696144269, 21805481853209, 21805481853209, 21805481853209, 21805481853209, 22011640283685, 22011640283685, 22011640283685, 22011640283685, 30532855398847, 30532855398847, 30532855398847, 30532855398847, 13198367392419, 13198367392419, 13198367392419, 13198367392419, 56589733177851924, 56589733177851924, 56589733177851924, 56589733177851924, 42236030053515280, 42236030053515280, 42236030053515280, 42236030053515280, 76005884188098528, 76005884188098528, 76005884188098528, 76005884188098528, 61651957726576614, 61651957726576614, 61651957726576614, 61651957726576614, 94870330010501079, 94870330010501079, 94870330010501079, 94870330010501079, 75730104608620512, 75730104608620512, 75730104608620512, 75730104608620512, 104163402288463872, 104163402288463872, 104163402288463872, 104163402288463872, 80238102282502144, 80238102282502144, 80238102282502144, 80238102282502144, 21865611658278, 21865611658278, 21865611658278, 21865611658278, 13692489367708, 13692489367708, 13692489367708, 13692489367708, 13176892030050, 13176892030050, 13176892030050, 13176892030050, 21947215773754, 21947215773754, 21947215773754, 21947215773754, 22003050348679, 22003050348679, 22003050348679, 22003050348679, 30678884286573, 30678884286573, 30678884286573, 30678884286573, 13164007653551, 13164007653551, 13164007653551, 13164007653551, 15212860061777930, 15212860061777930, 15212860061777930, 15212860061777930, 10991147996676104, 10991147996676104, 10991147996676104, 10991147996676104, 20556164181196784, 20556164181196784, 20556164181196784, 20556164181196784, 16334383396945907, 16334383396945907, 16334383396945907, 16334383396945907, 25627434200072172, 25627434200072172, 25627434200072172, 25627434200072172, 19997956140695536, 19997956140695536, 19997956140695536, 19997956140695536, 28165107036979200, 28165107036979200, 28165107036979200, 28165107036979200, 21128254094049280, 21128254094049280, 21128254094049280, 21128254094049280, 32567663272289, 32567663272289, 32567663272289, 32567663272289, 60742648727681, 60742648727681, 60742648727681, 60742648727681, 4294967296, 4294967296, 4294967296, 4294967296, 4294967295, 4294967295, 4294967295, 4294967295, 9259401935541272704, 9259410765994033280, 9259401935541272704, 9259410765994033280, 0, 0, 0, 0, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 0, 0, 0, 18446744073709551615, 18446744073709551615, 0, 0, 18446744073709551615, 0, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 0, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 0, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615, 18446744073709551615];

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_mulni_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm31, YMMWORD PTR [r10]
vpmadd52huq ymm31, ymm0, ymm8
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpmadd52huq ymm30, ymm1, ymm8
vpmadd52huq ymm30, ymm0, ymm9
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpmadd52huq ymm29, ymm2, ymm8
vpmadd52huq ymm29, ymm1, ymm9
vpmadd52huq ymm29, ymm0, ymm10
vmovdqu64 ymm28, YMMWORD PTR [r10+96]
vpmadd52huq ymm28, ymm3, ymm8
vpmadd52huq ymm28, ymm2, ymm9
vpmadd52huq ymm28, ymm1, ymm10
vpmadd52huq ymm28, ymm0, ymm11
vmovdqu64 ymm27, YMMWORD PTR [r10+128]
vpmadd52huq ymm27, ymm4, ymm8
vpmadd52huq ymm27, ymm3, ymm9
vpmadd52huq ymm27, ymm2, ymm10
vpmadd52huq ymm27, ymm1, ymm11
vpmadd52huq ymm27, ymm0, ymm12
vmovdqu64 ymm26, YMMWORD PTR [r10+160]
vpmadd52huq ymm26, ymm5, ymm8
vpmadd52huq ymm26, ymm4, ymm9
vpmadd52huq ymm26, ymm3, ymm10
vpmadd52huq ymm26, ymm2, ymm11
vpmadd52huq ymm26, ymm1, ymm12
vpmadd52huq ymm26, ymm0, ymm13
vmovdqu64 ymm25, YMMWORD PTR [r10+192]
vpmadd52huq ymm25, ymm6, ymm8
vpmadd52huq ymm25, ymm5, ymm9
vpmadd52huq ymm25, ymm4, ymm10
vpmadd52huq ymm25, ymm3, ymm11
vpmadd52huq ymm25, ymm2, ymm12
vpmadd52huq ymm25, ymm1, ymm13
vpmadd52huq ymm25, ymm0, ymm14
vmovdqu64 ymm24, YMMWORD PTR [r10+224]
vpmadd52huq ymm24, ymm7, ymm8
vpmadd52huq ymm24, ymm6, ymm9
vpmadd52huq ymm24, ymm5, ymm10
vpmadd52huq ymm24, ymm4, ymm11
vpmadd52huq ymm24, ymm3, ymm12
vpmadd52huq ymm24, ymm2, ymm13
vpmadd52huq ymm24, ymm1, ymm14
vpmadd52huq ymm24, ymm0, ymm15
vmovdqu64 ymm23, YMMWORD PTR [r10+256]
vpmadd52huq ymm23, ymm7, ymm9
vpmadd52huq ymm23, ymm6, ymm10
vpmadd52huq ymm23, ymm5, ymm11
vpmadd52huq ymm23, ymm4, ymm12
vpmadd52huq ymm23, ymm3, ymm13
vpmadd52huq ymm23, ymm2, ymm14
vpmadd52huq ymm23, ymm1, ymm15
vpxorq ymm22, ymm22, ymm22
vpmadd52huq ymm22, ymm7, ymm10
vpmadd52huq ymm22, ymm6, ymm11
vpmadd52huq ymm22, ymm5, ymm12
vpmadd52huq ymm22, ymm4, ymm13
vpmadd52huq ymm22, ymm3, ymm14
vpmadd52huq ymm22, ymm2, ymm15
vmovdqu64 ymm21, YMMWORD PTR [r10+288]
vpsubq ymm22, ymm22, ymm21
vpxorq ymm21, ymm21, ymm21
vpmadd52huq ymm21, ymm7, ymm11
vpmadd52huq ymm21, ymm6, ymm12
vpmadd52huq ymm21, ymm5, ymm13
vpmadd52huq ymm21, ymm4, ymm14
vpmadd52huq ymm21, ymm3, ymm15
vmovdqu64 ymm20, YMMWORD PTR [r10+320]
vpsubq ymm21, ymm21, ymm20
vpxorq ymm20, ymm20, ymm20
vpmadd52huq ymm20, ymm7, ymm12
vpmadd52huq ymm20, ymm6, ymm13
vpmadd52huq ymm20, ymm5, ymm14
vpmadd52huq ymm20, ymm4, ymm15
vmovdqu64 ymm19, YMMWORD PTR [r10+352]
vpsubq ymm20, ymm20, ymm19
vpxorq ymm19, ymm19, ymm19
vpmadd52huq ymm19, ymm7, ymm13
vpmadd52huq ymm19, ymm6, ymm14
vpmadd52huq ymm19, ymm5, ymm15
vmovdqu64 ymm18, YMMWORD PTR [r10+384]
vpsubq ymm19, ymm19, ymm18
vpxorq ymm18, ymm18, ymm18
vpmadd52huq ymm18, ymm7, ymm14
vpmadd52huq ymm18, ymm6, ymm15
vmovdqu64 ymm17, YMMWORD PTR [r10+416]
vpsubq ymm18, ymm18, ymm17
vpxorq ymm17, ymm17, ymm17
vpmadd52huq ymm17, ymm7, ymm15
vmovdqu64 ymm16, YMMWORD PTR [r10+448]
vpsubq ymm17, ymm17, ymm16
vmovdqu64 ymm16, YMMWORD PTR [r10+960]
vpmadd52luq ymm16, ymm0, ymm8
vmovdqu64 YMMWORD PTR [rdi+3264], ymm16
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm1, ymm8
vpmadd52luq ymm16, ymm0, ymm9
vpsllq ymm31, ymm31, 4
vpaddq ymm31, ymm16, ymm31
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm2, ymm8
vpmadd52luq ymm16, ymm1, ymm9
vpmadd52luq ymm16, ymm0, ymm10
vpsllq ymm30, ymm30, 4
vpaddq ymm30, ymm16, ymm30
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm3, ymm8
vpmadd52luq ymm16, ymm2, ymm9
vpmadd52luq ymm16, ymm1, ymm10
vpmadd52luq ymm16, ymm0, ymm11
vpsllq ymm29, ymm29, 4
vpaddq ymm29, ymm16, ymm29
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm4, ymm8
vpmadd52luq ymm16, ymm3, ymm9
vpmadd52luq ymm16, ymm2, ymm10
vpmadd52luq ymm16, ymm1, ymm11
vpmadd52luq ymm16, ymm0, ymm12
vpsllq ymm28, ymm28, 4
vpaddq ymm28, ymm16, ymm28
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm5, ymm8
vpmadd52luq ymm16, ymm4, ymm9
vpmadd52luq ymm16, ymm3, ymm10
vpmadd52luq ymm16, ymm2, ymm11
vpmadd52luq ymm16, ymm1, ymm12
vpmadd52luq ymm16, ymm0, ymm13
vpsllq ymm27, ymm27, 4
vpaddq ymm27, ymm16, ymm27
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm6, ymm8
vpmadd52luq ymm16, ymm5, ymm9
vpmadd52luq ymm16, ymm4, ymm10
vpmadd52luq ymm16, ymm3, ymm11
vpmadd52luq ymm16, ymm2, ymm12
vpmadd52luq ymm16, ymm1, ymm13
vpmadd52luq ymm16, ymm0, ymm14
vpsllq ymm26, ymm26, 4
vpaddq ymm26, ymm16, ymm26
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm8
vpmadd52luq ymm16, ymm6, ymm9
vpmadd52luq ymm16, ymm5, ymm10
vpmadd52luq ymm16, ymm4, ymm11
vpmadd52luq ymm16, ymm3, ymm12
vpmadd52luq ymm16, ymm2, ymm13
vpmadd52luq ymm16, ymm1, ymm14
vpmadd52luq ymm16, ymm0, ymm15
vpsllq ymm25, ymm25, 4
vpaddq ymm25, ymm16, ymm25
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm9
vpmadd52luq ymm16, ymm6, ymm10
vpmadd52luq ymm16, ymm5, ymm11
vpmadd52luq ymm16, ymm4, ymm12
vpmadd52luq ymm16, ymm3, ymm13
vpmadd52luq ymm16, ymm2, ymm14
vpmadd52luq ymm16, ymm1, ymm15
vpsllq ymm24, ymm24, 4
vpaddq ymm24, ymm16, ymm24
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm10
vpmadd52luq ymm16, ymm6, ymm11
vpmadd52luq ymm16, ymm5, ymm12
vpmadd52luq ymm16, ymm4, ymm13
vpmadd52luq ymm16, ymm3, ymm14
vpmadd52luq ymm16, ymm2, ymm15
vpsllq ymm23, ymm23, 4
vpaddq ymm23, ymm16, ymm23
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm11
vpmadd52luq ymm16, ymm6, ymm12
vpmadd52luq ymm16, ymm5, ymm13
vpmadd52luq ymm16, ymm4, ymm14
vpmadd52luq ymm16, ymm3, ymm15
vpsllq ymm22, ymm22, 4
vpaddq ymm22, ymm16, ymm22
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm12
vpmadd52luq ymm16, ymm6, ymm13
vpmadd52luq ymm16, ymm5, ymm14
vpmadd52luq ymm16, ymm4, ymm15
vpsllq ymm21, ymm21, 4
vpaddq ymm21, ymm16, ymm21
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm13
vpmadd52luq ymm16, ymm6, ymm14
vpmadd52luq ymm16, ymm5, ymm15
vpsllq ymm20, ymm20, 4
vpaddq ymm20, ymm16, ymm20
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm14
vpmadd52luq ymm16, ymm6, ymm15
vpsllq ymm19, ymm19, 4
vpaddq ymm19, ymm16, ymm19
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm15
vpsllq ymm18, ymm18, 4
vpaddq ymm18, ymm16, ymm18
vpsllq ymm17, ymm17, 4
vpmadd52luq ymm24, ymm18, YMMWORD PTR [r10+1024]
vpaddq ymm24, ymm24, ymm18
vpmadd52luq ymm23, ymm17, YMMWORD PTR [r10+1024]
vpaddq ymm23, ymm23, ymm17
vpsraq ymm16, ymm18, 20
vpsllq ymm16, ymm16, 4
vpaddq ymm23, ymm23, ymm16
vpsraq ymm16, ymm17, 20
vpsllq ymm16, ymm16, 4
vpaddq ymm22, ymm22, ymm16
vpaddq ymm25, ymm25, ymm17
vpaddq ymm25, ymm25, ymm19
vpsraq ymm16, ymm25, 32
vpsubq ymm17, ymm19, ymm17
vpaddq ymm17, ymm16, ymm17
vpsrlq ymm16, ymm17, 16
vpaddq ymm24, ymm24, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+3264]
vpaddq ymm16, ymm16, ymm24
vpsraq ymm15, ymm16, 32
vpsubq ymm15, ymm15, ymm24
vpaddq ymm31, ymm31, ymm23
vpsraq ymm14, ymm31, 32
vpsubq ymm14, ymm14, ymm23
vpaddq ymm30, ymm30, ymm22
vpaddq ymm30, ymm30, ymm24
vpsraq ymm13, ymm30, 32
vpsubq ymm24, ymm24, ymm22
vpaddq ymm24, ymm13, ymm24
vpaddq ymm29, ymm29, ymm21
vpaddq ymm29, ymm29, ymm23
vpsraq ymm13, ymm29, 32
vpsubq ymm23, ymm23, ymm21
vpaddq ymm23, ymm13, ymm23
vpaddq ymm28, ymm28, ymm20
vpaddq ymm28, ymm28, ymm22
vpsraq ymm13, ymm28, 32
vpsubq ymm22, ymm22, ymm20
vpaddq ymm22, ymm13, ymm22
vpaddq ymm27, ymm27, ymm19
vpaddq ymm27, ymm27, ymm21
vpsraq ymm13, ymm27, 32
vpsubq ymm21, ymm21, ymm19
vpaddq ymm21, ymm13, ymm21
vpaddq ymm26, ymm26, ymm18
vpaddq ymm26, ymm26, ymm20
vpsraq ymm19, ymm26, 32
vpsubq ymm20, ymm20, ymm18
vpaddq ymm20, ymm19, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
vpandq ymm19, ymm16, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+1088]
vpshufb ymm18, ymm15, ymm18
vpaddq ymm0, ymm19, ymm18
vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
vpandq ymm19, ymm31, ymm19
vmovdqu64 ymm31, YMMWORD PTR [r10+1088]
vpshufb ymm31, ymm14, ymm31
vpaddq ymm31, ymm19, ymm31
vpsrlq ymm19, ymm15, 16
vpaddq ymm1, ymm31, ymm19
vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
vpandq ymm31, ymm30, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
vpshufb ymm30, ymm24, ymm30
vpaddq ymm31, ymm31, ymm30
vpsrlq ymm30, ymm14, 16
vpaddq ymm2, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
vpandq ymm31, ymm29, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
vpshufb ymm30, ymm23, ymm30
vpaddq ymm31, ymm31, ymm30
vpsrlq ymm30, ymm24, 16
vpaddq ymm3, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
vpandq ymm31, ymm28, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
vpshufb ymm30, ymm22, ymm30
vpaddq ymm31, ymm31, ymm30
vpsrlq ymm30, ymm23, 16
vpaddq ymm4, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
vpandq ymm31, ymm27, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
vpshufb ymm30, ymm21, ymm30
vpaddq ymm31, ymm31, ymm30
vpsrlq ymm30, ymm22, 16
vpaddq ymm5, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
vpandq ymm31, ymm26, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
vpshufb ymm30, ymm20, ymm30
vpaddq ymm31, ymm31, ymm30
vpsrlq ymm30, ymm21, 16
vpaddq ymm6, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+1056]
vpandq ymm31, ymm25, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+1088]
vpshufb ymm30, ymm17, ymm30
vpaddq ymm31, ymm31, ymm30
vpsrlq ymm30, ymm20, 16
vpaddq ymm7, ymm31, ymm30
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_plane_dbl_ifma() {
    core::arch::naked_asm!(
        r#"mov eax, 5
kmovw k6, eax
vmovdqu64 YMMWORD PTR [rdi+896], ymm0
vpermq ymm16, ymm0, 179
vpsubq ymm16 {{k6}}, ymm16, QWORD PTR [rdi+896]{{1to4}}
vpsubq ymm16 {{k2}}, ymm16, QWORD PTR [rdi+912]{{1to4}}
vmovdqu64 ymm19, YMMWORD PTR [rdi+640]
vpaddq ymm0, ymm16, ymm19
vpermq ymm8, ymm0, 224
vmovdqu64 YMMWORD PTR [rdi+928], ymm1
vpermq ymm16, ymm1, 179
vpsubq ymm16 {{k6}}, ymm16, QWORD PTR [rdi+928]{{1to4}}
vpsubq ymm16 {{k2}}, ymm16, QWORD PTR [rdi+944]{{1to4}}
vmovdqu64 ymm19, YMMWORD PTR [rdi+672]
vpaddq ymm1, ymm16, ymm19
vpermq ymm9, ymm1, 224
vmovdqu64 YMMWORD PTR [rdi+960], ymm2
vpermq ymm16, ymm2, 179
vpsubq ymm16 {{k6}}, ymm16, QWORD PTR [rdi+960]{{1to4}}
vpsubq ymm16 {{k2}}, ymm16, QWORD PTR [rdi+976]{{1to4}}
vmovdqu64 ymm19, YMMWORD PTR [rdi+704]
vpaddq ymm2, ymm16, ymm19
vpermq ymm10, ymm2, 224
vmovdqu64 YMMWORD PTR [rdi+992], ymm3
vpermq ymm16, ymm3, 179
vpsubq ymm16 {{k6}}, ymm16, QWORD PTR [rdi+992]{{1to4}}
vpsubq ymm16 {{k2}}, ymm16, QWORD PTR [rdi+1008]{{1to4}}
vmovdqu64 ymm19, YMMWORD PTR [rdi+736]
vpaddq ymm3, ymm16, ymm19
vpermq ymm11, ymm3, 224
vmovdqu64 YMMWORD PTR [rdi+1024], ymm4
vpermq ymm16, ymm4, 179
vpsubq ymm16 {{k6}}, ymm16, QWORD PTR [rdi+1024]{{1to4}}
vpsubq ymm16 {{k2}}, ymm16, QWORD PTR [rdi+1040]{{1to4}}
vmovdqu64 ymm19, YMMWORD PTR [rdi+768]
vpaddq ymm4, ymm16, ymm19
vpermq ymm12, ymm4, 224
vmovdqu64 YMMWORD PTR [rdi+1056], ymm5
vpermq ymm16, ymm5, 179
vpsubq ymm16 {{k6}}, ymm16, QWORD PTR [rdi+1056]{{1to4}}
vpsubq ymm16 {{k2}}, ymm16, QWORD PTR [rdi+1072]{{1to4}}
vmovdqu64 ymm19, YMMWORD PTR [rdi+800]
vpaddq ymm5, ymm16, ymm19
vpermq ymm13, ymm5, 224
vmovdqu64 YMMWORD PTR [rdi+1088], ymm6
vpermq ymm16, ymm6, 179
vpsubq ymm16 {{k6}}, ymm16, QWORD PTR [rdi+1088]{{1to4}}
vpsubq ymm16 {{k2}}, ymm16, QWORD PTR [rdi+1104]{{1to4}}
vmovdqu64 ymm19, YMMWORD PTR [rdi+832]
vpaddq ymm6, ymm16, ymm19
vpermq ymm14, ymm6, 224
vmovdqu64 YMMWORD PTR [rdi+1120], ymm7
vpermq ymm16, ymm7, 179
vpsubq ymm16 {{k6}}, ymm16, QWORD PTR [rdi+1120]{{1to4}}
vpsubq ymm16 {{k2}}, ymm16, QWORD PTR [rdi+1136]{{1to4}}
vmovdqu64 ymm19, YMMWORD PTR [rdi+864]
vpaddq ymm7, ymm16, ymm19
vpermq ymm15, ymm7, 224
call {vg_p384_mulni_ifma}
vmovdqu64 ymm28, YMMWORD PTR [r10+1280]
vmovdqu64 ymm29, YMMWORD PTR [r10+1152]
vmovdqu64 ymm30, YMMWORD PTR [r10+1248]
vmovdqu64 ymm31, YMMWORD PTR [r10+1184]
vpermq ymm16, ymm0, 85
vpermq ymm17, ymm0, 170
vpsubq ymm17, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm17, ymm18
vpternlogq ymm0, ymm8, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+896]
vpternlogq ymm0, ymm19, ymm31, 216
vpternlogq ymm8, ymm16, ymm29, 216
vpermq ymm16, ymm1, 85
vpermq ymm17, ymm1, 170
vpsubq ymm17, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpaddq ymm9, ymm17, ymm18
vpternlogq ymm1, ymm9, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+928]
vpternlogq ymm1, ymm19, ymm31, 216
vpternlogq ymm9, ymm16, ymm29, 216
vpermq ymm16, ymm2, 85
vpermq ymm17, ymm2, 170
vpsubq ymm17, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpaddq ymm10, ymm17, ymm18
vpternlogq ymm2, ymm10, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+960]
vpternlogq ymm2, ymm19, ymm31, 216
vpternlogq ymm10, ymm16, ymm29, 216
vpermq ymm16, ymm3, 85
vpermq ymm17, ymm3, 170
vpsubq ymm17, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpaddq ymm11, ymm17, ymm18
vpternlogq ymm3, ymm11, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+992]
vpternlogq ymm3, ymm19, ymm31, 216
vpternlogq ymm11, ymm16, ymm29, 216
vpermq ymm16, ymm4, 85
vpermq ymm17, ymm4, 170
vpsubq ymm17, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpaddq ymm12, ymm17, ymm18
vpternlogq ymm4, ymm12, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+1024]
vpternlogq ymm4, ymm19, ymm31, 216
vpternlogq ymm12, ymm16, ymm29, 216
vpermq ymm16, ymm5, 85
vpermq ymm17, ymm5, 170
vpsubq ymm17, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpaddq ymm13, ymm17, ymm18
vpternlogq ymm5, ymm13, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+1056]
vpternlogq ymm5, ymm19, ymm31, 216
vpternlogq ymm13, ymm16, ymm29, 216
vpermq ymm16, ymm6, 85
vpermq ymm17, ymm6, 170
vpsubq ymm17, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpaddq ymm14, ymm17, ymm18
vpternlogq ymm6, ymm14, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+1088]
vpternlogq ymm6, ymm19, ymm31, 216
vpternlogq ymm14, ymm16, ymm29, 216
vpermq ymm16, ymm7, 85
vpermq ymm17, ymm7, 170
vpsubq ymm17, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpaddq ymm15, ymm17, ymm18
vpternlogq ymm7, ymm15, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+1120]
vpternlogq ymm7, ymm19, ymm31, 216
vpternlogq ymm15, ymm16, ymm29, 216
call {vg_p384_mulni_ifma}
ret"#,
        vg_p384_mulni_ifma = sym self::vg_p384_mulni_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_mulmm_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r9]
vmovdqu64 ymm9, YMMWORD PTR [r9+32]
vmovdqu64 ymm10, YMMWORD PTR [r9+64]
vmovdqu64 ymm11, YMMWORD PTR [r9+96]
vmovdqu64 ymm12, YMMWORD PTR [r9+128]
vmovdqu64 ymm13, YMMWORD PTR [r9+160]
vmovdqu64 ymm14, YMMWORD PTR [r9+192]
vmovdqu64 ymm15, YMMWORD PTR [r9+224]
call {vg_p384_mulni_ifma}
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
ret"#,
        vg_p384_mulni_ifma = sym self::vg_p384_mulni_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_sqrmm_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
call {vg_p384_sqrni_ifma}
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
ret"#,
        vg_p384_sqrni_ifma = sym self::vg_p384_sqrni_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_sqrni_ifma() {
    core::arch::naked_asm!(
        r#"vpaddq ymm31, ymm0, ymm0
vpaddq ymm30, ymm1, ymm1
vpaddq ymm29, ymm2, ymm2
vpaddq ymm28, ymm3, ymm3
vpaddq ymm27, ymm4, ymm4
vpaddq ymm26, ymm5, ymm5
vpaddq ymm25, ymm6, ymm6
vmovdqu64 ymm24, YMMWORD PTR [r10+480]
vpmadd52huq ymm24, ymm0, ymm0
vmovdqu64 ymm23, YMMWORD PTR [r10+512]
vpmadd52huq ymm23, ymm31, ymm1
vmovdqu64 ymm22, YMMWORD PTR [r10+544]
vpmadd52huq ymm22, ymm1, ymm1
vpmadd52huq ymm22, ymm31, ymm2
vmovdqu64 ymm21, YMMWORD PTR [r10+576]
vpmadd52huq ymm21, ymm30, ymm2
vpmadd52huq ymm21, ymm31, ymm3
vmovdqu64 ymm20, YMMWORD PTR [r10+608]
vpmadd52huq ymm20, ymm2, ymm2
vpmadd52huq ymm20, ymm30, ymm3
vpmadd52huq ymm20, ymm31, ymm4
vmovdqu64 ymm19, YMMWORD PTR [r10+640]
vpmadd52huq ymm19, ymm29, ymm3
vpmadd52huq ymm19, ymm30, ymm4
vpmadd52huq ymm19, ymm31, ymm5
vmovdqu64 ymm18, YMMWORD PTR [r10+672]
vpmadd52huq ymm18, ymm3, ymm3
vpmadd52huq ymm18, ymm29, ymm4
vpmadd52huq ymm18, ymm30, ymm5
vpmadd52huq ymm18, ymm31, ymm6
vmovdqu64 ymm17, YMMWORD PTR [r10+704]
vpmadd52huq ymm17, ymm28, ymm4
vpmadd52huq ymm17, ymm29, ymm5
vpmadd52huq ymm17, ymm30, ymm6
vpmadd52huq ymm17, ymm31, ymm7
vmovdqu64 ymm16, YMMWORD PTR [r10+736]
vpmadd52huq ymm16, ymm4, ymm4
vpmadd52huq ymm16, ymm28, ymm5
vpmadd52huq ymm16, ymm29, ymm6
vpmadd52huq ymm16, ymm30, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm15, ymm27, ymm5
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm15, ymm29, ymm7
vmovdqu64 ymm14, YMMWORD PTR [r10+768]
vpsubq ymm15, ymm15, ymm14
vpxorq ymm14, ymm14, ymm14
vpmadd52huq ymm14, ymm5, ymm5
vpmadd52huq ymm14, ymm27, ymm6
vpmadd52huq ymm14, ymm28, ymm7
vmovdqu64 ymm13, YMMWORD PTR [r10+800]
vpsubq ymm14, ymm14, ymm13
vpxorq ymm13, ymm13, ymm13
vpmadd52huq ymm13, ymm26, ymm6
vpmadd52huq ymm13, ymm27, ymm7
vmovdqu64 ymm12, YMMWORD PTR [r10+832]
vpsubq ymm13, ymm13, ymm12
vpxorq ymm12, ymm12, ymm12
vpmadd52huq ymm12, ymm6, ymm6
vpmadd52huq ymm12, ymm26, ymm7
vmovdqu64 ymm11, YMMWORD PTR [r10+864]
vpsubq ymm12, ymm12, ymm11
vpxorq ymm11, ymm11, ymm11
vpmadd52huq ymm11, ymm25, ymm7
vmovdqu64 ymm10, YMMWORD PTR [r10+896]
vpsubq ymm11, ymm11, ymm10
vpxorq ymm10, ymm10, ymm10
vpmadd52huq ymm10, ymm7, ymm7
vmovdqu64 ymm9, YMMWORD PTR [r10+928]
vpsubq ymm10, ymm10, ymm9
vmovdqu64 ymm9, YMMWORD PTR [r10+992]
vpmadd52luq ymm9, ymm0, ymm0
vpxorq ymm8, ymm8, ymm8
vpmadd52luq ymm8, ymm31, ymm1
vpsllq ymm24, ymm24, 4
vpaddq ymm24, ymm8, ymm24
vpxorq ymm8, ymm8, ymm8
vpmadd52luq ymm8, ymm1, ymm1
vpmadd52luq ymm8, ymm31, ymm2
vpsllq ymm23, ymm23, 4
vpaddq ymm23, ymm8, ymm23
vpxorq ymm8, ymm8, ymm8
vpmadd52luq ymm8, ymm30, ymm2
vpmadd52luq ymm8, ymm31, ymm3
vpsllq ymm22, ymm22, 4
vpaddq ymm22, ymm8, ymm22
vpxorq ymm8, ymm8, ymm8
vpmadd52luq ymm8, ymm2, ymm2
vpmadd52luq ymm8, ymm30, ymm3
vpmadd52luq ymm8, ymm31, ymm4
vpsllq ymm21, ymm21, 4
vpaddq ymm21, ymm8, ymm21
vpxorq ymm8, ymm8, ymm8
vpmadd52luq ymm8, ymm29, ymm3
vpmadd52luq ymm8, ymm30, ymm4
vpmadd52luq ymm8, ymm31, ymm5
vpsllq ymm20, ymm20, 4
vpaddq ymm20, ymm8, ymm20
vpxorq ymm8, ymm8, ymm8
vpmadd52luq ymm8, ymm3, ymm3
vpmadd52luq ymm8, ymm29, ymm4
vpmadd52luq ymm8, ymm30, ymm5
vpmadd52luq ymm8, ymm31, ymm6
vpsllq ymm19, ymm19, 4
vpaddq ymm19, ymm8, ymm19
vpxorq ymm8, ymm8, ymm8
vpmadd52luq ymm8, ymm28, ymm4
vpmadd52luq ymm8, ymm29, ymm5
vpmadd52luq ymm8, ymm30, ymm6
vpmadd52luq ymm8, ymm31, ymm7
vpsllq ymm31, ymm18, 4
vpaddq ymm31, ymm8, ymm31
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm4, ymm4
vpmadd52luq ymm18, ymm28, ymm5
vpmadd52luq ymm18, ymm29, ymm6
vpmadd52luq ymm18, ymm30, ymm7
vpsllq ymm30, ymm17, 4
vpaddq ymm30, ymm18, ymm30
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm27, ymm5
vpmadd52luq ymm18, ymm28, ymm6
vpmadd52luq ymm18, ymm29, ymm7
vpsllq ymm29, ymm16, 4
vpaddq ymm29, ymm18, ymm29
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm5, ymm5
vpmadd52luq ymm18, ymm27, ymm6
vpmadd52luq ymm18, ymm28, ymm7
vpsllq ymm28, ymm15, 4
vpaddq ymm28, ymm18, ymm28
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm26, ymm6
vpmadd52luq ymm18, ymm27, ymm7
vpsllq ymm27, ymm14, 4
vpaddq ymm27, ymm18, ymm27
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm6, ymm6
vpmadd52luq ymm18, ymm26, ymm7
vpsllq ymm26, ymm13, 4
vpaddq ymm26, ymm18, ymm26
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm25, ymm7
vpsllq ymm25, ymm12, 4
vpaddq ymm25, ymm18, ymm25
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm7, ymm7
vpsllq ymm17, ymm11, 4
vpaddq ymm18, ymm18, ymm17
vpsllq ymm17, ymm10, 4
vpmadd52luq ymm30, ymm18, YMMWORD PTR [r10+1024]
vpaddq ymm30, ymm30, ymm18
vpmadd52luq ymm29, ymm17, YMMWORD PTR [r10+1024]
vpaddq ymm29, ymm29, ymm17
vpsraq ymm16, ymm18, 20
vpsllq ymm16, ymm16, 4
vpaddq ymm29, ymm29, ymm16
vpsraq ymm16, ymm17, 20
vpsllq ymm16, ymm16, 4
vpaddq ymm28, ymm28, ymm16
vpaddq ymm31, ymm31, ymm17
vpaddq ymm31, ymm31, ymm25
vpsraq ymm16, ymm31, 32
vpsubq ymm17, ymm25, ymm17
vpaddq ymm17, ymm16, ymm17
vpsrlq ymm16, ymm17, 16
vpaddq ymm30, ymm30, ymm16
vpaddq ymm16, ymm9, ymm30
vpsraq ymm15, ymm16, 32
vpsubq ymm15, ymm15, ymm30
vpaddq ymm24, ymm24, ymm29
vpsraq ymm14, ymm24, 32
vpsubq ymm14, ymm14, ymm29
vpaddq ymm23, ymm23, ymm28
vpaddq ymm23, ymm23, ymm30
vpsraq ymm13, ymm23, 32
vpsubq ymm30, ymm30, ymm28
vpaddq ymm30, ymm13, ymm30
vpaddq ymm22, ymm22, ymm27
vpaddq ymm22, ymm22, ymm29
vpsraq ymm13, ymm22, 32
vpsubq ymm29, ymm29, ymm27
vpaddq ymm29, ymm13, ymm29
vpaddq ymm21, ymm21, ymm26
vpaddq ymm21, ymm21, ymm28
vpsraq ymm13, ymm21, 32
vpsubq ymm28, ymm28, ymm26
vpaddq ymm28, ymm13, ymm28
vpaddq ymm20, ymm20, ymm25
vpaddq ymm20, ymm20, ymm27
vpsraq ymm13, ymm20, 32
vpsubq ymm27, ymm27, ymm25
vpaddq ymm27, ymm13, ymm27
vpaddq ymm25, ymm19, ymm18
vpaddq ymm25, ymm25, ymm26
vpsraq ymm19, ymm25, 32
vpsubq ymm26, ymm26, ymm18
vpaddq ymm26, ymm19, ymm26
vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
vpandq ymm19, ymm16, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+1088]
vpshufb ymm18, ymm15, ymm18
vpaddq ymm0, ymm19, ymm18
vmovdqu64 ymm19, YMMWORD PTR [r10+1056]
vpandq ymm19, ymm24, ymm19
vmovdqu64 ymm24, YMMWORD PTR [r10+1088]
vpshufb ymm24, ymm14, ymm24
vpaddq ymm24, ymm19, ymm24
vpsrlq ymm19, ymm15, 16
vpaddq ymm1, ymm24, ymm19
vmovdqu64 ymm24, YMMWORD PTR [r10+1056]
vpandq ymm24, ymm23, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+1088]
vpshufb ymm23, ymm30, ymm23
vpaddq ymm24, ymm24, ymm23
vpsrlq ymm23, ymm14, 16
vpaddq ymm2, ymm24, ymm23
vmovdqu64 ymm24, YMMWORD PTR [r10+1056]
vpandq ymm24, ymm22, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+1088]
vpshufb ymm23, ymm29, ymm23
vpaddq ymm24, ymm24, ymm23
vpsrlq ymm30, ymm30, 16
vpaddq ymm3, ymm24, ymm30
vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
vpandq ymm30, ymm21, ymm30
vmovdqu64 ymm24, YMMWORD PTR [r10+1088]
vpshufb ymm24, ymm28, ymm24
vpaddq ymm30, ymm30, ymm24
vpsrlq ymm29, ymm29, 16
vpaddq ymm4, ymm30, ymm29
vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
vpandq ymm30, ymm20, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+1088]
vpshufb ymm29, ymm27, ymm29
vpaddq ymm30, ymm30, ymm29
vpsrlq ymm29, ymm28, 16
vpaddq ymm5, ymm30, ymm29
vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
vpandq ymm30, ymm25, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+1088]
vpshufb ymm29, ymm26, ymm29
vpaddq ymm30, ymm30, ymm29
vpsrlq ymm29, ymm27, 16
vpaddq ymm6, ymm30, ymm29
vmovdqu64 ymm30, YMMWORD PTR [r10+1056]
vpandq ymm30, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+1088]
vpshufb ymm31, ymm17, ymm31
vpaddq ymm31, ymm30, ymm31
vpsrlq ymm30, ymm26, 16
vpaddq ymm7, ymm31, ymm30
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_group_ifma() {
    core::arch::naked_asm!(
        r#"lea r11, QWORD PTR [rdi]
mov ecx, 8
20:
add r11, 32
sub rcx, 1
jne 20b
lea r11, QWORD PTR [rdi]
mov ecx, 8
21:
vpbroadcastq ymm0, QWORD PTR [r11+4096]
movzx eax, BYTE PTR [rdi+3296]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4352]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3297]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4608]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3298]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4864]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3299]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5120]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3300]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5376]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3301]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5632]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3302]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5888]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vmovdqu64 YMMWORD PTR [r11+1664], ymm0
add r11, 32
sub rcx, 1
jne 21b
lea r11, QWORD PTR [rdi]
mov ecx, 8
22:
vmovdqu64 ymm16, YMMWORD PTR [r11+1664]
vmovdqu64 YMMWORD PTR [r11+1152], ymm16
add r11, 32
sub rcx, 1
jne 22b
lea r11, QWORD PTR [rdi]
mov ecx, 8
23:
vpbroadcastq ymm0, QWORD PTR [r11+4104]
movzx eax, BYTE PTR [rdi+3304]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4360]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3305]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4616]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3306]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4872]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3307]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5128]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3308]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5384]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3309]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5640]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3310]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5896]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vmovdqu64 YMMWORD PTR [r11+1920], ymm0
add r11, 32
sub rcx, 1
jne 23b
lea r11, QWORD PTR [rdi]
mov ecx, 8
24:
vmovdqu64 ymm16, YMMWORD PTR [r11+1920]
vmovdqu64 ymm17, YMMWORD PTR [r11+1152]
vmovdqu64 ymm18, YMMWORD PTR [r11+3520]
vpaddq ymm19, ymm16, ymm18
vpsubq ymm19, ymm19, ymm17
vpaddq ymm20, ymm17, ymm16
vmovdqu64 YMMWORD PTR [r11+1152], ymm19
vmovdqu64 YMMWORD PTR [r11+1664], ymm20
add r11, 32
sub rcx, 1
jne 24b
lea r11, QWORD PTR [rdi]
mov ecx, 8
25:
vpbroadcastq ymm0, QWORD PTR [r11+4112]
movzx eax, BYTE PTR [rdi+3312]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4368]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3313]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4624]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3314]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4880]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3315]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5136]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3316]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5392]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3317]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5648]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3318]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5904]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vmovdqu64 YMMWORD PTR [r11+2240], ymm0
add r11, 32
sub rcx, 1
jne 25b
lea r11, QWORD PTR [rdi]
mov ecx, 8
26:
vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
vmovdqu64 YMMWORD PTR [r11+1920], ymm16
add r11, 32
sub rcx, 1
jne 26b
lea r11, QWORD PTR [rdi]
mov ecx, 8
27:
vpbroadcastq ymm0, QWORD PTR [r11+4120]
movzx eax, BYTE PTR [rdi+3320]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4376]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3321]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4632]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3322]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+4888]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3323]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5144]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3324]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5400]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3325]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5656]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3326]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+5912]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vmovdqu64 YMMWORD PTR [r11+2496], ymm0
add r11, 32
sub rcx, 1
jne 27b
lea r11, QWORD PTR [rdi]
mov ecx, 8
28:
vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
vmovdqu64 ymm17, YMMWORD PTR [r11+1920]
vmovdqu64 ymm18, YMMWORD PTR [r11+3520]
vpaddq ymm19, ymm16, ymm18
vpsubq ymm19, ymm19, ymm17
vpaddq ymm20, ymm17, ymm16
vmovdqu64 YMMWORD PTR [r11+1920], ymm19
vmovdqu64 YMMWORD PTR [r11+2240], ymm20
add r11, 32
sub rcx, 1
jne 28b
lea r8, QWORD PTR [rdi+1152]
lea r9, QWORD PTR [rdi+1920]
lea rdx, QWORD PTR [rdi+2752]
call {vg_p384_mulmm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
29:
vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
vmovdqu64 YMMWORD PTR [r11+2496], ymm16
add r11, 32
sub rcx, 1
jne 29b
lea r8, QWORD PTR [rdi+2752]
lea rdx, QWORD PTR [rdi+3008]
call {vg_p384_sqrmm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
210:
vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
vmovdqu64 YMMWORD PTR [r11+2752], ymm16
add r11, 32
sub rcx, 1
jne 210b
lea r8, QWORD PTR [rdi+3008]
lea r9, QWORD PTR [rdi+2496]
lea rdx, QWORD PTR [rdi+3008]
call {vg_p384_mulmm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
211:
vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
vmovdqu64 YMMWORD PTR [r11+384], ymm17
vmovdqu64 YMMWORD PTR [r11+1664], ymm16
add r11, 32
sub rcx, 1
jne 211b
lea r8, QWORD PTR [rdi+384]
lea r9, QWORD PTR [rdi+2752]
lea rdx, QWORD PTR [rdi+384]
call {vg_p384_mulmm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
212:
vmovdqu64 ymm16, YMMWORD PTR [r11+384]
vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
vmovdqu64 YMMWORD PTR [r11+3008], ymm17
vmovdqu64 YMMWORD PTR [r11+2240], ymm16
add r11, 32
sub rcx, 1
jne 212b
lea r8, QWORD PTR [rdi+3008]
lea r9, QWORD PTR [rdi+2752]
lea rdx, QWORD PTR [rdi+3008]
call {vg_p384_mulmm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
213:
vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
vmovdqu64 YMMWORD PTR [r11+2752], ymm16
add r11, 32
sub rcx, 1
jne 213b
lea r11, QWORD PTR [rdi]
mov ecx, 8
214:
vpbroadcastq ymm0, QWORD PTR [r11+6144]
movzx eax, BYTE PTR [rdi+3296]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+6400]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3297]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+6656]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3298]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+6912]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3299]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+7168]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3300]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+7424]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3301]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+7680]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3302]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+7936]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vmovdqu64 ymm9, YMMWORD PTR [r11+3520]
vpsubq ymm9, ymm9, ymm0
movzx eax, BYTE PTR [rdi+3303]
kmovw k1, eax
vpblendmq zmm0 {{k1}}, zmm9, zmm0
vmovdqu64 YMMWORD PTR [r11+384], ymm0
add r11, 32
sub rcx, 1
jne 214b
lea r11, QWORD PTR [rdi]
mov ecx, 8
215:
vmovdqu64 ymm16, YMMWORD PTR [r11+384]
vmovdqu64 YMMWORD PTR [r11+3008], ymm16
add r11, 32
sub rcx, 1
jne 215b
vpbroadcastq ymm0, QWORD PTR [rdi+6152]
vpbroadcastq ymm1, QWORD PTR [rdi+6184]
vpbroadcastq ymm2, QWORD PTR [rdi+6216]
vpbroadcastq ymm3, QWORD PTR [rdi+6248]
vpbroadcastq ymm4, QWORD PTR [rdi+6280]
vpbroadcastq ymm5, QWORD PTR [rdi+6312]
vpbroadcastq ymm6, QWORD PTR [rdi+6344]
vpbroadcastq ymm7, QWORD PTR [rdi+6376]
movzx eax, BYTE PTR [rdi+3304]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6408]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6440]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6472]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6504]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6536]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6568]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6600]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6632]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3305]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6664]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6696]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6728]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6760]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6792]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6824]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6856]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6888]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3306]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6920]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6952]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6984]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7016]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7048]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7080]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7112]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7144]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3307]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7176]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7208]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7240]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7272]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7304]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7336]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7368]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7400]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3308]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7432]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7464]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7496]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7528]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7560]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7592]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7624]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7656]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3309]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7688]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7720]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7752]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7784]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7816]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7848]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7880]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7912]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3310]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7944]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7976]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8008]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8040]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8072]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8104]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8136]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8168]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
vmovdqu64 ymm9, YMMWORD PTR [rdi+3520]
vpsubq ymm9, ymm9, ymm0
vmovdqu64 ymm10, YMMWORD PTR [rdi+3552]
vpsubq ymm10, ymm10, ymm1
vmovdqu64 ymm11, YMMWORD PTR [rdi+3584]
vpsubq ymm11, ymm11, ymm2
vmovdqu64 ymm12, YMMWORD PTR [rdi+3616]
vpsubq ymm12, ymm12, ymm3
vmovdqu64 ymm13, YMMWORD PTR [rdi+3648]
vpsubq ymm13, ymm13, ymm4
vmovdqu64 ymm14, YMMWORD PTR [rdi+3680]
vpsubq ymm14, ymm14, ymm5
vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
vpsubq ymm15, ymm15, ymm6
vmovdqu64 ymm16, YMMWORD PTR [rdi+3744]
vpsubq ymm16, ymm16, ymm7
movzx eax, BYTE PTR [rdi+3311]
kmovw k1, eax
vpblendmq zmm0 {{k1}}, zmm9, zmm0
vpblendmq zmm1 {{k1}}, zmm10, zmm1
vpblendmq zmm2 {{k1}}, zmm11, zmm2
vpblendmq zmm3 {{k1}}, zmm12, zmm3
vpblendmq zmm4 {{k1}}, zmm13, zmm4
vpblendmq zmm5 {{k1}}, zmm14, zmm5
vpblendmq zmm6 {{k1}}, zmm15, zmm6
vpblendmq zmm7 {{k1}}, zmm16, zmm7
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm8, ymm17
vpaddq ymm20, ymm16, ymm0
vmovdqa64 ymm21, ymm0
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1920], ymm20
vmovdqa64 ymm0, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm9, ymm17
vpaddq ymm20, ymm16, ymm1
vmovdqa64 ymm21, ymm1
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1952], ymm20
vmovdqa64 ymm1, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm10, ymm17
vpaddq ymm20, ymm16, ymm2
vmovdqa64 ymm21, ymm2
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1984], ymm20
vmovdqa64 ymm2, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm11, ymm17
vpaddq ymm20, ymm16, ymm3
vmovdqa64 ymm21, ymm3
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+2016], ymm20
vmovdqa64 ymm3, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm12, ymm17
vpaddq ymm20, ymm16, ymm4
vmovdqa64 ymm21, ymm4
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+2048], ymm20
vmovdqa64 ymm4, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm13, ymm17
vpaddq ymm20, ymm16, ymm5
vmovdqa64 ymm21, ymm5
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+2080], ymm20
vmovdqa64 ymm5, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm14, ymm17
vpaddq ymm20, ymm16, ymm6
vmovdqa64 ymm21, ymm6
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+2112], ymm20
vmovdqa64 ymm6, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm15, ymm17
vpaddq ymm20, ymm16, ymm7
vmovdqa64 ymm21, ymm7
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+2144], ymm20
vmovdqa64 ymm7, ymm21
lea rdx, QWORD PTR [rdi+384]
call {vg_p384_mulrm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
216:
vmovdqu64 ymm16, YMMWORD PTR [r11+384]
vmovdqu64 YMMWORD PTR [r11+3008], ymm16
add r11, 32
sub rcx, 1
jne 216b
lea r8, QWORD PTR [rdi+384]
call {vg_p384_sqrmr_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
vpxorq ymm8, ymm8, ymm8
vpsllq ymm30, ymm0, 1
vpaddq ymm8, ymm8, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8, ymm8, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqa64 ymm0, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vpxorq ymm9, ymm9, ymm9
vpsllq ymm30, ymm1, 1
vpaddq ymm9, ymm9, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9, ymm9, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqa64 ymm1, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vpxorq ymm10, ymm10, ymm10
vpsllq ymm30, ymm2, 1
vpaddq ymm10, ymm10, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10, ymm10, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqa64 ymm2, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vpxorq ymm11, ymm11, ymm11
vpsllq ymm30, ymm3, 1
vpaddq ymm11, ymm11, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11, ymm11, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqa64 ymm3, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vpxorq ymm12, ymm12, ymm12
vpsllq ymm30, ymm4, 1
vpaddq ymm12, ymm12, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12, ymm12, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqa64 ymm4, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vpxorq ymm13, ymm13, ymm13
vpsllq ymm30, ymm5, 1
vpaddq ymm13, ymm13, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13, ymm13, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqa64 ymm5, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vpxorq ymm14, ymm14, ymm14
vpsllq ymm30, ymm6, 1
vpaddq ymm14, ymm14, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14, ymm14, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqa64 ymm6, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vpxorq ymm15, ymm15, ymm15
vpsllq ymm30, ymm7, 1
vpaddq ymm15, ymm15, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15, ymm15, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vmovdqa64 ymm7, ymm16
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm8, ymm19
vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm0, ymm17
vmovdqu64 YMMWORD PTR [rdi+2240], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm9, ymm19
vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm1, ymm17
vmovdqu64 YMMWORD PTR [rdi+2272], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm10, ymm19
vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm2, ymm17
vmovdqu64 YMMWORD PTR [rdi+2304], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm11, ymm19
vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm3, ymm17
vmovdqu64 YMMWORD PTR [rdi+2336], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm12, ymm19
vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm4, ymm17
vmovdqu64 YMMWORD PTR [rdi+2368], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm13, ymm19
vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm5, ymm17
vmovdqu64 YMMWORD PTR [rdi+2400], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm14, ymm19
vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm6, ymm17
vmovdqu64 YMMWORD PTR [rdi+2432], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm15, ymm19
vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm7, ymm17
vmovdqu64 YMMWORD PTR [rdi+2464], ymm23
lea rdx, QWORD PTR [rdi+384]
call {vg_p384_mulrm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
217:
vmovdqu64 ymm16, YMMWORD PTR [r11+384]
vmovdqu64 YMMWORD PTR [r11+3008], ymm16
add r11, 32
sub rcx, 1
jne 217b
lea r11, QWORD PTR [rdi]
mov ecx, 8
218:
vpbroadcastq ymm0, QWORD PTR [r11+6160]
movzx eax, BYTE PTR [rdi+3312]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+6416]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3313]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+6672]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3314]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+6928]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3315]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+7184]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3316]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+7440]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3317]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+7696]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
movzx eax, BYTE PTR [rdi+3318]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [r11+7952]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vmovdqu64 ymm9, YMMWORD PTR [r11+3520]
vpsubq ymm9, ymm9, ymm0
movzx eax, BYTE PTR [rdi+3319]
kmovw k1, eax
vpblendmq zmm0 {{k1}}, zmm9, zmm0
vmovdqu64 YMMWORD PTR [r11+384], ymm0
add r11, 32
sub rcx, 1
jne 218b
lea r11, QWORD PTR [rdi]
mov ecx, 8
219:
vmovdqu64 ymm16, YMMWORD PTR [r11+384]
vmovdqu64 ymm17, YMMWORD PTR [r11+3008]
vmovdqu64 ymm18, YMMWORD PTR [r11+1920]
vmovdqu64 YMMWORD PTR [r11+1920], ymm16
vpaddq ymm20, ymm18, ymm17
vmovdqu64 YMMWORD PTR [r11+3008], ymm20
add r11, 32
sub rcx, 1
jne 219b
vpbroadcastq ymm0, QWORD PTR [rdi+6168]
vpbroadcastq ymm1, QWORD PTR [rdi+6200]
vpbroadcastq ymm2, QWORD PTR [rdi+6232]
vpbroadcastq ymm3, QWORD PTR [rdi+6264]
vpbroadcastq ymm4, QWORD PTR [rdi+6296]
vpbroadcastq ymm5, QWORD PTR [rdi+6328]
vpbroadcastq ymm6, QWORD PTR [rdi+6360]
vpbroadcastq ymm7, QWORD PTR [rdi+6392]
movzx eax, BYTE PTR [rdi+3320]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6424]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6456]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6488]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6520]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6552]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6584]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6616]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6648]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3321]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6680]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6712]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6744]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6776]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6808]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6840]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6872]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6904]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3322]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6936]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6968]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7000]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7032]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7064]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7096]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7128]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7160]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3323]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7192]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7224]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7256]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7288]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7320]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7352]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7384]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7416]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3324]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7448]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7480]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7512]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7544]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7576]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7608]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7640]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7672]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3325]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7704]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7736]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7768]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7800]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7832]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7864]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7896]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7928]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3326]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7960]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7992]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8024]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8056]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8088]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8120]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8152]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8184]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
vmovdqu64 ymm9, YMMWORD PTR [rdi+3520]
vpsubq ymm9, ymm9, ymm0
vmovdqu64 ymm10, YMMWORD PTR [rdi+3552]
vpsubq ymm10, ymm10, ymm1
vmovdqu64 ymm11, YMMWORD PTR [rdi+3584]
vpsubq ymm11, ymm11, ymm2
vmovdqu64 ymm12, YMMWORD PTR [rdi+3616]
vpsubq ymm12, ymm12, ymm3
vmovdqu64 ymm13, YMMWORD PTR [rdi+3648]
vpsubq ymm13, ymm13, ymm4
vmovdqu64 ymm14, YMMWORD PTR [rdi+3680]
vpsubq ymm14, ymm14, ymm5
vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
vpsubq ymm15, ymm15, ymm6
vmovdqu64 ymm16, YMMWORD PTR [rdi+3744]
vpsubq ymm16, ymm16, ymm7
movzx eax, BYTE PTR [rdi+3327]
kmovw k1, eax
vpblendmq zmm0 {{k1}}, zmm9, zmm0
vpblendmq zmm1 {{k1}}, zmm10, zmm1
vpblendmq zmm2 {{k1}}, zmm11, zmm2
vpblendmq zmm3 {{k1}}, zmm12, zmm3
vpblendmq zmm4 {{k1}}, zmm13, zmm4
vpblendmq zmm5 {{k1}}, zmm14, zmm5
vpblendmq zmm6 {{k1}}, zmm15, zmm6
vpblendmq zmm7 {{k1}}, zmm16, zmm7
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm8, ymm17
vpaddq ymm20, ymm16, ymm0
vmovdqa64 ymm21, ymm0
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1152], ymm20
vmovdqa64 ymm0, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm9, ymm17
vpaddq ymm20, ymm16, ymm1
vmovdqa64 ymm21, ymm1
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1184], ymm20
vmovdqa64 ymm1, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm10, ymm17
vpaddq ymm20, ymm16, ymm2
vmovdqa64 ymm21, ymm2
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1216], ymm20
vmovdqa64 ymm2, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm11, ymm17
vpaddq ymm20, ymm16, ymm3
vmovdqa64 ymm21, ymm3
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1248], ymm20
vmovdqa64 ymm3, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm12, ymm17
vpaddq ymm20, ymm16, ymm4
vmovdqa64 ymm21, ymm4
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1280], ymm20
vmovdqa64 ymm4, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm13, ymm17
vpaddq ymm20, ymm16, ymm5
vmovdqa64 ymm21, ymm5
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1312], ymm20
vmovdqa64 ymm5, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm14, ymm17
vpaddq ymm20, ymm16, ymm6
vmovdqa64 ymm21, ymm6
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1344], ymm20
vmovdqa64 ymm6, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm15, ymm17
vpaddq ymm20, ymm16, ymm7
vmovdqa64 ymm21, ymm7
vpsllq ymm30, ymm18, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [rdi+1376], ymm20
vmovdqa64 ymm7, ymm21
lea rdx, QWORD PTR [rdi+384]
call {vg_p384_mulrm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
220:
vmovdqu64 ymm16, YMMWORD PTR [r11+384]
vmovdqu64 YMMWORD PTR [r11+1920], ymm16
add r11, 32
sub rcx, 1
jne 220b
lea r8, QWORD PTR [rdi+384]
call {vg_p384_sqrmr_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
vpxorq ymm8, ymm8, ymm8
vpsllq ymm30, ymm0, 1
vpaddq ymm8, ymm8, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8, ymm8, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
vmovdqa64 ymm0, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vpxorq ymm9, ymm9, ymm9
vpsllq ymm30, ymm1, 1
vpaddq ymm9, ymm9, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9, ymm9, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
vmovdqa64 ymm1, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vpxorq ymm10, ymm10, ymm10
vpsllq ymm30, ymm2, 1
vpaddq ymm10, ymm10, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10, ymm10, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
vmovdqa64 ymm2, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vpxorq ymm11, ymm11, ymm11
vpsllq ymm30, ymm3, 1
vpaddq ymm11, ymm11, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11, ymm11, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
vmovdqa64 ymm3, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vpxorq ymm12, ymm12, ymm12
vpsllq ymm30, ymm4, 1
vpaddq ymm12, ymm12, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12, ymm12, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
vmovdqa64 ymm4, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vpxorq ymm13, ymm13, ymm13
vpsllq ymm30, ymm5, 1
vpaddq ymm13, ymm13, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13, ymm13, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
vmovdqa64 ymm5, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vpxorq ymm14, ymm14, ymm14
vpsllq ymm30, ymm6, 1
vpaddq ymm14, ymm14, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14, ymm14, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
vmovdqa64 ymm6, ymm16
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vpxorq ymm15, ymm15, ymm15
vpsllq ymm30, ymm7, 1
vpaddq ymm15, ymm15, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15, ymm15, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
vmovdqa64 ymm7, ymm16
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm8, ymm19
vmovdqu64 YMMWORD PTR [rdi+1152], ymm0
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm0, ymm17
vmovdqu64 YMMWORD PTR [rdi+1664], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm9, ymm19
vmovdqu64 YMMWORD PTR [rdi+1184], ymm1
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm1, ymm17
vmovdqu64 YMMWORD PTR [rdi+1696], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm10, ymm19
vmovdqu64 YMMWORD PTR [rdi+1216], ymm2
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm2, ymm17
vmovdqu64 YMMWORD PTR [rdi+1728], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm11, ymm19
vmovdqu64 YMMWORD PTR [rdi+1248], ymm3
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm3, ymm17
vmovdqu64 YMMWORD PTR [rdi+1760], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm12, ymm19
vmovdqu64 YMMWORD PTR [rdi+1280], ymm4
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm4, ymm17
vmovdqu64 YMMWORD PTR [rdi+1792], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm13, ymm19
vmovdqu64 YMMWORD PTR [rdi+1312], ymm5
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm5, ymm17
vmovdqu64 YMMWORD PTR [rdi+1824], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm14, ymm19
vmovdqu64 YMMWORD PTR [rdi+1344], ymm6
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm6, ymm17
vmovdqu64 YMMWORD PTR [rdi+1856], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm15, ymm19
vmovdqu64 YMMWORD PTR [rdi+1376], ymm7
vpaddq ymm23, ymm16, ymm20
vpsubq ymm23, ymm23, ymm18
vmovdqa64 ymm7, ymm17
vmovdqu64 YMMWORD PTR [rdi+1888], ymm23
lea rdx, QWORD PTR [rdi+2752]
call {vg_p384_mulrm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
221:
vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
vmovdqu64 ymm17, YMMWORD PTR [r11+1152]
vmovdqu64 ymm18, YMMWORD PTR [r11+1664]
vmovdqu64 ymm19, YMMWORD PTR [r11+2240]
vmovdqu64 ymm20, YMMWORD PTR [r11+3520]
vpaddq ymm21, ymm17, ymm16
vmovdqa64 ymm22, ymm18
vmovdqa64 ymm30, ymm20
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm22, ymm22, ymm30
vpsubq ymm22, ymm22, ymm19
vmovdqu64 YMMWORD PTR [r11+1152], ymm21
vmovdqu64 YMMWORD PTR [r11+1920], ymm22
add r11, 32
sub rcx, 1
jne 221b
lea r8, QWORD PTR [rdi+1920]
lea r9, QWORD PTR [rdi+1920]
call {vg_p384_mulmr_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vmovdqa64 ymm8, ymm16
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm0, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqa64 ymm9, ymm16
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm1, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqa64 ymm10, ymm16
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm2, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqa64 ymm11, ymm16
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm3, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqa64 ymm12, ymm16
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm4, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqa64 ymm13, ymm16
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm5, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqa64 ymm14, ymm16
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm6, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqa64 ymm15, ymm16
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm7, 2
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
vpxorq ymm8, ymm8, ymm8
vpsllq ymm30, ymm16, 2
vpaddq ymm8, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+1664], ymm0
vpaddq ymm0, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
vpxorq ymm9, ymm9, ymm9
vpsllq ymm30, ymm16, 2
vpaddq ymm9, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+1696], ymm1
vpaddq ymm1, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
vpxorq ymm10, ymm10, ymm10
vpsllq ymm30, ymm16, 2
vpaddq ymm10, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+1728], ymm2
vpaddq ymm2, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
vpxorq ymm11, ymm11, ymm11
vpsllq ymm30, ymm16, 2
vpaddq ymm11, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+1760], ymm3
vpaddq ymm3, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
vpxorq ymm12, ymm12, ymm12
vpsllq ymm30, ymm16, 2
vpaddq ymm12, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+1792], ymm4
vpaddq ymm4, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
vpxorq ymm13, ymm13, ymm13
vpsllq ymm30, ymm16, 2
vpaddq ymm13, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+1824], ymm5
vpaddq ymm5, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
vpxorq ymm14, ymm14, ymm14
vpsllq ymm30, ymm16, 2
vpaddq ymm14, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+1856], ymm6
vpaddq ymm6, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
vpxorq ymm15, ymm15, ymm15
vpsllq ymm30, ymm16, 2
vpaddq ymm15, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+1888], ymm7
vpaddq ymm7, ymm18, ymm17
lea rdx, QWORD PTR [rdi+2752]
call {vg_p384_mulrm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
222:
vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
vmovdqu64 ymm17, YMMWORD PTR [r11+1152]
vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
vmovdqu64 ymm19, YMMWORD PTR [r11+3520]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vmovdqu64 YMMWORD PTR [r11+2240], ymm16
vmovdqu64 YMMWORD PTR [r11+384], ymm20
add r11, 32
sub rcx, 1
jne 222b
lea r8, QWORD PTR [rdi+384]
call {vg_p384_sqrmr_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3520]
vpxorq ymm8, ymm8, ymm8
vpsllq ymm30, ymm0, 1
vpaddq ymm8, ymm8, ymm30
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8, ymm8, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqa64 ymm0, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm0, ymm0, ymm30
vpsubq ymm0, ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3552]
vpxorq ymm9, ymm9, ymm9
vpsllq ymm30, ymm1, 1
vpaddq ymm9, ymm9, ymm30
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9, ymm9, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqa64 ymm1, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm1, ymm1, ymm30
vpsubq ymm1, ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
vpxorq ymm10, ymm10, ymm10
vpsllq ymm30, ymm2, 1
vpaddq ymm10, ymm10, ymm30
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10, ymm10, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqa64 ymm2, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm2, ymm2, ymm30
vpsubq ymm2, ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3616]
vpxorq ymm11, ymm11, ymm11
vpsllq ymm30, ymm3, 1
vpaddq ymm11, ymm11, ymm30
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11, ymm11, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqa64 ymm3, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm3, ymm3, ymm30
vpsubq ymm3, ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3648]
vpxorq ymm12, ymm12, ymm12
vpsllq ymm30, ymm4, 1
vpaddq ymm12, ymm12, ymm30
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12, ymm12, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqa64 ymm4, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm4, ymm4, ymm30
vpsubq ymm4, ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3680]
vpxorq ymm13, ymm13, ymm13
vpsllq ymm30, ymm5, 1
vpaddq ymm13, ymm13, ymm30
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13, ymm13, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqa64 ymm5, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm5, ymm5, ymm30
vpsubq ymm5, ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3712]
vpxorq ymm14, ymm14, ymm14
vpsllq ymm30, ymm6, 1
vpaddq ymm14, ymm14, ymm30
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14, ymm14, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqa64 ymm6, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm6, ymm6, ymm30
vpsubq ymm6, ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3744]
vpxorq ymm15, ymm15, ymm15
vpsllq ymm30, ymm7, 1
vpaddq ymm15, ymm15, ymm30
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15, ymm15, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqa64 ymm7, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm7, ymm7, ymm30
vpsubq ymm7, ymm7, ymm18
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
vmovdqa64 ymm8, ymm16
vmovdqu64 YMMWORD PTR [rdi+1152], ymm0
vpaddq ymm0, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
vmovdqa64 ymm9, ymm16
vmovdqu64 YMMWORD PTR [rdi+1184], ymm1
vpaddq ymm1, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
vmovdqa64 ymm10, ymm16
vmovdqu64 YMMWORD PTR [rdi+1216], ymm2
vpaddq ymm2, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
vmovdqa64 ymm11, ymm16
vmovdqu64 YMMWORD PTR [rdi+1248], ymm3
vpaddq ymm3, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
vmovdqa64 ymm12, ymm16
vmovdqu64 YMMWORD PTR [rdi+1280], ymm4
vpaddq ymm4, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
vmovdqa64 ymm13, ymm16
vmovdqu64 YMMWORD PTR [rdi+1312], ymm5
vpaddq ymm5, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
vmovdqa64 ymm14, ymm16
vmovdqu64 YMMWORD PTR [rdi+1344], ymm6
vpaddq ymm6, ymm18, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
vmovdqa64 ymm15, ymm16
vmovdqu64 YMMWORD PTR [rdi+1376], ymm7
vpaddq ymm7, ymm18, ymm17
lea rdx, QWORD PTR [rdi+3008]
call {vg_p384_mulrm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
223:
vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
vmovdqu64 YMMWORD PTR [r11+1664], ymm16
add r11, 32
sub rcx, 1
jne 223b
lea r8, QWORD PTR [rdi+1920]
lea r9, QWORD PTR [rdi+2496]
lea rdx, QWORD PTR [rdi+1920]
call {vg_p384_mulmm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
224:
vmovdqu64 ymm16, YMMWORD PTR [r11+1920]
vmovdqu64 ymm17, YMMWORD PTR [r11+1664]
vmovdqu64 ymm18, YMMWORD PTR [r11+1152]
vmovdqu64 ymm19, YMMWORD PTR [r11+2752]
vmovdqu64 ymm20, YMMWORD PTR [r11+2240]
vmovdqu64 ymm21, YMMWORD PTR [r11+3520]
vmovdqu64 ymm22, YMMWORD PTR [r11+896]
vpxorq ymm23, ymm23, ymm23
vpsllq ymm30, ymm16, 1
vpaddq ymm23, ymm23, ymm30
vpermq ymm24, ymm22, 0
vpaddq ymm25, ymm19, ymm21
vpsubq ymm25, ymm25, ymm20
vpaddq ymm26, ymm18, ymm17
vmovdqu64 YMMWORD PTR [r11+2496], ymm23
vmovdqu64 YMMWORD PTR [r11+3008], ymm24
vmovdqu64 YMMWORD PTR [r11+1152], ymm25
vmovdqu64 YMMWORD PTR [r11+1664], ymm26
add r11, 32
sub rcx, 1
jne 224b
lea r8, QWORD PTR [rdi+2496]
lea r9, QWORD PTR [rdi+3008]
lea rdx, QWORD PTR [rdi+2496]
call {vg_p384_mulmm_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 8
225:
vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
vmovdqu64 YMMWORD PTR [r11+1920], ymm16
add r11, 32
sub rcx, 1
jne 225b
ret"#,
        vg_p384_mulmm_ifma = sym self::vg_p384_mulmm_ifma,
        vg_p384_mulmr_ifma = sym self::vg_p384_mulmr_ifma,
        vg_p384_mulni_ifma = sym self::vg_p384_mulni_ifma,
        vg_p384_mulrm_ifma = sym self::vg_p384_mulrm_ifma,
        vg_p384_sqrmm_ifma = sym self::vg_p384_sqrmm_ifma,
        vg_p384_sqrmr_ifma = sym self::vg_p384_sqrmr_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_mulrm_ifma() {
    core::arch::naked_asm!(
        r#"call {vg_p384_mulni_ifma}
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
ret"#,
        vg_p384_mulni_ifma = sym self::vg_p384_mulni_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_sqrmr_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
call {vg_p384_sqrni_ifma}
ret"#,
        vg_p384_sqrni_ifma = sym self::vg_p384_sqrni_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_mulmr_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r9]
vmovdqu64 ymm9, YMMWORD PTR [r9+32]
vmovdqu64 ymm10, YMMWORD PTR [r9+64]
vmovdqu64 ymm11, YMMWORD PTR [r9+96]
vmovdqu64 ymm12, YMMWORD PTR [r9+128]
vmovdqu64 ymm13, YMMWORD PTR [r9+160]
vmovdqu64 ymm14, YMMWORD PTR [r9+192]
vmovdqu64 ymm15, YMMWORD PTR [r9+224]
call {vg_p384_mulni_ifma}
ret"#,
        vg_p384_mulni_ifma = sym self::vg_p384_mulni_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_chain_win2_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
vpermq ymm19, ymm16, 164
vpermq ymm20, ymm17, 164
vpermq ymm21, ymm18, 164
vmovdqu64 YMMWORD PTR [rdi+1152], ymm19
vmovdqu64 YMMWORD PTR [rdi+1664], ymm20
vmovdqu64 YMMWORD PTR [rdi+1920], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
vpermq ymm19, ymm16, 164
vpermq ymm20, ymm17, 164
vpermq ymm21, ymm18, 164
vmovdqu64 YMMWORD PTR [rdi+1184], ymm19
vmovdqu64 YMMWORD PTR [rdi+1696], ymm20
vmovdqu64 YMMWORD PTR [rdi+1952], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
vpermq ymm19, ymm16, 164
vpermq ymm20, ymm17, 164
vpermq ymm21, ymm18, 164
vmovdqu64 YMMWORD PTR [rdi+1216], ymm19
vmovdqu64 YMMWORD PTR [rdi+1728], ymm20
vmovdqu64 YMMWORD PTR [rdi+1984], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
vpermq ymm19, ymm16, 164
vpermq ymm20, ymm17, 164
vpermq ymm21, ymm18, 164
vmovdqu64 YMMWORD PTR [rdi+1248], ymm19
vmovdqu64 YMMWORD PTR [rdi+1760], ymm20
vmovdqu64 YMMWORD PTR [rdi+2016], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
vpermq ymm19, ymm16, 164
vpermq ymm20, ymm17, 164
vpermq ymm21, ymm18, 164
vmovdqu64 YMMWORD PTR [rdi+1280], ymm19
vmovdqu64 YMMWORD PTR [rdi+1792], ymm20
vmovdqu64 YMMWORD PTR [rdi+2048], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
vpermq ymm19, ymm16, 164
vpermq ymm20, ymm17, 164
vpermq ymm21, ymm18, 164
vmovdqu64 YMMWORD PTR [rdi+1312], ymm19
vmovdqu64 YMMWORD PTR [rdi+1824], ymm20
vmovdqu64 YMMWORD PTR [rdi+2080], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
vpermq ymm19, ymm16, 164
vpermq ymm20, ymm17, 164
vpermq ymm21, ymm18, 164
vmovdqu64 YMMWORD PTR [rdi+1344], ymm19
vmovdqu64 YMMWORD PTR [rdi+1856], ymm20
vmovdqu64 YMMWORD PTR [rdi+2112], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
vpermq ymm19, ymm16, 164
vpermq ymm20, ymm17, 164
vpermq ymm21, ymm18, 164
vmovdqu64 YMMWORD PTR [rdi+1376], ymm19
vmovdqu64 YMMWORD PTR [rdi+1888], ymm20
vmovdqu64 YMMWORD PTR [rdi+2144], ymm21
call {vg_p384_chain_win_ifma}
ret"#,
        vg_p384_chain_win_ifma = sym self::vg_p384_chain_win_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_chain_win_ifma() {
    core::arch::naked_asm!(
        r#"mov eax, 7
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 8
20:
vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
vpermq ymm17, ymm16, 189
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 205
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpaddq ymm18 {{k5}}, ymm18, QWORD PTR [r11+904]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+2496], ymm17
vmovdqu64 YMMWORD PTR [r11+2240], ymm18
add r11, 32
sub rcx, 1
jne 20b
lea r8, QWORD PTR [rdi+2496]
lea r9, QWORD PTR [rdi+2240]
lea rdx, QWORD PTR [rdi+2496]
call {vg_p384_mulmm_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 6
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 8
21:
vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
vmovdqu64 ymm17, YMMWORD PTR [r11+3776]
vmovdqu64 ymm18, YMMWORD PTR [r11+1920]
vmovdqu64 ymm19, YMMWORD PTR [r11+640]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [r11+2496]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, QWORD PTR [r11+3800]{{1to4}}
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm17
vpermq ymm30, ymm16, 196
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm19
vpaddq ymm21 {{k5}}, ymm21, ymm18
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [r11+2240], ymm16
vmovdqu64 YMMWORD PTR [r11+2752], ymm20
vmovdqu64 YMMWORD PTR [r11+3008], ymm21
add r11, 32
sub rcx, 1
jne 21b
lea r8, QWORD PTR [rdi+2752]
lea r9, QWORD PTR [rdi+3008]
lea rdx, QWORD PTR [rdi+2752]
call {vg_p384_mulmm_ifma}
mov eax, 6
kmovw k6, eax
mov eax, 9
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 8
22:
vmovdqu64 ymm16, YMMWORD PTR [r11+2752]
vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
vmovdqu64 ymm18, YMMWORD PTR [r11+640]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm17, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [r11+3800]{{1to4}}
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm16, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, QWORD PTR [r11+2248]{{1to4}}
vpaddq ymm20 {{k2}}, ymm20, ymm18
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [r11+2768]{{1to4}}
vpermq ymm30, ymm16, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, QWORD PTR [r11+3784]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k2}}, ymm20, ymm30
vmovdqu64 YMMWORD PTR [r11+2496], ymm16
vmovdqu64 YMMWORD PTR [r11+3008], ymm19
vmovdqu64 YMMWORD PTR [r11+384], ymm20
add r11, 32
sub rcx, 1
jne 22b
lea r8, QWORD PTR [rdi+3008]
lea r9, QWORD PTR [rdi+384]
lea rdx, QWORD PTR [rdi+3008]
call {vg_p384_mulmm_ifma}
mov eax, 6
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 8
23:
vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
vmovdqu64 ymm18, YMMWORD PTR [r11+640]
vpermq ymm19, ymm16, 226
vpaddq ymm19 {{k3}}, ymm19, ymm16
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, QWORD PTR [r11+2248]{{1to4}}
vpaddq ymm20 {{k2}}, ymm20, ymm18
vpermq ymm30, ymm16, 224
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpaddq ymm20 {{k3}}, ymm20, ymm16
vpaddq ymm20 {{k5}}, ymm20, QWORD PTR [r11+2512]{{1to4}}
vpermq ymm30, ymm17, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vmovdqu64 YMMWORD PTR [r11+2752], ymm16
vmovdqu64 YMMWORD PTR [r11+3776], ymm19
vmovdqu64 YMMWORD PTR [r11+384], ymm20
add r11, 32
sub rcx, 1
jne 23b
lea r8, QWORD PTR [rdi+3776]
lea r9, QWORD PTR [rdi+384]
lea rdx, QWORD PTR [rdi+3776]
call {vg_p384_mulmm_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 7
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 8
24:
vmovdqu64 ymm16, YMMWORD PTR [r11+3776]
vmovdqu64 ymm17, YMMWORD PTR [r11+2752]
vmovdqu64 ymm18, YMMWORD PTR [r11+2496]
vmovdqu64 ymm19, YMMWORD PTR [r11+1920]
vmovdqu64 ymm20, YMMWORD PTR [r11+640]
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k6}}, ymm21, QWORD PTR [r11+2752]{{1to4}}
vpaddq ymm21 {{k6}}, ymm21, QWORD PTR [r11+2760]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, ymm16
vpaddq ymm21 {{k3}}, ymm21, ymm20
vpaddq ymm21 {{k5}}, ymm21, ymm19
vpermq ymm30, ymm16, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k3}}, ymm21, ymm30
vpxorq ymm22, ymm22, ymm22
vpermq ymm30, ymm16, 229
vpaddq ymm22 {{k7}}, ymm22, ymm30
vpaddq ymm22 {{k2}}, ymm22, ymm20
vpaddq ymm22 {{k3}}, ymm22, ymm20
vpaddq ymm22 {{k5}}, ymm22, ymm18
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm22 {{k2}}, ymm22, ymm30
vpsubq ymm22 {{k3}}, ymm22, QWORD PTR [r11+3776]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+2240], ymm16
vmovdqu64 YMMWORD PTR [r11+3008], ymm21
vmovdqu64 YMMWORD PTR [r11+384], ymm22
add r11, 32
sub rcx, 1
jne 24b
lea r8, QWORD PTR [rdi+3008]
lea r9, QWORD PTR [rdi+384]
lea rdx, QWORD PTR [rdi+3008]
call {vg_p384_mulmm_ifma}
mov eax, 9
kmovw k6, eax
mov eax, 6
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 8
25:
vmovdqu64 ymm16, YMMWORD PTR [r11+3008]
vmovdqu64 ymm17, YMMWORD PTR [r11+2240]
vmovdqu64 ymm18, YMMWORD PTR [r11+640]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm17, 230
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpsllq ymm30, ymm16, 1
vpaddq ymm19 {{k2}}, ymm19, ymm30
vpaddq ymm19 {{k7}}, ymm19, QWORD PTR [r11+3024]{{1to4}}
vpermq ymm30, ymm16, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [r11+2256]{{1to4}}
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [r11+2248]{{1to4}}
vpermq ymm30, ymm16, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpaddq ymm20 {{k3}}, ymm20, QWORD PTR [r11+3024]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k3}}, ymm20, ymm30
vpaddq ymm20 {{k4}}, ymm20, ymm18
vpermq ymm30, ymm17, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vmovdqu64 YMMWORD PTR [r11+2752], ymm16
vmovdqu64 YMMWORD PTR [r11+3776], ymm19
vmovdqu64 YMMWORD PTR [r11+384], ymm20
add r11, 32
sub rcx, 1
jne 25b
lea r8, QWORD PTR [rdi+3776]
lea r9, QWORD PTR [rdi+384]
call {vg_p384_mulmr_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 6
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k2}}, ymm8, QWORD PTR [rdi+2248]{{1to4}}
vpaddq ymm8 {{k6}}, ymm8, ymm18
vpermq ymm30, ymm0, 196
vpaddq ymm8 {{k7}}, ymm8, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm8 {{k4}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm0, 196
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2768]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqa64 ymm0, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k2}}, ymm9, QWORD PTR [rdi+2280]{{1to4}}
vpaddq ymm9 {{k6}}, ymm9, ymm18
vpermq ymm30, ymm1, 196
vpaddq ymm9 {{k7}}, ymm9, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm9 {{k4}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm1, 196
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2800]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqa64 ymm1, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k2}}, ymm10, QWORD PTR [rdi+2312]{{1to4}}
vpaddq ymm10 {{k6}}, ymm10, ymm18
vpermq ymm30, ymm2, 196
vpaddq ymm10 {{k7}}, ymm10, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm10 {{k4}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm2, 196
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2832]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqa64 ymm2, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k2}}, ymm11, QWORD PTR [rdi+2344]{{1to4}}
vpaddq ymm11 {{k6}}, ymm11, ymm18
vpermq ymm30, ymm3, 196
vpaddq ymm11 {{k7}}, ymm11, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm11 {{k4}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm3, 196
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2864]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqa64 ymm3, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k2}}, ymm12, QWORD PTR [rdi+2376]{{1to4}}
vpaddq ymm12 {{k6}}, ymm12, ymm18
vpermq ymm30, ymm4, 196
vpaddq ymm12 {{k7}}, ymm12, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm12 {{k4}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm4, 196
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2896]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqa64 ymm4, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k2}}, ymm13, QWORD PTR [rdi+2408]{{1to4}}
vpaddq ymm13 {{k6}}, ymm13, ymm18
vpermq ymm30, ymm5, 196
vpaddq ymm13 {{k7}}, ymm13, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm13 {{k4}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm5, 196
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2928]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqa64 ymm5, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k2}}, ymm14, QWORD PTR [rdi+2440]{{1to4}}
vpaddq ymm14 {{k6}}, ymm14, ymm18
vpermq ymm30, ymm6, 196
vpaddq ymm14 {{k7}}, ymm14, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm14 {{k4}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm6, 196
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2960]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqa64 ymm6, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k2}}, ymm15, QWORD PTR [rdi+2472]{{1to4}}
vpaddq ymm15 {{k6}}, ymm15, ymm18
vpermq ymm30, ymm7, 196
vpaddq ymm15 {{k7}}, ymm15, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm15 {{k4}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm7, 196
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2992]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqa64 ymm7, ymm21
call {vg_p384_mulni_ifma}
mov eax, 14
kmovw k6, eax
mov eax, 9
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k2}}, ymm8, QWORD PTR [rdi+3016]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, ymm18
vpermq ymm30, ymm0, 168
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpermq ymm30, ymm0, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm8 {{k6}}, ymm8, ymm30
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 229
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2768]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm0
vpermq ymm30, ymm0, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm0, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k2}}, ymm9, QWORD PTR [rdi+3048]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, ymm18
vpermq ymm30, ymm1, 168
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpermq ymm30, ymm1, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm9 {{k6}}, ymm9, ymm30
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 229
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2800]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm1
vpermq ymm30, ymm1, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm1, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k2}}, ymm10, QWORD PTR [rdi+3080]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, ymm18
vpermq ymm30, ymm2, 168
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpermq ymm30, ymm2, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm10 {{k6}}, ymm10, ymm30
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 229
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2832]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm2
vpermq ymm30, ymm2, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm2, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k2}}, ymm11, QWORD PTR [rdi+3112]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, ymm18
vpermq ymm30, ymm3, 168
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpermq ymm30, ymm3, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm11 {{k6}}, ymm11, ymm30
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 229
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2864]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm3
vpermq ymm30, ymm3, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm3, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k2}}, ymm12, QWORD PTR [rdi+3144]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, ymm18
vpermq ymm30, ymm4, 168
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpermq ymm30, ymm4, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm12 {{k6}}, ymm12, ymm30
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 229
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2896]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm4
vpermq ymm30, ymm4, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm4, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k2}}, ymm13, QWORD PTR [rdi+3176]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, ymm18
vpermq ymm30, ymm5, 168
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpermq ymm30, ymm5, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm13 {{k6}}, ymm13, ymm30
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 229
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2928]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm5
vpermq ymm30, ymm5, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm5, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k2}}, ymm14, QWORD PTR [rdi+3208]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, ymm18
vpermq ymm30, ymm6, 168
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpermq ymm30, ymm6, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm14 {{k6}}, ymm14, ymm30
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 229
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2960]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm6
vpermq ymm30, ymm6, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm6, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k2}}, ymm15, QWORD PTR [rdi+3240]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, ymm18
vpermq ymm30, ymm7, 168
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpermq ymm30, ymm7, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm15 {{k6}}, ymm15, ymm30
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 229
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+2992]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm7
vpermq ymm30, ymm7, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm7, ymm21
call {vg_p384_mulni_ifma}
mov eax, 14
kmovw k6, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k2}}, ymm8, QWORD PTR [rdi+3016]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, ymm17
vpermq ymm30, ymm0, 224
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpaddq ymm8 {{k3}}, ymm8, ymm0
vpsllq ymm30, ymm16, 1
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+3776], ymm0
vpermq ymm20, ymm8, 230
vmovdqa64 ymm0, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k2}}, ymm9, QWORD PTR [rdi+3048]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, ymm17
vpermq ymm30, ymm1, 224
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpaddq ymm9 {{k3}}, ymm9, ymm1
vpsllq ymm30, ymm16, 1
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+3808], ymm1
vpermq ymm20, ymm9, 230
vmovdqa64 ymm1, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k2}}, ymm10, QWORD PTR [rdi+3080]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, ymm17
vpermq ymm30, ymm2, 224
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpaddq ymm10 {{k3}}, ymm10, ymm2
vpsllq ymm30, ymm16, 1
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+3840], ymm2
vpermq ymm20, ymm10, 230
vmovdqa64 ymm2, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k2}}, ymm11, QWORD PTR [rdi+3112]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, ymm17
vpermq ymm30, ymm3, 224
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpaddq ymm11 {{k3}}, ymm11, ymm3
vpsllq ymm30, ymm16, 1
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+3872], ymm3
vpermq ymm20, ymm11, 230
vmovdqa64 ymm3, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k2}}, ymm12, QWORD PTR [rdi+3144]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, ymm17
vpermq ymm30, ymm4, 224
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpaddq ymm12 {{k3}}, ymm12, ymm4
vpsllq ymm30, ymm16, 1
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+3904], ymm4
vpermq ymm20, ymm12, 230
vmovdqa64 ymm4, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k2}}, ymm13, QWORD PTR [rdi+3176]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpermq ymm30, ymm5, 224
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpaddq ymm13 {{k3}}, ymm13, ymm5
vpsllq ymm30, ymm16, 1
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+3936], ymm5
vpermq ymm20, ymm13, 230
vmovdqa64 ymm5, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k2}}, ymm14, QWORD PTR [rdi+3208]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, ymm17
vpermq ymm30, ymm6, 224
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpaddq ymm14 {{k3}}, ymm14, ymm6
vpsllq ymm30, ymm16, 1
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+3968], ymm6
vpermq ymm20, ymm14, 230
vmovdqa64 ymm6, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k2}}, ymm15, QWORD PTR [rdi+3240]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, ymm17
vpermq ymm30, ymm7, 224
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpaddq ymm15 {{k3}}, ymm15, ymm7
vpsllq ymm30, ymm16, 1
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+4000], ymm7
vpermq ymm20, ymm15, 230
vmovdqa64 ymm7, ymm20
call {vg_p384_mulni_ifma}
mov eax, 3
kmovw k6, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+3776]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm8, ymm8, ymm8
vpermq ymm30, ymm0, 237
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpaddq ymm8 {{k2}}, ymm8, ymm18
vpaddq ymm8 {{k4}}, ymm8, QWORD PTR [rdi+2520]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, ymm16
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm16
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [rdi+3784]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+1176]{{1to4}}
vpermq ymm30, ymm0, 212
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm18
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm0, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm0, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3808]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm9, ymm9, ymm9
vpermq ymm30, ymm1, 237
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpaddq ymm9 {{k2}}, ymm9, ymm18
vpaddq ymm9 {{k4}}, ymm9, QWORD PTR [rdi+2552]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, ymm16
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm16
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [rdi+3816]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+1208]{{1to4}}
vpermq ymm30, ymm1, 212
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm18
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm1, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm1, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3840]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm10, ymm10, ymm10
vpermq ymm30, ymm2, 237
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpaddq ymm10 {{k2}}, ymm10, ymm18
vpaddq ymm10 {{k4}}, ymm10, QWORD PTR [rdi+2584]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, ymm16
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm16
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [rdi+3848]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+1240]{{1to4}}
vpermq ymm30, ymm2, 212
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm18
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm2, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm2, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3872]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm11, ymm11, ymm11
vpermq ymm30, ymm3, 237
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpaddq ymm11 {{k2}}, ymm11, ymm18
vpaddq ymm11 {{k4}}, ymm11, QWORD PTR [rdi+2616]{{1to4}}
vpaddq ymm11 {{k5}}, ymm11, ymm16
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm16
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [rdi+3880]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+1272]{{1to4}}
vpermq ymm30, ymm3, 212
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm18
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm3, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm3, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3904]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm12, ymm12, ymm12
vpermq ymm30, ymm4, 237
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpaddq ymm12 {{k2}}, ymm12, ymm18
vpaddq ymm12 {{k4}}, ymm12, QWORD PTR [rdi+2648]{{1to4}}
vpaddq ymm12 {{k5}}, ymm12, ymm16
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm16
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [rdi+3912]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+1304]{{1to4}}
vpermq ymm30, ymm4, 212
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm18
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm4, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm4, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3936]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm13, ymm13, ymm13
vpermq ymm30, ymm5, 237
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpaddq ymm13 {{k2}}, ymm13, ymm18
vpaddq ymm13 {{k4}}, ymm13, QWORD PTR [rdi+2680]{{1to4}}
vpaddq ymm13 {{k5}}, ymm13, ymm16
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm16
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [rdi+3944]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+1336]{{1to4}}
vpermq ymm30, ymm5, 212
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm18
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm5, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm5, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3968]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm14, ymm14, ymm14
vpermq ymm30, ymm6, 237
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpaddq ymm14 {{k2}}, ymm14, ymm18
vpaddq ymm14 {{k4}}, ymm14, QWORD PTR [rdi+2712]{{1to4}}
vpaddq ymm14 {{k5}}, ymm14, ymm16
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm16
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [rdi+3976]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+1368]{{1to4}}
vpermq ymm30, ymm6, 212
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm18
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm6, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm6, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+4000]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm15, ymm15, ymm15
vpermq ymm30, ymm7, 237
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpaddq ymm15 {{k2}}, ymm15, ymm18
vpaddq ymm15 {{k4}}, ymm15, QWORD PTR [rdi+2744]{{1to4}}
vpaddq ymm15 {{k5}}, ymm15, ymm16
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm16
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [rdi+4008]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [rdi+1400]{{1to4}}
vpermq ymm30, ymm7, 212
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, ymm18
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm7, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k4}}, ymm21, ymm30
vmovdqa64 ymm7, ymm21
call {vg_p384_mulni_ifma}
mov eax, 10
kmovw k6, eax
mov eax, 3
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm8, ymm8, ymm8
vpermq ymm30, ymm0, 229
vpaddq ymm8 {{k2}}, ymm8, ymm30
vpaddq ymm8 {{k2}}, ymm8, ymm18
vpaddq ymm8 {{k6}}, ymm8, QWORD PTR [rdi+2264]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, QWORD PTR [rdi+2776]{{1to4}}
vpermq ymm30, ymm0, 230
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm0, 237
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k4}}, ymm21, ymm16
vpermq ymm30, ymm0, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm0, 230
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm0, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm9, ymm9, ymm9
vpermq ymm30, ymm1, 229
vpaddq ymm9 {{k2}}, ymm9, ymm30
vpaddq ymm9 {{k2}}, ymm9, ymm18
vpaddq ymm9 {{k6}}, ymm9, QWORD PTR [rdi+2296]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, QWORD PTR [rdi+2808]{{1to4}}
vpermq ymm30, ymm1, 230
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm1, 237
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k4}}, ymm21, ymm16
vpermq ymm30, ymm1, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm1, 230
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm1, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm10, ymm10, ymm10
vpermq ymm30, ymm2, 229
vpaddq ymm10 {{k2}}, ymm10, ymm30
vpaddq ymm10 {{k2}}, ymm10, ymm18
vpaddq ymm10 {{k6}}, ymm10, QWORD PTR [rdi+2328]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, QWORD PTR [rdi+2840]{{1to4}}
vpermq ymm30, ymm2, 230
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm2, 237
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k4}}, ymm21, ymm16
vpermq ymm30, ymm2, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm2, 230
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm2, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm11, ymm11, ymm11
vpermq ymm30, ymm3, 229
vpaddq ymm11 {{k2}}, ymm11, ymm30
vpaddq ymm11 {{k2}}, ymm11, ymm18
vpaddq ymm11 {{k6}}, ymm11, QWORD PTR [rdi+2360]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, QWORD PTR [rdi+2872]{{1to4}}
vpermq ymm30, ymm3, 230
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm3, 237
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k4}}, ymm21, ymm16
vpermq ymm30, ymm3, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm3, 230
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm3, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm12, ymm12, ymm12
vpermq ymm30, ymm4, 229
vpaddq ymm12 {{k2}}, ymm12, ymm30
vpaddq ymm12 {{k2}}, ymm12, ymm18
vpaddq ymm12 {{k6}}, ymm12, QWORD PTR [rdi+2392]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, QWORD PTR [rdi+2904]{{1to4}}
vpermq ymm30, ymm4, 230
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm4, 237
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k4}}, ymm21, ymm16
vpermq ymm30, ymm4, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm4, 230
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm4, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm13, ymm13, ymm13
vpermq ymm30, ymm5, 229
vpaddq ymm13 {{k2}}, ymm13, ymm30
vpaddq ymm13 {{k2}}, ymm13, ymm18
vpaddq ymm13 {{k6}}, ymm13, QWORD PTR [rdi+2424]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, QWORD PTR [rdi+2936]{{1to4}}
vpermq ymm30, ymm5, 230
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm5, 237
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k4}}, ymm21, ymm16
vpermq ymm30, ymm5, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm5, 230
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm5, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm14, ymm14, ymm14
vpermq ymm30, ymm6, 229
vpaddq ymm14 {{k2}}, ymm14, ymm30
vpaddq ymm14 {{k2}}, ymm14, ymm18
vpaddq ymm14 {{k6}}, ymm14, QWORD PTR [rdi+2456]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, QWORD PTR [rdi+2968]{{1to4}}
vpermq ymm30, ymm6, 230
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm6, 237
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k4}}, ymm21, ymm16
vpermq ymm30, ymm6, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm6, 230
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm6, ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm15, ymm15, ymm15
vpermq ymm30, ymm7, 229
vpaddq ymm15 {{k2}}, ymm15, ymm30
vpaddq ymm15 {{k2}}, ymm15, ymm18
vpaddq ymm15 {{k6}}, ymm15, QWORD PTR [rdi+2488]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, QWORD PTR [rdi+3000]{{1to4}}
vpermq ymm30, ymm7, 230
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm7, 237
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm18
vpaddq ymm21 {{k4}}, ymm21, ymm16
vpermq ymm30, ymm7, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpaddq ymm21 {{k5}}, ymm21, ymm17
vpermq ymm30, ymm7, 230
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqa64 ymm7, ymm21
lea rdx, QWORD PTR [rdi+2496]
call {vg_p384_mulrm_ifma}
mov eax, 6
kmovw k6, eax
mov eax, 5
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 8
26:
vmovdqu64 ymm16, YMMWORD PTR [r11+2496]
vmovdqu64 ymm17, YMMWORD PTR [r11+3008]
vmovdqu64 ymm18, YMMWORD PTR [r11+640]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [r11+2504]{{1to4}}
vpaddq ymm19 {{k7}}, ymm19, ymm18
vpermq ymm30, ymm17, 216
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpermq ymm30, ymm16, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm19 {{k5}}, ymm19, ymm30
vpsubq ymm19 {{k2}}, ymm19, QWORD PTR [r11+2512]{{1to4}}
vpsubq ymm19 {{k4}}, ymm19, ymm17
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, QWORD PTR [r11+2504]{{1to4}}
vpaddq ymm20 {{k5}}, ymm20, QWORD PTR [r11+2520]{{1to4}}
vpaddq ymm20 {{k2}}, ymm20, ymm18
vpermq ymm30, ymm16, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [r11+2512]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+2240], ymm16
vmovdqu64 YMMWORD PTR [r11+2752], ymm19
vmovdqu64 YMMWORD PTR [r11+384], ymm20
add r11, 32
sub rcx, 1
jne 26b
lea r8, QWORD PTR [rdi+2752]
lea r9, QWORD PTR [rdi+384]
call {vg_p384_mulmr_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 7
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3776]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm19, YMMWORD PTR [rdi+640]
vpxorq ymm8, ymm8, ymm8
vpermq ymm30, ymm0, 200
vpaddq ymm8 {{k7}}, ymm8, ymm30
vpaddq ymm8 {{k6}}, ymm8, ymm19
vpermq ymm30, ymm0, 244
vpaddq ymm8 {{k4}}, ymm8, ymm30
vpaddq ymm8 {{k5}}, ymm8, ymm17
vpermq ymm30, ymm0, 230
vpsubq ymm8 {{k6}}, ymm8, ymm30
vpermq ymm30, ymm0, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8 {{k2}}, ymm8, ymm30
vpermq ymm30, ymm0, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm8 {{k4}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2248]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [rdi+2256]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, ymm19
vpermq ymm30, ymm0, 196
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpaddq ymm22 {{k5}}, ymm22, ymm18
vpsubq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2256]{{1to4}}
vpsubq ymm22 {{k4}}, ymm22, ymm0
vpermq ymm30, ymm0, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm0, 244
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqa64 ymm0, ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3808]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm19, YMMWORD PTR [rdi+672]
vpxorq ymm9, ymm9, ymm9
vpermq ymm30, ymm1, 200
vpaddq ymm9 {{k7}}, ymm9, ymm30
vpaddq ymm9 {{k6}}, ymm9, ymm19
vpermq ymm30, ymm1, 244
vpaddq ymm9 {{k4}}, ymm9, ymm30
vpaddq ymm9 {{k5}}, ymm9, ymm17
vpermq ymm30, ymm1, 230
vpsubq ymm9 {{k6}}, ymm9, ymm30
vpermq ymm30, ymm1, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9 {{k2}}, ymm9, ymm30
vpermq ymm30, ymm1, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm9 {{k4}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2280]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [rdi+2288]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, ymm19
vpermq ymm30, ymm1, 196
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpaddq ymm22 {{k5}}, ymm22, ymm18
vpsubq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2288]{{1to4}}
vpsubq ymm22 {{k4}}, ymm22, ymm1
vpermq ymm30, ymm1, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm1, 244
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqa64 ymm1, ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3840]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm19, YMMWORD PTR [rdi+704]
vpxorq ymm10, ymm10, ymm10
vpermq ymm30, ymm2, 200
vpaddq ymm10 {{k7}}, ymm10, ymm30
vpaddq ymm10 {{k6}}, ymm10, ymm19
vpermq ymm30, ymm2, 244
vpaddq ymm10 {{k4}}, ymm10, ymm30
vpaddq ymm10 {{k5}}, ymm10, ymm17
vpermq ymm30, ymm2, 230
vpsubq ymm10 {{k6}}, ymm10, ymm30
vpermq ymm30, ymm2, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10 {{k2}}, ymm10, ymm30
vpermq ymm30, ymm2, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm10 {{k4}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2312]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [rdi+2320]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, ymm19
vpermq ymm30, ymm2, 196
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpaddq ymm22 {{k5}}, ymm22, ymm18
vpsubq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2320]{{1to4}}
vpsubq ymm22 {{k4}}, ymm22, ymm2
vpermq ymm30, ymm2, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm2, 244
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqa64 ymm2, ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3872]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm19, YMMWORD PTR [rdi+736]
vpxorq ymm11, ymm11, ymm11
vpermq ymm30, ymm3, 200
vpaddq ymm11 {{k7}}, ymm11, ymm30
vpaddq ymm11 {{k6}}, ymm11, ymm19
vpermq ymm30, ymm3, 244
vpaddq ymm11 {{k4}}, ymm11, ymm30
vpaddq ymm11 {{k5}}, ymm11, ymm17
vpermq ymm30, ymm3, 230
vpsubq ymm11 {{k6}}, ymm11, ymm30
vpermq ymm30, ymm3, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11 {{k2}}, ymm11, ymm30
vpermq ymm30, ymm3, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm11 {{k4}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2344]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [rdi+2352]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, ymm19
vpermq ymm30, ymm3, 196
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpaddq ymm22 {{k5}}, ymm22, ymm18
vpsubq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2352]{{1to4}}
vpsubq ymm22 {{k4}}, ymm22, ymm3
vpermq ymm30, ymm3, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm3, 244
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqa64 ymm3, ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3904]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm19, YMMWORD PTR [rdi+768]
vpxorq ymm12, ymm12, ymm12
vpermq ymm30, ymm4, 200
vpaddq ymm12 {{k7}}, ymm12, ymm30
vpaddq ymm12 {{k6}}, ymm12, ymm19
vpermq ymm30, ymm4, 244
vpaddq ymm12 {{k4}}, ymm12, ymm30
vpaddq ymm12 {{k5}}, ymm12, ymm17
vpermq ymm30, ymm4, 230
vpsubq ymm12 {{k6}}, ymm12, ymm30
vpermq ymm30, ymm4, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12 {{k2}}, ymm12, ymm30
vpermq ymm30, ymm4, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm12 {{k4}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2376]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [rdi+2384]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, ymm19
vpermq ymm30, ymm4, 196
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpaddq ymm22 {{k5}}, ymm22, ymm18
vpsubq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2384]{{1to4}}
vpsubq ymm22 {{k4}}, ymm22, ymm4
vpermq ymm30, ymm4, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm4, 244
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqa64 ymm4, ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3936]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm19, YMMWORD PTR [rdi+800]
vpxorq ymm13, ymm13, ymm13
vpermq ymm30, ymm5, 200
vpaddq ymm13 {{k7}}, ymm13, ymm30
vpaddq ymm13 {{k6}}, ymm13, ymm19
vpermq ymm30, ymm5, 244
vpaddq ymm13 {{k4}}, ymm13, ymm30
vpaddq ymm13 {{k5}}, ymm13, ymm17
vpermq ymm30, ymm5, 230
vpsubq ymm13 {{k6}}, ymm13, ymm30
vpermq ymm30, ymm5, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13 {{k2}}, ymm13, ymm30
vpermq ymm30, ymm5, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm13 {{k4}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2408]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [rdi+2416]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, ymm19
vpermq ymm30, ymm5, 196
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpaddq ymm22 {{k5}}, ymm22, ymm18
vpsubq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2416]{{1to4}}
vpsubq ymm22 {{k4}}, ymm22, ymm5
vpermq ymm30, ymm5, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm5, 244
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqa64 ymm5, ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3968]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm19, YMMWORD PTR [rdi+832]
vpxorq ymm14, ymm14, ymm14
vpermq ymm30, ymm6, 200
vpaddq ymm14 {{k7}}, ymm14, ymm30
vpaddq ymm14 {{k6}}, ymm14, ymm19
vpermq ymm30, ymm6, 244
vpaddq ymm14 {{k4}}, ymm14, ymm30
vpaddq ymm14 {{k5}}, ymm14, ymm17
vpermq ymm30, ymm6, 230
vpsubq ymm14 {{k6}}, ymm14, ymm30
vpermq ymm30, ymm6, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14 {{k2}}, ymm14, ymm30
vpermq ymm30, ymm6, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm14 {{k4}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2440]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [rdi+2448]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, ymm19
vpermq ymm30, ymm6, 196
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpaddq ymm22 {{k5}}, ymm22, ymm18
vpsubq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2448]{{1to4}}
vpsubq ymm22 {{k4}}, ymm22, ymm6
vpermq ymm30, ymm6, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm6, 244
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqa64 ymm6, ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+4000]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm19, YMMWORD PTR [rdi+864]
vpxorq ymm15, ymm15, ymm15
vpermq ymm30, ymm7, 200
vpaddq ymm15 {{k7}}, ymm15, ymm30
vpaddq ymm15 {{k6}}, ymm15, ymm19
vpermq ymm30, ymm7, 244
vpaddq ymm15 {{k4}}, ymm15, ymm30
vpaddq ymm15 {{k5}}, ymm15, ymm17
vpermq ymm30, ymm7, 230
vpsubq ymm15 {{k6}}, ymm15, ymm30
vpermq ymm30, ymm7, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15 {{k2}}, ymm15, ymm30
vpermq ymm30, ymm7, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm15 {{k4}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2472]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [rdi+2480]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, ymm19
vpermq ymm30, ymm7, 196
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpaddq ymm22 {{k5}}, ymm22, ymm18
vpsubq ymm22 {{k2}}, ymm22, QWORD PTR [rdi+2480]{{1to4}}
vpsubq ymm22 {{k4}}, ymm22, ymm7
vpermq ymm30, ymm7, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm7, 244
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqa64 ymm7, ymm22
lea rdx, QWORD PTR [rdi+2240]
call {vg_p384_mulrm_ifma}
mov eax, 7
kmovw k6, eax
mov eax, 13
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 8
27:
vmovdqu64 ymm16, YMMWORD PTR [r11+2240]
vmovdqu64 ymm17, YMMWORD PTR [r11+2496]
vmovdqu64 ymm18, YMMWORD PTR [r11+3008]
vmovdqu64 ymm19, YMMWORD PTR [r11+896]
vmovdqu64 ymm20, YMMWORD PTR [r11+640]
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm17
vpaddq ymm21 {{k6}}, ymm21, ymm20
vpaddq ymm21 {{k4}}, ymm21, QWORD PTR [r11+3016]{{1to4}}
vpermq ymm30, ymm16, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k5}}, ymm21, ymm30
vpsubq ymm21 {{k2}}, ymm21, QWORD PTR [r11+2512]{{1to4}}
vpermq ymm30, ymm17, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k2}}, ymm21, ymm30
vpermq ymm30, ymm16, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm21 {{k3}}, ymm21, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm21 {{k3}}, ymm21, ymm30
vpsubq ymm21 {{k4}}, ymm21, ymm18
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k7}}, ymm22, ymm19
vpermq ymm30, ymm16, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm22 {{k3}}, ymm22, ymm30
vmovdqu64 YMMWORD PTR [r11+3776], ymm21
vmovdqu64 YMMWORD PTR [r11+896], ymm22
add r11, 32
sub rcx, 1
jne 27b
ret"#,
        vg_p384_mulmm_ifma = sym self::vg_p384_mulmm_ifma,
        vg_p384_mulmr_ifma = sym self::vg_p384_mulmr_ifma,
        vg_p384_mulni_ifma = sym self::vg_p384_mulni_ifma,
        vg_p384_mulrm_ifma = sym self::vg_p384_mulrm_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_chain_win1_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
vpermq ymm19, ymm16, 100
vpermq ymm20, ymm17, 100
vpermq ymm21, ymm18, 100
vmovdqu64 YMMWORD PTR [rdi+1152], ymm19
vmovdqu64 YMMWORD PTR [rdi+1664], ymm20
vmovdqu64 YMMWORD PTR [rdi+1920], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
vpermq ymm19, ymm16, 100
vpermq ymm20, ymm17, 100
vpermq ymm21, ymm18, 100
vmovdqu64 YMMWORD PTR [rdi+1184], ymm19
vmovdqu64 YMMWORD PTR [rdi+1696], ymm20
vmovdqu64 YMMWORD PTR [rdi+1952], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
vpermq ymm19, ymm16, 100
vpermq ymm20, ymm17, 100
vpermq ymm21, ymm18, 100
vmovdqu64 YMMWORD PTR [rdi+1216], ymm19
vmovdqu64 YMMWORD PTR [rdi+1728], ymm20
vmovdqu64 YMMWORD PTR [rdi+1984], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
vpermq ymm19, ymm16, 100
vpermq ymm20, ymm17, 100
vpermq ymm21, ymm18, 100
vmovdqu64 YMMWORD PTR [rdi+1248], ymm19
vmovdqu64 YMMWORD PTR [rdi+1760], ymm20
vmovdqu64 YMMWORD PTR [rdi+2016], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
vpermq ymm19, ymm16, 100
vpermq ymm20, ymm17, 100
vpermq ymm21, ymm18, 100
vmovdqu64 YMMWORD PTR [rdi+1280], ymm19
vmovdqu64 YMMWORD PTR [rdi+1792], ymm20
vmovdqu64 YMMWORD PTR [rdi+2048], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
vpermq ymm19, ymm16, 100
vpermq ymm20, ymm17, 100
vpermq ymm21, ymm18, 100
vmovdqu64 YMMWORD PTR [rdi+1312], ymm19
vmovdqu64 YMMWORD PTR [rdi+1824], ymm20
vmovdqu64 YMMWORD PTR [rdi+2080], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
vpermq ymm19, ymm16, 100
vpermq ymm20, ymm17, 100
vpermq ymm21, ymm18, 100
vmovdqu64 YMMWORD PTR [rdi+1344], ymm19
vmovdqu64 YMMWORD PTR [rdi+1856], ymm20
vmovdqu64 YMMWORD PTR [rdi+2112], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
vpermq ymm19, ymm16, 100
vpermq ymm20, ymm17, 100
vpermq ymm21, ymm18, 100
vmovdqu64 YMMWORD PTR [rdi+1376], ymm19
vmovdqu64 YMMWORD PTR [rdi+1888], ymm20
vmovdqu64 YMMWORD PTR [rdi+2144], ymm21
call {vg_p384_chain_win_ifma}
ret"#,
        vg_p384_chain_win_ifma = sym self::vg_p384_chain_win_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_chain_win0_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
vpermq ymm19, ymm16, 36
vpermq ymm20, ymm17, 36
vpermq ymm21, ymm18, 36
vmovdqu64 YMMWORD PTR [rdi+1152], ymm19
vmovdqu64 YMMWORD PTR [rdi+1664], ymm20
vmovdqu64 YMMWORD PTR [rdi+1920], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
vpermq ymm19, ymm16, 36
vpermq ymm20, ymm17, 36
vpermq ymm21, ymm18, 36
vmovdqu64 YMMWORD PTR [rdi+1184], ymm19
vmovdqu64 YMMWORD PTR [rdi+1696], ymm20
vmovdqu64 YMMWORD PTR [rdi+1952], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
vpermq ymm19, ymm16, 36
vpermq ymm20, ymm17, 36
vpermq ymm21, ymm18, 36
vmovdqu64 YMMWORD PTR [rdi+1216], ymm19
vmovdqu64 YMMWORD PTR [rdi+1728], ymm20
vmovdqu64 YMMWORD PTR [rdi+1984], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
vpermq ymm19, ymm16, 36
vpermq ymm20, ymm17, 36
vpermq ymm21, ymm18, 36
vmovdqu64 YMMWORD PTR [rdi+1248], ymm19
vmovdqu64 YMMWORD PTR [rdi+1760], ymm20
vmovdqu64 YMMWORD PTR [rdi+2016], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
vpermq ymm19, ymm16, 36
vpermq ymm20, ymm17, 36
vpermq ymm21, ymm18, 36
vmovdqu64 YMMWORD PTR [rdi+1280], ymm19
vmovdqu64 YMMWORD PTR [rdi+1792], ymm20
vmovdqu64 YMMWORD PTR [rdi+2048], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
vpermq ymm19, ymm16, 36
vpermq ymm20, ymm17, 36
vpermq ymm21, ymm18, 36
vmovdqu64 YMMWORD PTR [rdi+1312], ymm19
vmovdqu64 YMMWORD PTR [rdi+1824], ymm20
vmovdqu64 YMMWORD PTR [rdi+2080], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
vpermq ymm19, ymm16, 36
vpermq ymm20, ymm17, 36
vpermq ymm21, ymm18, 36
vmovdqu64 YMMWORD PTR [rdi+1344], ymm19
vmovdqu64 YMMWORD PTR [rdi+1856], ymm20
vmovdqu64 YMMWORD PTR [rdi+2112], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
vpermq ymm19, ymm16, 36
vpermq ymm20, ymm17, 36
vpermq ymm21, ymm18, 36
vmovdqu64 YMMWORD PTR [rdi+1376], ymm19
vmovdqu64 YMMWORD PTR [rdi+1888], ymm20
vmovdqu64 YMMWORD PTR [rdi+2144], ymm21
call {vg_p384_chain_win_ifma}
ret"#,
        vg_p384_chain_win_ifma = sym self::vg_p384_chain_win_ifma,
    )
}
