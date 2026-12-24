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
        r#"vpbroadcastq ymm0, QWORD PTR [rdi+4096]
vpbroadcastq ymm1, QWORD PTR [rdi+4128]
vpbroadcastq ymm2, QWORD PTR [rdi+4160]
vpbroadcastq ymm3, QWORD PTR [rdi+4192]
vpbroadcastq ymm4, QWORD PTR [rdi+4224]
vpbroadcastq ymm5, QWORD PTR [rdi+4256]
vpbroadcastq ymm6, QWORD PTR [rdi+4288]
vpbroadcastq ymm7, QWORD PTR [rdi+4320]
movzx eax, BYTE PTR [rdi+3296]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4352]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4384]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4416]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4448]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4480]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4512]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4544]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4576]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3297]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4608]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4640]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4672]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4704]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4736]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4768]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4800]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4832]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3298]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4864]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4896]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4928]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4960]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4992]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5024]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5056]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5088]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3299]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5120]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5152]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5184]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5216]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5248]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5280]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5312]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5344]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3300]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5376]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5408]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5440]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5472]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5504]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5536]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5568]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5600]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3301]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5632]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5664]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5696]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5728]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5760]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5792]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5824]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5856]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3302]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5888]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5920]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5952]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5984]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6016]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6048]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6080]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6112]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
vmovdqu64 YMMWORD PTR [rdi+1152], ymm0
vmovdqu64 YMMWORD PTR [rdi+1184], ymm1
vmovdqu64 YMMWORD PTR [rdi+1216], ymm2
vmovdqu64 YMMWORD PTR [rdi+1248], ymm3
vmovdqu64 YMMWORD PTR [rdi+1280], ymm4
vmovdqu64 YMMWORD PTR [rdi+1312], ymm5
vmovdqu64 YMMWORD PTR [rdi+1344], ymm6
vmovdqu64 YMMWORD PTR [rdi+1376], ymm7
vpbroadcastq ymm0, QWORD PTR [rdi+4104]
vpbroadcastq ymm1, QWORD PTR [rdi+4136]
vpbroadcastq ymm2, QWORD PTR [rdi+4168]
vpbroadcastq ymm3, QWORD PTR [rdi+4200]
vpbroadcastq ymm4, QWORD PTR [rdi+4232]
vpbroadcastq ymm5, QWORD PTR [rdi+4264]
vpbroadcastq ymm6, QWORD PTR [rdi+4296]
vpbroadcastq ymm7, QWORD PTR [rdi+4328]
movzx eax, BYTE PTR [rdi+3304]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4360]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4392]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4424]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4456]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4488]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4520]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4552]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4584]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3305]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4616]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4648]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4680]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4712]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4744]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4776]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4808]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4840]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3306]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4872]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4904]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4936]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4968]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5000]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5032]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5064]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5096]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3307]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5128]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5160]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5192]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5224]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5256]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5288]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5320]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5352]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3308]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5384]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5416]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5448]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5480]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5512]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5544]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5576]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5608]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3309]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5640]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5672]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5704]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5736]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5768]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5800]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5832]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5864]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3310]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5896]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5928]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5960]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5992]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6024]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6056]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6088]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6120]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3520]
vpaddq ymm18, ymm0, ymm17
vpsubq ymm18, ymm18, ymm16
vpaddq ymm19, ymm16, ymm0
vmovdqu64 YMMWORD PTR [rdi+1152], ymm18
vmovdqu64 YMMWORD PTR [rdi+1664], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3552]
vpaddq ymm18, ymm1, ymm17
vpsubq ymm18, ymm18, ymm16
vpaddq ymm19, ymm16, ymm1
vmovdqu64 YMMWORD PTR [rdi+1184], ymm18
vmovdqu64 YMMWORD PTR [rdi+1696], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3584]
vpaddq ymm18, ymm2, ymm17
vpsubq ymm18, ymm18, ymm16
vpaddq ymm19, ymm16, ymm2
vmovdqu64 YMMWORD PTR [rdi+1216], ymm18
vmovdqu64 YMMWORD PTR [rdi+1728], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3616]
vpaddq ymm18, ymm3, ymm17
vpsubq ymm18, ymm18, ymm16
vpaddq ymm19, ymm16, ymm3
vmovdqu64 YMMWORD PTR [rdi+1248], ymm18
vmovdqu64 YMMWORD PTR [rdi+1760], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3648]
vpaddq ymm18, ymm4, ymm17
vpsubq ymm18, ymm18, ymm16
vpaddq ymm19, ymm16, ymm4
vmovdqu64 YMMWORD PTR [rdi+1280], ymm18
vmovdqu64 YMMWORD PTR [rdi+1792], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3680]
vpaddq ymm18, ymm5, ymm17
vpsubq ymm18, ymm18, ymm16
vpaddq ymm19, ymm16, ymm5
vmovdqu64 YMMWORD PTR [rdi+1312], ymm18
vmovdqu64 YMMWORD PTR [rdi+1824], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3712]
vpaddq ymm18, ymm6, ymm17
vpsubq ymm18, ymm18, ymm16
vpaddq ymm19, ymm16, ymm6
vmovdqu64 YMMWORD PTR [rdi+1344], ymm18
vmovdqu64 YMMWORD PTR [rdi+1856], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3744]
vpaddq ymm18, ymm7, ymm17
vpsubq ymm18, ymm18, ymm16
vpaddq ymm19, ymm16, ymm7
vmovdqu64 YMMWORD PTR [rdi+1376], ymm18
vmovdqu64 YMMWORD PTR [rdi+1888], ymm19
vpbroadcastq ymm0, QWORD PTR [rdi+4112]
vpbroadcastq ymm1, QWORD PTR [rdi+4144]
vpbroadcastq ymm2, QWORD PTR [rdi+4176]
vpbroadcastq ymm3, QWORD PTR [rdi+4208]
vpbroadcastq ymm4, QWORD PTR [rdi+4240]
vpbroadcastq ymm5, QWORD PTR [rdi+4272]
vpbroadcastq ymm6, QWORD PTR [rdi+4304]
vpbroadcastq ymm7, QWORD PTR [rdi+4336]
movzx eax, BYTE PTR [rdi+3312]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4368]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4400]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4432]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4464]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4496]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4528]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4560]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4592]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3313]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4624]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4656]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4688]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4720]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4752]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4784]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4816]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4848]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3314]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4880]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4912]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4944]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4976]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5008]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5040]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5072]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5104]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3315]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5136]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5168]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5200]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5232]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5264]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5296]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5328]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5360]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3316]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5392]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5424]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5456]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5488]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5520]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5552]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5584]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5616]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3317]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5648]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5680]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5712]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5744]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5776]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5808]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5840]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5872]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3318]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5904]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5936]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5968]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6000]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6032]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6064]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6096]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6128]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
vpbroadcastq ymm0, QWORD PTR [rdi+4120]
vpbroadcastq ymm1, QWORD PTR [rdi+4152]
vpbroadcastq ymm2, QWORD PTR [rdi+4184]
vpbroadcastq ymm3, QWORD PTR [rdi+4216]
vpbroadcastq ymm4, QWORD PTR [rdi+4248]
vpbroadcastq ymm5, QWORD PTR [rdi+4280]
vpbroadcastq ymm6, QWORD PTR [rdi+4312]
vpbroadcastq ymm7, QWORD PTR [rdi+4344]
movzx eax, BYTE PTR [rdi+3320]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4376]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4408]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4440]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4472]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4504]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4536]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4568]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4600]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3321]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4632]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4664]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4696]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4728]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4760]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4792]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4824]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4856]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3322]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+4888]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4920]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4952]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+4984]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5016]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5048]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5080]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5112]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3323]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5144]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5176]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5208]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5240]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5272]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5304]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5336]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5368]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3324]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5400]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5432]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5464]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5496]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5528]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5560]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5592]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5624]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3325]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5656]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5688]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5720]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5752]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5784]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5816]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5848]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5880]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3326]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+5912]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5944]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+5976]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6008]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6040]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6072]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6104]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6136]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm19, ymm17
vpaddq ymm8, ymm0, ymm18
vpsubq ymm8, ymm8, ymm16
vpermq ymm21, ymm8, 228
vpaddq ymm22, ymm16, ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 YMMWORD PTR [rdi+1920], ymm21
vmovdqu64 YMMWORD PTR [rdi+2240], ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm19, ymm17
vpaddq ymm9, ymm1, ymm18
vpsubq ymm9, ymm9, ymm16
vpermq ymm21, ymm9, 228
vpaddq ymm22, ymm16, ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 YMMWORD PTR [rdi+1952], ymm21
vmovdqu64 YMMWORD PTR [rdi+2272], ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm19, ymm17
vpaddq ymm10, ymm2, ymm18
vpsubq ymm10, ymm10, ymm16
vpermq ymm21, ymm10, 228
vpaddq ymm22, ymm16, ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 YMMWORD PTR [rdi+1984], ymm21
vmovdqu64 YMMWORD PTR [rdi+2304], ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm19, ymm17
vpaddq ymm11, ymm3, ymm18
vpsubq ymm11, ymm11, ymm16
vpermq ymm21, ymm11, 228
vpaddq ymm22, ymm16, ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 YMMWORD PTR [rdi+2016], ymm21
vmovdqu64 YMMWORD PTR [rdi+2336], ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm19, ymm17
vpaddq ymm12, ymm4, ymm18
vpsubq ymm12, ymm12, ymm16
vpermq ymm21, ymm12, 228
vpaddq ymm22, ymm16, ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 YMMWORD PTR [rdi+2048], ymm21
vmovdqu64 YMMWORD PTR [rdi+2368], ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm19, ymm17
vpaddq ymm13, ymm5, ymm18
vpsubq ymm13, ymm13, ymm16
vpermq ymm21, ymm13, 228
vpaddq ymm22, ymm16, ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 YMMWORD PTR [rdi+2080], ymm21
vmovdqu64 YMMWORD PTR [rdi+2400], ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm19, ymm17
vpaddq ymm14, ymm6, ymm18
vpsubq ymm14, ymm14, ymm16
vpermq ymm21, ymm14, 228
vpaddq ymm22, ymm16, ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 YMMWORD PTR [rdi+2112], ymm21
vmovdqu64 YMMWORD PTR [rdi+2432], ymm22
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm19, ymm17
vpaddq ymm15, ymm7, ymm18
vpsubq ymm15, ymm15, ymm16
vpermq ymm21, ymm15, 228
vpaddq ymm22, ymm16, ymm7
vmovdqa64 ymm7, ymm19
vmovdqu64 YMMWORD PTR [rdi+2144], ymm21
vmovdqu64 YMMWORD PTR [rdi+2464], ymm22
call {vg_p384_mulni_ifma}
vmovdqa64 ymm16, ymm0
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vmovdqa64 ymm0, ymm16
vmovdqa64 ymm16, ymm1
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vmovdqa64 ymm1, ymm16
vmovdqa64 ymm16, ymm2
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vmovdqa64 ymm2, ymm16
vmovdqa64 ymm16, ymm3
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vmovdqa64 ymm3, ymm16
vmovdqa64 ymm16, ymm4
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vmovdqa64 ymm4, ymm16
vmovdqa64 ymm16, ymm5
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vmovdqa64 ymm5, ymm16
vmovdqa64 ymm16, ymm6
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vmovdqa64 ymm6, ymm16
vmovdqa64 ymm16, ymm7
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
vmovdqa64 ymm7, ymm16
call {vg_p384_sqrni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqa64 ymm17, ymm0
vmovdqa64 ymm8, ymm16
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqa64 ymm0, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
vmovdqa64 ymm17, ymm1
vmovdqa64 ymm9, ymm16
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqa64 ymm1, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
vmovdqa64 ymm17, ymm2
vmovdqa64 ymm10, ymm16
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqa64 ymm2, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
vmovdqa64 ymm17, ymm3
vmovdqa64 ymm11, ymm16
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqa64 ymm3, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
vmovdqa64 ymm17, ymm4
vmovdqa64 ymm12, ymm16
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqa64 ymm4, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
vmovdqa64 ymm17, ymm5
vmovdqa64 ymm13, ymm16
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqa64 ymm5, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
vmovdqa64 ymm17, ymm6
vmovdqa64 ymm14, ymm16
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqa64 ymm6, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
vmovdqa64 ymm17, ymm7
vmovdqa64 ymm15, ymm16
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqa64 ymm7, ymm17
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm8, ymm16
vmovdqu64 YMMWORD PTR [rdi+1664], ymm0
vmovdqa64 ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm9, ymm16
vmovdqu64 YMMWORD PTR [rdi+1696], ymm1
vmovdqa64 ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm10, ymm16
vmovdqu64 YMMWORD PTR [rdi+1728], ymm2
vmovdqa64 ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm11, ymm16
vmovdqu64 YMMWORD PTR [rdi+1760], ymm3
vmovdqa64 ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm12, ymm16
vmovdqu64 YMMWORD PTR [rdi+1792], ymm4
vmovdqa64 ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm13, ymm16
vmovdqu64 YMMWORD PTR [rdi+1824], ymm5
vmovdqa64 ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm14, ymm16
vmovdqu64 YMMWORD PTR [rdi+1856], ymm6
vmovdqa64 ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm15, ymm16
vmovdqu64 YMMWORD PTR [rdi+1888], ymm7
vmovdqa64 ymm7, ymm18
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm8, ymm16
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqa64 ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm9, ymm16
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqa64 ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm10, ymm16
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqa64 ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm11, ymm16
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqa64 ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm12, ymm16
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqa64 ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm13, ymm16
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqa64 ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm14, ymm16
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqa64 ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
vmovdqa64 ymm18, ymm17
vmovdqa64 ymm15, ymm16
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vmovdqa64 ymm7, ymm18
call {vg_p384_mulni_ifma}
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vpbroadcastq ymm0, QWORD PTR [rdi+6144]
vpbroadcastq ymm1, QWORD PTR [rdi+6176]
vpbroadcastq ymm2, QWORD PTR [rdi+6208]
vpbroadcastq ymm3, QWORD PTR [rdi+6240]
vpbroadcastq ymm4, QWORD PTR [rdi+6272]
vpbroadcastq ymm5, QWORD PTR [rdi+6304]
vpbroadcastq ymm6, QWORD PTR [rdi+6336]
vpbroadcastq ymm7, QWORD PTR [rdi+6368]
movzx eax, BYTE PTR [rdi+3296]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6400]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6432]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6464]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6496]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6528]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6560]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6592]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6624]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3297]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6656]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6688]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6720]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6752]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6784]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6816]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6848]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6880]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3298]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6912]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6944]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6976]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7008]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7040]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7072]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7104]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7136]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3299]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7168]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7200]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7232]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7264]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7296]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7328]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7360]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7392]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3300]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7424]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7456]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7488]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7520]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7552]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7584]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7616]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7648]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3301]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7680]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7712]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7744]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7776]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7808]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7840]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7872]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7904]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3302]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7936]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7968]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8000]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8032]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8064]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8096]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8128]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8160]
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
movzx eax, BYTE PTR [rdi+3303]
kmovw k1, eax
vpblendmq zmm0 {{k1}}, zmm9, zmm0
vpblendmq zmm1 {{k1}}, zmm10, zmm1
vpblendmq zmm2 {{k1}}, zmm11, zmm2
vpblendmq zmm3 {{k1}}, zmm12, zmm3
vpblendmq zmm4 {{k1}}, zmm13, zmm4
vpblendmq zmm5 {{k1}}, zmm14, zmm5
vpblendmq zmm6 {{k1}}, zmm15, zmm6
vpblendmq zmm7 {{k1}}, zmm16, zmm7
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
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
vmovdqa64 ymm19, ymm0
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm8, ymm17
vpaddq ymm21, ymm16, ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 YMMWORD PTR [rdi+1920], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm19, ymm1
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm9, ymm17
vpaddq ymm21, ymm16, ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 YMMWORD PTR [rdi+1952], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm19, ymm2
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm10, ymm17
vpaddq ymm21, ymm16, ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 YMMWORD PTR [rdi+1984], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm19, ymm3
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm11, ymm17
vpaddq ymm21, ymm16, ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 YMMWORD PTR [rdi+2016], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm19, ymm4
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm12, ymm17
vpaddq ymm21, ymm16, ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 YMMWORD PTR [rdi+2048], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm19, ymm5
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm13, ymm17
vpaddq ymm21, ymm16, ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 YMMWORD PTR [rdi+2080], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm19, ymm6
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm14, ymm17
vpaddq ymm21, ymm16, ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 YMMWORD PTR [rdi+2112], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm19, ymm7
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm15, ymm17
vpaddq ymm21, ymm16, ymm7
vmovdqa64 ymm7, ymm19
vmovdqu64 YMMWORD PTR [rdi+2144], ymm21
call {vg_p384_mulni_ifma}
vmovdqa64 ymm16, ymm0
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqa64 ymm0, ymm16
vmovdqa64 ymm16, ymm1
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqa64 ymm1, ymm16
vmovdqa64 ymm16, ymm2
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqa64 ymm2, ymm16
vmovdqa64 ymm16, ymm3
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqa64 ymm3, ymm16
vmovdqa64 ymm16, ymm4
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqa64 ymm4, ymm16
vmovdqa64 ymm16, ymm5
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqa64 ymm5, ymm16
vmovdqa64 ymm16, ymm6
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqa64 ymm6, ymm16
vmovdqa64 ymm16, ymm7
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vmovdqa64 ymm7, ymm16
call {vg_p384_sqrni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm8, ymm19
vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm0, ymm21
vmovdqu64 YMMWORD PTR [rdi+2240], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm9, ymm19
vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm1, ymm21
vmovdqu64 YMMWORD PTR [rdi+2272], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm10, ymm19
vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm2, ymm21
vmovdqu64 YMMWORD PTR [rdi+2304], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm11, ymm19
vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm3, ymm21
vmovdqu64 YMMWORD PTR [rdi+2336], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm12, ymm19
vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm4, ymm21
vmovdqu64 YMMWORD PTR [rdi+2368], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm13, ymm19
vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm5, ymm21
vmovdqu64 YMMWORD PTR [rdi+2400], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm14, ymm19
vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm6, ymm21
vmovdqu64 YMMWORD PTR [rdi+2432], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm15, ymm19
vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm7, ymm21
vmovdqu64 YMMWORD PTR [rdi+2464], ymm24
call {vg_p384_mulni_ifma}
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vpbroadcastq ymm0, QWORD PTR [rdi+6160]
vpbroadcastq ymm1, QWORD PTR [rdi+6192]
vpbroadcastq ymm2, QWORD PTR [rdi+6224]
vpbroadcastq ymm3, QWORD PTR [rdi+6256]
vpbroadcastq ymm4, QWORD PTR [rdi+6288]
vpbroadcastq ymm5, QWORD PTR [rdi+6320]
vpbroadcastq ymm6, QWORD PTR [rdi+6352]
vpbroadcastq ymm7, QWORD PTR [rdi+6384]
movzx eax, BYTE PTR [rdi+3312]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6416]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6448]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6480]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6512]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6544]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6576]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6608]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6640]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3313]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6672]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6704]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6736]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6768]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6800]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6832]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6864]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6896]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3314]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+6928]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6960]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+6992]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7024]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7056]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7088]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7120]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7152]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3315]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7184]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7216]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7248]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7280]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7312]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7344]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7376]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7408]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3316]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7440]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7472]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7504]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7536]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7568]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7600]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7632]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7664]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3317]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7696]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7728]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7760]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7792]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7824]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7856]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7888]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7920]
vpblendmq zmm7 {{k1}}, zmm7, zmm8
movzx eax, BYTE PTR [rdi+3318]
kmovw k1, eax
vpbroadcastq ymm8, QWORD PTR [rdi+7952]
vpblendmq zmm0 {{k1}}, zmm0, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+7984]
vpblendmq zmm1 {{k1}}, zmm1, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8016]
vpblendmq zmm2 {{k1}}, zmm2, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8048]
vpblendmq zmm3 {{k1}}, zmm3, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8080]
vpblendmq zmm4 {{k1}}, zmm4, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8112]
vpblendmq zmm5 {{k1}}, zmm5, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8144]
vpblendmq zmm6 {{k1}}, zmm6, zmm8
vpbroadcastq ymm8, QWORD PTR [rdi+8176]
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
movzx eax, BYTE PTR [rdi+3319]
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
vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
vpaddq ymm19, ymm17, ymm16
vmovdqu64 YMMWORD PTR [rdi+3008], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1952]
vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
vpaddq ymm19, ymm17, ymm16
vmovdqu64 YMMWORD PTR [rdi+3040], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1984]
vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
vpaddq ymm19, ymm17, ymm16
vmovdqu64 YMMWORD PTR [rdi+3072], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2016]
vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
vpaddq ymm19, ymm17, ymm16
vmovdqu64 YMMWORD PTR [rdi+3104], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2048]
vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
vpaddq ymm19, ymm17, ymm16
vmovdqu64 YMMWORD PTR [rdi+3136], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2080]
vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
vpaddq ymm19, ymm17, ymm16
vmovdqu64 YMMWORD PTR [rdi+3168], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2112]
vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
vpaddq ymm19, ymm17, ymm16
vmovdqu64 YMMWORD PTR [rdi+3200], ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2144]
vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
vpaddq ymm19, ymm17, ymm16
vmovdqu64 YMMWORD PTR [rdi+3232], ymm19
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
vmovdqa64 ymm19, ymm0
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm8, ymm17
vpaddq ymm21, ymm16, ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 YMMWORD PTR [rdi+1152], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm19, ymm1
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm9, ymm17
vpaddq ymm21, ymm16, ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 YMMWORD PTR [rdi+1184], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm19, ymm2
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm10, ymm17
vpaddq ymm21, ymm16, ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 YMMWORD PTR [rdi+1216], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm19, ymm3
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm11, ymm17
vpaddq ymm21, ymm16, ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 YMMWORD PTR [rdi+1248], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm19, ymm4
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm12, ymm17
vpaddq ymm21, ymm16, ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 YMMWORD PTR [rdi+1280], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm19, ymm5
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm13, ymm17
vpaddq ymm21, ymm16, ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 YMMWORD PTR [rdi+1312], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm19, ymm6
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm14, ymm17
vpaddq ymm21, ymm16, ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 YMMWORD PTR [rdi+1344], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm19, ymm7
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vmovdqa64 ymm15, ymm17
vpaddq ymm21, ymm16, ymm7
vmovdqa64 ymm7, ymm19
vmovdqu64 YMMWORD PTR [rdi+1376], ymm21
call {vg_p384_mulni_ifma}
vmovdqa64 ymm16, ymm0
vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
vmovdqa64 ymm0, ymm16
vmovdqa64 ymm16, ymm1
vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
vmovdqa64 ymm1, ymm16
vmovdqa64 ymm16, ymm2
vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
vmovdqa64 ymm2, ymm16
vmovdqa64 ymm16, ymm3
vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
vmovdqa64 ymm3, ymm16
vmovdqa64 ymm16, ymm4
vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
vmovdqa64 ymm4, ymm16
vmovdqa64 ymm16, ymm5
vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
vmovdqa64 ymm5, ymm16
vmovdqa64 ymm16, ymm6
vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
vmovdqa64 ymm6, ymm16
vmovdqa64 ymm16, ymm7
vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
vmovdqa64 ymm7, ymm16
call {vg_p384_sqrni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm19, ymm16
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
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm8, ymm19
vmovdqu64 YMMWORD PTR [rdi+1152], ymm0
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm0, ymm21
vmovdqu64 YMMWORD PTR [rdi+1664], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm9, ymm19
vmovdqu64 YMMWORD PTR [rdi+1184], ymm1
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm1, ymm21
vmovdqu64 YMMWORD PTR [rdi+1696], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm10, ymm19
vmovdqu64 YMMWORD PTR [rdi+1216], ymm2
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm2, ymm21
vmovdqu64 YMMWORD PTR [rdi+1728], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm11, ymm19
vmovdqu64 YMMWORD PTR [rdi+1248], ymm3
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm3, ymm21
vmovdqu64 YMMWORD PTR [rdi+1760], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm12, ymm19
vmovdqu64 YMMWORD PTR [rdi+1280], ymm4
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm4, ymm21
vmovdqu64 YMMWORD PTR [rdi+1792], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm13, ymm19
vmovdqu64 YMMWORD PTR [rdi+1312], ymm5
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm5, ymm21
vmovdqu64 YMMWORD PTR [rdi+1824], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm14, ymm19
vmovdqu64 YMMWORD PTR [rdi+1344], ymm6
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm6, ymm21
vmovdqu64 YMMWORD PTR [rdi+1856], ymm24
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm19, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm21, ymm17
vmovdqa64 ymm15, ymm19
vmovdqu64 YMMWORD PTR [rdi+1376], ymm7
vpaddq ymm24, ymm16, ymm20
vpsubq ymm24, ymm24, ymm18
vmovdqa64 ymm7, ymm21
vmovdqu64 YMMWORD PTR [rdi+1888], ymm24
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm20, ymm17
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpermq ymm8, ymm20, 228
vpaddq ymm22, ymm16, ymm0
vpermq ymm23, ymm20, 228
vmovdqa64 ymm0, ymm20
vmovdqu64 YMMWORD PTR [rdi+1152], ymm22
vmovdqu64 YMMWORD PTR [rdi+1920], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm20, ymm17
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpermq ymm9, ymm20, 228
vpaddq ymm22, ymm16, ymm1
vpermq ymm23, ymm20, 228
vmovdqa64 ymm1, ymm20
vmovdqu64 YMMWORD PTR [rdi+1184], ymm22
vmovdqu64 YMMWORD PTR [rdi+1952], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm20, ymm17
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpermq ymm10, ymm20, 228
vpaddq ymm22, ymm16, ymm2
vpermq ymm23, ymm20, 228
vmovdqa64 ymm2, ymm20
vmovdqu64 YMMWORD PTR [rdi+1216], ymm22
vmovdqu64 YMMWORD PTR [rdi+1984], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm20, ymm17
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpermq ymm11, ymm20, 228
vpaddq ymm22, ymm16, ymm3
vpermq ymm23, ymm20, 228
vmovdqa64 ymm3, ymm20
vmovdqu64 YMMWORD PTR [rdi+1248], ymm22
vmovdqu64 YMMWORD PTR [rdi+2016], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm20, ymm17
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpermq ymm12, ymm20, 228
vpaddq ymm22, ymm16, ymm4
vpermq ymm23, ymm20, 228
vmovdqa64 ymm4, ymm20
vmovdqu64 YMMWORD PTR [rdi+1280], ymm22
vmovdqu64 YMMWORD PTR [rdi+2048], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm20, ymm17
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpermq ymm13, ymm20, 228
vpaddq ymm22, ymm16, ymm5
vpermq ymm23, ymm20, 228
vmovdqa64 ymm5, ymm20
vmovdqu64 YMMWORD PTR [rdi+1312], ymm22
vmovdqu64 YMMWORD PTR [rdi+2080], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm20, ymm17
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpermq ymm14, ymm20, 228
vpaddq ymm22, ymm16, ymm6
vpermq ymm23, ymm20, 228
vmovdqa64 ymm6, ymm20
vmovdqu64 YMMWORD PTR [rdi+1344], ymm22
vmovdqu64 YMMWORD PTR [rdi+2112], ymm23
vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm20, ymm17
vmovdqa64 ymm30, ymm19
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpermq ymm15, ymm20, 228
vpaddq ymm22, ymm16, ymm7
vpermq ymm23, ymm20, 228
vmovdqa64 ymm7, ymm20
vmovdqu64 YMMWORD PTR [rdi+1376], ymm22
vmovdqu64 YMMWORD PTR [rdi+2144], ymm23
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vpxorq ymm17, ymm17, ymm17
vpsllq ymm30, ymm0, 2
vpaddq ymm17, ymm17, ymm30
vmovdqa64 ymm8, ymm16
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqa64 ymm0, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vpxorq ymm17, ymm17, ymm17
vpsllq ymm30, ymm1, 2
vpaddq ymm17, ymm17, ymm30
vmovdqa64 ymm9, ymm16
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqa64 ymm1, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vpxorq ymm17, ymm17, ymm17
vpsllq ymm30, ymm2, 2
vpaddq ymm17, ymm17, ymm30
vmovdqa64 ymm10, ymm16
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqa64 ymm2, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vpxorq ymm17, ymm17, ymm17
vpsllq ymm30, ymm3, 2
vpaddq ymm17, ymm17, ymm30
vmovdqa64 ymm11, ymm16
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqa64 ymm3, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vpxorq ymm17, ymm17, ymm17
vpsllq ymm30, ymm4, 2
vpaddq ymm17, ymm17, ymm30
vmovdqa64 ymm12, ymm16
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqa64 ymm4, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vpxorq ymm17, ymm17, ymm17
vpsllq ymm30, ymm5, 2
vpaddq ymm17, ymm17, ymm30
vmovdqa64 ymm13, ymm16
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqa64 ymm5, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vpxorq ymm17, ymm17, ymm17
vpsllq ymm30, ymm6, 2
vpaddq ymm17, ymm17, ymm30
vmovdqa64 ymm14, ymm16
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqa64 ymm6, ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vpxorq ymm17, ymm17, ymm17
vpsllq ymm30, ymm7, 2
vpaddq ymm17, ymm17, ymm30
vmovdqa64 ymm15, ymm16
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqa64 ymm7, ymm17
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2240]
vpaddq ymm19, ymm18, ymm17
vpxorq ymm8, ymm8, ymm8
vpsllq ymm30, ymm16, 2
vpaddq ymm8, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+1664], ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2272]
vpaddq ymm19, ymm18, ymm17
vpxorq ymm9, ymm9, ymm9
vpsllq ymm30, ymm16, 2
vpaddq ymm9, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+1696], ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2304]
vpaddq ymm19, ymm18, ymm17
vpxorq ymm10, ymm10, ymm10
vpsllq ymm30, ymm16, 2
vpaddq ymm10, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+1728], ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2336]
vpaddq ymm19, ymm18, ymm17
vpxorq ymm11, ymm11, ymm11
vpsllq ymm30, ymm16, 2
vpaddq ymm11, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+1760], ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2368]
vpaddq ymm19, ymm18, ymm17
vpxorq ymm12, ymm12, ymm12
vpsllq ymm30, ymm16, 2
vpaddq ymm12, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+1792], ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2400]
vpaddq ymm19, ymm18, ymm17
vpxorq ymm13, ymm13, ymm13
vpsllq ymm30, ymm16, 2
vpaddq ymm13, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+1824], ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2432]
vpaddq ymm19, ymm18, ymm17
vpxorq ymm14, ymm14, ymm14
vpsllq ymm30, ymm16, 2
vpaddq ymm14, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+1856], ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2464]
vpaddq ymm19, ymm18, ymm17
vpxorq ymm15, ymm15, ymm15
vpsllq ymm30, ymm16, 2
vpaddq ymm15, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+1888], ymm7
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm19, ymm16
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm19, ymm16
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm19, ymm16
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm19, ymm16
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm19, ymm16
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm19, ymm16
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm19, ymm16
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm19, ymm16
vpsllq ymm30, ymm18, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vmovdqa64 ymm7, ymm19
call {vg_p384_sqrni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3520]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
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
vmovdqa64 ymm0, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3552]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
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
vmovdqa64 ymm1, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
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
vmovdqa64 ymm2, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3616]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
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
vmovdqa64 ymm3, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3648]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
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
vmovdqa64 ymm4, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3680]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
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
vmovdqa64 ymm5, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3712]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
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
vmovdqa64 ymm6, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3744]
vmovdqa64 ymm20, ymm17
vpsllq ymm30, ymm19, 1
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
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
vmovdqa64 ymm7, ymm20
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
vpaddq ymm19, ymm18, ymm17
vmovdqa64 ymm8, ymm16
vmovdqu64 YMMWORD PTR [rdi+1152], ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
vpaddq ymm19, ymm18, ymm17
vmovdqa64 ymm9, ymm16
vmovdqu64 YMMWORD PTR [rdi+1184], ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
vpaddq ymm19, ymm18, ymm17
vmovdqa64 ymm10, ymm16
vmovdqu64 YMMWORD PTR [rdi+1216], ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
vpaddq ymm19, ymm18, ymm17
vmovdqa64 ymm11, ymm16
vmovdqu64 YMMWORD PTR [rdi+1248], ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
vpaddq ymm19, ymm18, ymm17
vmovdqa64 ymm12, ymm16
vmovdqu64 YMMWORD PTR [rdi+1280], ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
vpaddq ymm19, ymm18, ymm17
vmovdqa64 ymm13, ymm16
vmovdqu64 YMMWORD PTR [rdi+1312], ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
vpaddq ymm19, ymm18, ymm17
vmovdqa64 ymm14, ymm16
vmovdqu64 YMMWORD PTR [rdi+1344], ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
vpaddq ymm19, ymm18, ymm17
vmovdqa64 ymm15, ymm16
vmovdqu64 YMMWORD PTR [rdi+1376], ymm7
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm8, ymm17
vmovdqu64 YMMWORD PTR [rdi+1664], ymm0
vmovdqa64 ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm9, ymm17
vmovdqu64 YMMWORD PTR [rdi+1696], ymm1
vmovdqa64 ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm10, ymm17
vmovdqu64 YMMWORD PTR [rdi+1728], ymm2
vmovdqa64 ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm11, ymm17
vmovdqu64 YMMWORD PTR [rdi+1760], ymm3
vmovdqa64 ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm12, ymm17
vmovdqu64 YMMWORD PTR [rdi+1792], ymm4
vmovdqa64 ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm13, ymm17
vmovdqu64 YMMWORD PTR [rdi+1824], ymm5
vmovdqa64 ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm14, ymm17
vmovdqu64 YMMWORD PTR [rdi+1856], ymm6
vmovdqa64 ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm15, ymm17
vmovdqu64 YMMWORD PTR [rdi+1888], ymm7
vmovdqa64 ymm7, ymm18
call {vg_p384_mulni_ifma}
vmovdqu64 ymm16, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1152]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3520]
vmovdqu64 ymm21, YMMWORD PTR [rdi+896]
vpxorq ymm22, ymm22, ymm22
vpsllq ymm30, ymm0, 1
vpaddq ymm22, ymm22, ymm30
vpermq ymm8, ymm21, 0
vpaddq ymm24, ymm18, ymm20
vpsubq ymm24, ymm24, ymm19
vpaddq ymm25, ymm17, ymm16
vmovdqa64 ymm0, ymm22
vmovdqu64 YMMWORD PTR [rdi+1152], ymm24
vmovdqu64 YMMWORD PTR [rdi+1664], ymm25
vmovdqu64 ymm16, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1184]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3552]
vmovdqu64 ymm21, YMMWORD PTR [rdi+928]
vpxorq ymm22, ymm22, ymm22
vpsllq ymm30, ymm1, 1
vpaddq ymm22, ymm22, ymm30
vpermq ymm9, ymm21, 0
vpaddq ymm24, ymm18, ymm20
vpsubq ymm24, ymm24, ymm19
vpaddq ymm25, ymm17, ymm16
vmovdqa64 ymm1, ymm22
vmovdqu64 YMMWORD PTR [rdi+1184], ymm24
vmovdqu64 YMMWORD PTR [rdi+1696], ymm25
vmovdqu64 ymm16, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1216]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3584]
vmovdqu64 ymm21, YMMWORD PTR [rdi+960]
vpxorq ymm22, ymm22, ymm22
vpsllq ymm30, ymm2, 1
vpaddq ymm22, ymm22, ymm30
vpermq ymm10, ymm21, 0
vpaddq ymm24, ymm18, ymm20
vpsubq ymm24, ymm24, ymm19
vpaddq ymm25, ymm17, ymm16
vmovdqa64 ymm2, ymm22
vmovdqu64 YMMWORD PTR [rdi+1216], ymm24
vmovdqu64 YMMWORD PTR [rdi+1728], ymm25
vmovdqu64 ymm16, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1248]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
vmovdqu64 ymm21, YMMWORD PTR [rdi+992]
vpxorq ymm22, ymm22, ymm22
vpsllq ymm30, ymm3, 1
vpaddq ymm22, ymm22, ymm30
vpermq ymm11, ymm21, 0
vpaddq ymm24, ymm18, ymm20
vpsubq ymm24, ymm24, ymm19
vpaddq ymm25, ymm17, ymm16
vmovdqa64 ymm3, ymm22
vmovdqu64 YMMWORD PTR [rdi+1248], ymm24
vmovdqu64 YMMWORD PTR [rdi+1760], ymm25
vmovdqu64 ymm16, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1280]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3648]
vmovdqu64 ymm21, YMMWORD PTR [rdi+1024]
vpxorq ymm22, ymm22, ymm22
vpsllq ymm30, ymm4, 1
vpaddq ymm22, ymm22, ymm30
vpermq ymm12, ymm21, 0
vpaddq ymm24, ymm18, ymm20
vpsubq ymm24, ymm24, ymm19
vpaddq ymm25, ymm17, ymm16
vmovdqa64 ymm4, ymm22
vmovdqu64 YMMWORD PTR [rdi+1280], ymm24
vmovdqu64 YMMWORD PTR [rdi+1792], ymm25
vmovdqu64 ymm16, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1312]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3680]
vmovdqu64 ymm21, YMMWORD PTR [rdi+1056]
vpxorq ymm22, ymm22, ymm22
vpsllq ymm30, ymm5, 1
vpaddq ymm22, ymm22, ymm30
vpermq ymm13, ymm21, 0
vpaddq ymm24, ymm18, ymm20
vpsubq ymm24, ymm24, ymm19
vpaddq ymm25, ymm17, ymm16
vmovdqa64 ymm5, ymm22
vmovdqu64 YMMWORD PTR [rdi+1312], ymm24
vmovdqu64 YMMWORD PTR [rdi+1824], ymm25
vmovdqu64 ymm16, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1344]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3712]
vmovdqu64 ymm21, YMMWORD PTR [rdi+1088]
vpxorq ymm22, ymm22, ymm22
vpsllq ymm30, ymm6, 1
vpaddq ymm22, ymm22, ymm30
vpermq ymm14, ymm21, 0
vpaddq ymm24, ymm18, ymm20
vpsubq ymm24, ymm24, ymm19
vpaddq ymm25, ymm17, ymm16
vmovdqa64 ymm6, ymm22
vmovdqu64 YMMWORD PTR [rdi+1344], ymm24
vmovdqu64 YMMWORD PTR [rdi+1856], ymm25
vmovdqu64 ymm16, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1376]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm19, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3744]
vmovdqu64 ymm21, YMMWORD PTR [rdi+1120]
vpxorq ymm22, ymm22, ymm22
vpsllq ymm30, ymm7, 1
vpaddq ymm22, ymm22, ymm30
vpermq ymm15, ymm21, 0
vpaddq ymm24, ymm18, ymm20
vpsubq ymm24, ymm24, ymm19
vpaddq ymm25, ymm17, ymm16
vmovdqa64 ymm7, ymm22
vmovdqu64 YMMWORD PTR [rdi+1376], ymm24
vmovdqu64 YMMWORD PTR [rdi+1888], ymm25
call {vg_p384_mulni_ifma}
vmovdqu64 YMMWORD PTR [rdi+1920], ymm0
vmovdqu64 YMMWORD PTR [rdi+1952], ymm1
vmovdqu64 YMMWORD PTR [rdi+1984], ymm2
vmovdqu64 YMMWORD PTR [rdi+2016], ymm3
vmovdqu64 YMMWORD PTR [rdi+2048], ymm4
vmovdqu64 YMMWORD PTR [rdi+2080], ymm5
vmovdqu64 YMMWORD PTR [rdi+2112], ymm6
vmovdqu64 YMMWORD PTR [rdi+2144], ymm7
ret"#,
        vg_p384_mulni_ifma = sym self::vg_p384_mulni_ifma,
        vg_p384_sqrni_ifma = sym self::vg_p384_sqrni_ifma,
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
vmovdqu64 ymm16, YMMWORD PTR [rdi+3776]
vpermq ymm0, ymm16, 189
vpxorq ymm8, ymm8, ymm8
vpermq ymm30, ymm16, 205
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpaddq ymm8 {{k5}}, ymm8, QWORD PTR [rdi+904]{{1to4}}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3808]
vpermq ymm1, ymm16, 189
vpxorq ymm9, ymm9, ymm9
vpermq ymm30, ymm16, 205
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpaddq ymm9 {{k5}}, ymm9, QWORD PTR [rdi+936]{{1to4}}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3840]
vpermq ymm2, ymm16, 189
vpxorq ymm10, ymm10, ymm10
vpermq ymm30, ymm16, 205
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpaddq ymm10 {{k5}}, ymm10, QWORD PTR [rdi+968]{{1to4}}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3872]
vpermq ymm3, ymm16, 189
vpxorq ymm11, ymm11, ymm11
vpermq ymm30, ymm16, 205
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpaddq ymm11 {{k5}}, ymm11, QWORD PTR [rdi+1000]{{1to4}}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3904]
vpermq ymm4, ymm16, 189
vpxorq ymm12, ymm12, ymm12
vpermq ymm30, ymm16, 205
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpaddq ymm12 {{k5}}, ymm12, QWORD PTR [rdi+1032]{{1to4}}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3936]
vpermq ymm5, ymm16, 189
vpxorq ymm13, ymm13, ymm13
vpermq ymm30, ymm16, 205
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpaddq ymm13 {{k5}}, ymm13, QWORD PTR [rdi+1064]{{1to4}}
vmovdqu64 ymm16, YMMWORD PTR [rdi+3968]
vpermq ymm6, ymm16, 189
vpxorq ymm14, ymm14, ymm14
vpermq ymm30, ymm16, 205
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpaddq ymm14 {{k5}}, ymm14, QWORD PTR [rdi+1096]{{1to4}}
vmovdqu64 ymm16, YMMWORD PTR [rdi+4000]
vpermq ymm7, ymm16, 189
vpxorq ymm15, ymm15, ymm15
vpermq ymm30, ymm16, 205
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpaddq ymm15 {{k5}}, ymm15, QWORD PTR [rdi+1128]{{1to4}}
call {vg_p384_mulni_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 6
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+3776]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm0, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+3800]{{1to4}}
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k2}}, ymm8, ymm16
vpermq ymm30, ymm0, 196
vpaddq ymm8 {{k7}}, ymm8, ymm30
vpaddq ymm8 {{k4}}, ymm8, ymm18
vpaddq ymm8 {{k5}}, ymm8, ymm17
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm8 {{k4}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3808]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm1, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+3832]{{1to4}}
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k2}}, ymm9, ymm16
vpermq ymm30, ymm1, 196
vpaddq ymm9 {{k7}}, ymm9, ymm30
vpaddq ymm9 {{k4}}, ymm9, ymm18
vpaddq ymm9 {{k5}}, ymm9, ymm17
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm9 {{k4}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3840]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm2, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+3864]{{1to4}}
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k2}}, ymm10, ymm16
vpermq ymm30, ymm2, 196
vpaddq ymm10 {{k7}}, ymm10, ymm30
vpaddq ymm10 {{k4}}, ymm10, ymm18
vpaddq ymm10 {{k5}}, ymm10, ymm17
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm10 {{k4}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3872]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm3, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+3896]{{1to4}}
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k2}}, ymm11, ymm16
vpermq ymm30, ymm3, 196
vpaddq ymm11 {{k7}}, ymm11, ymm30
vpaddq ymm11 {{k4}}, ymm11, ymm18
vpaddq ymm11 {{k5}}, ymm11, ymm17
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm11 {{k4}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3904]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm4, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+3928]{{1to4}}
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k2}}, ymm12, ymm16
vpermq ymm30, ymm4, 196
vpaddq ymm12 {{k7}}, ymm12, ymm30
vpaddq ymm12 {{k4}}, ymm12, ymm18
vpaddq ymm12 {{k5}}, ymm12, ymm17
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm12 {{k4}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3936]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm5, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+3960]{{1to4}}
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k2}}, ymm13, ymm16
vpermq ymm30, ymm5, 196
vpaddq ymm13 {{k7}}, ymm13, ymm30
vpaddq ymm13 {{k4}}, ymm13, ymm18
vpaddq ymm13 {{k5}}, ymm13, ymm17
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm13 {{k4}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3968]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm6, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+3992]{{1to4}}
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k2}}, ymm14, ymm16
vpermq ymm30, ymm6, 196
vpaddq ymm14 {{k7}}, ymm14, ymm30
vpaddq ymm14 {{k4}}, ymm14, ymm18
vpaddq ymm14 {{k5}}, ymm14, ymm17
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm14 {{k4}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+4000]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm7, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+4024]{{1to4}}
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k2}}, ymm15, ymm16
vpermq ymm30, ymm7, 196
vpaddq ymm15 {{k7}}, ymm15, ymm30
vpaddq ymm15 {{k4}}, ymm15, ymm18
vpaddq ymm15 {{k5}}, ymm15, ymm17
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpsubq ymm15 {{k4}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
mov eax, 6
kmovw k6, eax
mov eax, 9
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpaddq ymm18 {{k2}}, ymm18, ymm17
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [rdi+3800]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, ymm0
vpermq ymm30, ymm0, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k2}}, ymm8, QWORD PTR [rdi+2248]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, ymm17
vpermq ymm30, ymm0, 232
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpermq ymm30, ymm0, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpaddq ymm8 {{k5}}, ymm8, QWORD PTR [rdi+3784]{{1to4}}
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vmovdqa64 ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpaddq ymm18 {{k2}}, ymm18, ymm17
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [rdi+3832]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, ymm1
vpermq ymm30, ymm1, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k2}}, ymm9, QWORD PTR [rdi+2280]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, ymm17
vpermq ymm30, ymm1, 232
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpermq ymm30, ymm1, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpaddq ymm9 {{k5}}, ymm9, QWORD PTR [rdi+3816]{{1to4}}
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vmovdqa64 ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpaddq ymm18 {{k2}}, ymm18, ymm17
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [rdi+3864]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, ymm2
vpermq ymm30, ymm2, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k2}}, ymm10, QWORD PTR [rdi+2312]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, ymm17
vpermq ymm30, ymm2, 232
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpermq ymm30, ymm2, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpaddq ymm10 {{k5}}, ymm10, QWORD PTR [rdi+3848]{{1to4}}
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vmovdqa64 ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpaddq ymm18 {{k2}}, ymm18, ymm17
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [rdi+3896]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, ymm3
vpermq ymm30, ymm3, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k2}}, ymm11, QWORD PTR [rdi+2344]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, ymm17
vpermq ymm30, ymm3, 232
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpermq ymm30, ymm3, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpaddq ymm11 {{k5}}, ymm11, QWORD PTR [rdi+3880]{{1to4}}
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vmovdqa64 ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpaddq ymm18 {{k2}}, ymm18, ymm17
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [rdi+3928]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, ymm4
vpermq ymm30, ymm4, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k2}}, ymm12, QWORD PTR [rdi+2376]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, ymm17
vpermq ymm30, ymm4, 232
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpermq ymm30, ymm4, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpaddq ymm12 {{k5}}, ymm12, QWORD PTR [rdi+3912]{{1to4}}
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vmovdqa64 ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpaddq ymm18 {{k2}}, ymm18, ymm17
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [rdi+3960]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, ymm5
vpermq ymm30, ymm5, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k2}}, ymm13, QWORD PTR [rdi+2408]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpermq ymm30, ymm5, 232
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpermq ymm30, ymm5, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpaddq ymm13 {{k5}}, ymm13, QWORD PTR [rdi+3944]{{1to4}}
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vmovdqa64 ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpaddq ymm18 {{k2}}, ymm18, ymm17
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [rdi+3992]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, ymm6
vpermq ymm30, ymm6, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k2}}, ymm14, QWORD PTR [rdi+2440]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, ymm17
vpermq ymm30, ymm6, 232
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpermq ymm30, ymm6, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpaddq ymm14 {{k5}}, ymm14, QWORD PTR [rdi+3976]{{1to4}}
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vmovdqa64 ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpaddq ymm18 {{k2}}, ymm18, ymm17
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [rdi+4024]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, ymm7
vpermq ymm30, ymm7, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k2}}, ymm15, QWORD PTR [rdi+2472]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, ymm17
vpermq ymm30, ymm7, 232
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpermq ymm30, ymm7, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpaddq ymm15 {{k5}}, ymm15, QWORD PTR [rdi+4008]{{1to4}}
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
vmovdqa64 ymm7, ymm18
call {vg_p384_mulni_ifma}
mov eax, 6
kmovw k6, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
vpermq ymm18, ymm0, 226
vpaddq ymm18 {{k3}}, ymm18, ymm0
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k2}}, ymm8, QWORD PTR [rdi+2248]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, ymm17
vpermq ymm30, ymm0, 224
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpaddq ymm8 {{k3}}, ymm8, ymm0
vpaddq ymm8 {{k5}}, ymm8, QWORD PTR [rdi+2512]{{1to4}}
vpermq ymm30, ymm16, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm8 {{k5}}, ymm8, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqa64 ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
vpermq ymm18, ymm1, 226
vpaddq ymm18 {{k3}}, ymm18, ymm1
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k2}}, ymm9, QWORD PTR [rdi+2280]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, ymm17
vpermq ymm30, ymm1, 224
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpaddq ymm9 {{k3}}, ymm9, ymm1
vpaddq ymm9 {{k5}}, ymm9, QWORD PTR [rdi+2544]{{1to4}}
vpermq ymm30, ymm16, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm9 {{k5}}, ymm9, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqa64 ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
vpermq ymm18, ymm2, 226
vpaddq ymm18 {{k3}}, ymm18, ymm2
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k2}}, ymm10, QWORD PTR [rdi+2312]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, ymm17
vpermq ymm30, ymm2, 224
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpaddq ymm10 {{k3}}, ymm10, ymm2
vpaddq ymm10 {{k5}}, ymm10, QWORD PTR [rdi+2576]{{1to4}}
vpermq ymm30, ymm16, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm10 {{k5}}, ymm10, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqa64 ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
vpermq ymm18, ymm3, 226
vpaddq ymm18 {{k3}}, ymm18, ymm3
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k2}}, ymm11, QWORD PTR [rdi+2344]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, ymm17
vpermq ymm30, ymm3, 224
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpaddq ymm11 {{k3}}, ymm11, ymm3
vpaddq ymm11 {{k5}}, ymm11, QWORD PTR [rdi+2608]{{1to4}}
vpermq ymm30, ymm16, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm11 {{k5}}, ymm11, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqa64 ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
vpermq ymm18, ymm4, 226
vpaddq ymm18 {{k3}}, ymm18, ymm4
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k2}}, ymm12, QWORD PTR [rdi+2376]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, ymm17
vpermq ymm30, ymm4, 224
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpaddq ymm12 {{k3}}, ymm12, ymm4
vpaddq ymm12 {{k5}}, ymm12, QWORD PTR [rdi+2640]{{1to4}}
vpermq ymm30, ymm16, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm12 {{k5}}, ymm12, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqa64 ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
vpermq ymm18, ymm5, 226
vpaddq ymm18 {{k3}}, ymm18, ymm5
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k2}}, ymm13, QWORD PTR [rdi+2408]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpermq ymm30, ymm5, 224
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpaddq ymm13 {{k3}}, ymm13, ymm5
vpaddq ymm13 {{k5}}, ymm13, QWORD PTR [rdi+2672]{{1to4}}
vpermq ymm30, ymm16, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm13 {{k5}}, ymm13, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqa64 ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
vpermq ymm18, ymm6, 226
vpaddq ymm18 {{k3}}, ymm18, ymm6
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k2}}, ymm14, QWORD PTR [rdi+2440]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, ymm17
vpermq ymm30, ymm6, 224
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpaddq ymm14 {{k3}}, ymm14, ymm6
vpaddq ymm14 {{k5}}, ymm14, QWORD PTR [rdi+2704]{{1to4}}
vpermq ymm30, ymm16, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm14 {{k5}}, ymm14, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqa64 ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
vpermq ymm18, ymm7, 226
vpaddq ymm18 {{k3}}, ymm18, ymm7
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k2}}, ymm15, QWORD PTR [rdi+2472]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, ymm17
vpermq ymm30, ymm7, 224
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpaddq ymm15 {{k3}}, ymm15, ymm7
vpaddq ymm15 {{k5}}, ymm15, QWORD PTR [rdi+2736]{{1to4}}
vpermq ymm30, ymm16, 100
vpsllq ymm30, ymm30, 1
vpaddq ymm15 {{k5}}, ymm15, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqa64 ymm7, ymm18
call {vg_p384_mulni_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 7
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm19, YMMWORD PTR [rdi+640]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2752]{{1to4}}
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2760]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm0
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpermq ymm30, ymm0, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpxorq ymm8, ymm8, ymm8
vpermq ymm30, ymm0, 229
vpaddq ymm8 {{k7}}, ymm8, ymm30
vpaddq ymm8 {{k2}}, ymm8, ymm19
vpaddq ymm8 {{k3}}, ymm8, ymm19
vpaddq ymm8 {{k5}}, ymm8, ymm17
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm8 {{k2}}, ymm8, ymm30
vpermq ymm30, ymm0, 224
vpsubq ymm8 {{k3}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqa64 ymm0, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm19, YMMWORD PTR [rdi+672]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2784]{{1to4}}
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2792]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm1
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpermq ymm30, ymm1, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpxorq ymm9, ymm9, ymm9
vpermq ymm30, ymm1, 229
vpaddq ymm9 {{k7}}, ymm9, ymm30
vpaddq ymm9 {{k2}}, ymm9, ymm19
vpaddq ymm9 {{k3}}, ymm9, ymm19
vpaddq ymm9 {{k5}}, ymm9, ymm17
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm9 {{k2}}, ymm9, ymm30
vpermq ymm30, ymm1, 224
vpsubq ymm9 {{k3}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqa64 ymm1, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm19, YMMWORD PTR [rdi+704]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2816]{{1to4}}
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2824]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm2
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpermq ymm30, ymm2, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpxorq ymm10, ymm10, ymm10
vpermq ymm30, ymm2, 229
vpaddq ymm10 {{k7}}, ymm10, ymm30
vpaddq ymm10 {{k2}}, ymm10, ymm19
vpaddq ymm10 {{k3}}, ymm10, ymm19
vpaddq ymm10 {{k5}}, ymm10, ymm17
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm10 {{k2}}, ymm10, ymm30
vpermq ymm30, ymm2, 224
vpsubq ymm10 {{k3}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqa64 ymm2, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm19, YMMWORD PTR [rdi+736]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2848]{{1to4}}
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2856]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm3
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpermq ymm30, ymm3, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpxorq ymm11, ymm11, ymm11
vpermq ymm30, ymm3, 229
vpaddq ymm11 {{k7}}, ymm11, ymm30
vpaddq ymm11 {{k2}}, ymm11, ymm19
vpaddq ymm11 {{k3}}, ymm11, ymm19
vpaddq ymm11 {{k5}}, ymm11, ymm17
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm11 {{k2}}, ymm11, ymm30
vpermq ymm30, ymm3, 224
vpsubq ymm11 {{k3}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqa64 ymm3, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm19, YMMWORD PTR [rdi+768]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2880]{{1to4}}
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2888]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm4
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpermq ymm30, ymm4, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpxorq ymm12, ymm12, ymm12
vpermq ymm30, ymm4, 229
vpaddq ymm12 {{k7}}, ymm12, ymm30
vpaddq ymm12 {{k2}}, ymm12, ymm19
vpaddq ymm12 {{k3}}, ymm12, ymm19
vpaddq ymm12 {{k5}}, ymm12, ymm17
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm12 {{k2}}, ymm12, ymm30
vpermq ymm30, ymm4, 224
vpsubq ymm12 {{k3}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqa64 ymm4, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm19, YMMWORD PTR [rdi+800]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2912]{{1to4}}
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2920]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm5
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpermq ymm30, ymm5, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpxorq ymm13, ymm13, ymm13
vpermq ymm30, ymm5, 229
vpaddq ymm13 {{k7}}, ymm13, ymm30
vpaddq ymm13 {{k2}}, ymm13, ymm19
vpaddq ymm13 {{k3}}, ymm13, ymm19
vpaddq ymm13 {{k5}}, ymm13, ymm17
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm13 {{k2}}, ymm13, ymm30
vpermq ymm30, ymm5, 224
vpsubq ymm13 {{k3}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqa64 ymm5, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm19, YMMWORD PTR [rdi+832]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2944]{{1to4}}
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2952]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm6
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpermq ymm30, ymm6, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpxorq ymm14, ymm14, ymm14
vpermq ymm30, ymm6, 229
vpaddq ymm14 {{k7}}, ymm14, ymm30
vpaddq ymm14 {{k2}}, ymm14, ymm19
vpaddq ymm14 {{k3}}, ymm14, ymm19
vpaddq ymm14 {{k5}}, ymm14, ymm17
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm14 {{k2}}, ymm14, ymm30
vpermq ymm30, ymm6, 224
vpsubq ymm14 {{k3}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqa64 ymm6, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm19, YMMWORD PTR [rdi+864]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2976]{{1to4}}
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [rdi+2984]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm7
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpermq ymm30, ymm7, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpxorq ymm15, ymm15, ymm15
vpermq ymm30, ymm7, 229
vpaddq ymm15 {{k7}}, ymm15, ymm30
vpaddq ymm15 {{k2}}, ymm15, ymm19
vpaddq ymm15 {{k3}}, ymm15, ymm19
vpaddq ymm15 {{k5}}, ymm15, ymm17
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm15 {{k2}}, ymm15, ymm30
vpermq ymm30, ymm7, 224
vpsubq ymm15 {{k3}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vmovdqa64 ymm7, ymm20
call {vg_p384_mulni_ifma}
mov eax, 9
kmovw k6, eax
mov eax, 6
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 230
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpsllq ymm30, ymm0, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpermq ymm30, ymm0, 232
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpermq ymm30, ymm0, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k6}}, ymm8, QWORD PTR [rdi+2256]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, QWORD PTR [rdi+2248]{{1to4}}
vpermq ymm30, ymm0, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpermq ymm30, ymm0, 232
vpaddq ymm8 {{k3}}, ymm8, ymm30
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm8 {{k3}}, ymm8, ymm30
vpaddq ymm8 {{k4}}, ymm8, ymm17
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm8 {{k4}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqa64 ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 230
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpsllq ymm30, ymm1, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpermq ymm30, ymm1, 232
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpermq ymm30, ymm1, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k6}}, ymm9, QWORD PTR [rdi+2288]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, QWORD PTR [rdi+2280]{{1to4}}
vpermq ymm30, ymm1, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpermq ymm30, ymm1, 232
vpaddq ymm9 {{k3}}, ymm9, ymm30
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm9 {{k3}}, ymm9, ymm30
vpaddq ymm9 {{k4}}, ymm9, ymm17
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm9 {{k4}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqa64 ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 230
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpsllq ymm30, ymm2, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpermq ymm30, ymm2, 232
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpermq ymm30, ymm2, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k6}}, ymm10, QWORD PTR [rdi+2320]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, QWORD PTR [rdi+2312]{{1to4}}
vpermq ymm30, ymm2, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpermq ymm30, ymm2, 232
vpaddq ymm10 {{k3}}, ymm10, ymm30
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm10 {{k3}}, ymm10, ymm30
vpaddq ymm10 {{k4}}, ymm10, ymm17
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm10 {{k4}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqa64 ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 230
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpsllq ymm30, ymm3, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpermq ymm30, ymm3, 232
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpermq ymm30, ymm3, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k6}}, ymm11, QWORD PTR [rdi+2352]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, QWORD PTR [rdi+2344]{{1to4}}
vpermq ymm30, ymm3, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpermq ymm30, ymm3, 232
vpaddq ymm11 {{k3}}, ymm11, ymm30
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm11 {{k3}}, ymm11, ymm30
vpaddq ymm11 {{k4}}, ymm11, ymm17
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm11 {{k4}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqa64 ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 230
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpsllq ymm30, ymm4, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpermq ymm30, ymm4, 232
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpermq ymm30, ymm4, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k6}}, ymm12, QWORD PTR [rdi+2384]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, QWORD PTR [rdi+2376]{{1to4}}
vpermq ymm30, ymm4, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpermq ymm30, ymm4, 232
vpaddq ymm12 {{k3}}, ymm12, ymm30
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm12 {{k3}}, ymm12, ymm30
vpaddq ymm12 {{k4}}, ymm12, ymm17
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm12 {{k4}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqa64 ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 230
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpsllq ymm30, ymm5, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpermq ymm30, ymm5, 232
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpermq ymm30, ymm5, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k6}}, ymm13, QWORD PTR [rdi+2416]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, QWORD PTR [rdi+2408]{{1to4}}
vpermq ymm30, ymm5, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpermq ymm30, ymm5, 232
vpaddq ymm13 {{k3}}, ymm13, ymm30
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm13 {{k3}}, ymm13, ymm30
vpaddq ymm13 {{k4}}, ymm13, ymm17
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm13 {{k4}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqa64 ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 230
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpsllq ymm30, ymm6, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpermq ymm30, ymm6, 232
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpermq ymm30, ymm6, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k6}}, ymm14, QWORD PTR [rdi+2448]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, QWORD PTR [rdi+2440]{{1to4}}
vpermq ymm30, ymm6, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpermq ymm30, ymm6, 232
vpaddq ymm14 {{k3}}, ymm14, ymm30
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm14 {{k3}}, ymm14, ymm30
vpaddq ymm14 {{k4}}, ymm14, ymm17
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm14 {{k4}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqa64 ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 230
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpsllq ymm30, ymm7, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpermq ymm30, ymm7, 232
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpermq ymm30, ymm7, 212
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k7}}, ymm18, ymm30
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k6}}, ymm15, QWORD PTR [rdi+2480]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, QWORD PTR [rdi+2472]{{1to4}}
vpermq ymm30, ymm7, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpermq ymm30, ymm7, 232
vpaddq ymm15 {{k3}}, ymm15, ymm30
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm15 {{k3}}, ymm15, ymm30
vpaddq ymm15 {{k4}}, ymm15, ymm17
vpermq ymm30, ymm16, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm15 {{k4}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqa64 ymm7, ymm18
call {vg_p384_mulni_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 6
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm0, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2768]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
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
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm1, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2800]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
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
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm2, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2832]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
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
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm3, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2864]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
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
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm4, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2896]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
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
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm5, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2928]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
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
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm6, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2960]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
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
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm7, 196
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2992]{{1to4}}
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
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
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
mov eax, 14
kmovw k6, eax
mov eax, 9
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm16, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2768]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm0
vpermq ymm30, ymm0, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm8, ymm19, 168
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm16, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2800]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm1
vpermq ymm30, ymm1, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm1
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm9, ymm19, 168
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm16, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2832]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm2
vpermq ymm30, ymm2, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm2
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm10, ymm19, 168
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm16, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2864]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm3
vpermq ymm30, ymm3, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm3
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm11, ymm19, 168
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm16, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2896]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm4
vpermq ymm30, ymm4, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm4
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm12, ymm19, 168
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm16, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2928]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm5
vpermq ymm30, ymm5, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm5
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm13, ymm19, 168
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm16, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2960]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm6
vpermq ymm30, ymm6, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm6
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm14, ymm19, 168
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm16, 229
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+2992]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm7
vpermq ymm30, ymm7, 212
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vmovdqa64 ymm30, ymm7
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm15, ymm19, 168
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
mov eax, 14
kmovw k6, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
vpermq ymm18, ymm0, 226
vpaddq ymm18 {{k3}}, ymm18, ymm0
vpxorq ymm8, ymm8, ymm8
vpaddq ymm8 {{k2}}, ymm8, QWORD PTR [rdi+3016]{{1to4}}
vpaddq ymm8 {{k2}}, ymm8, ymm17
vpermq ymm30, ymm0, 224
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpaddq ymm8 {{k3}}, ymm8, ymm0
vpsllq ymm30, ymm16, 1
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+3776], ymm0
vmovdqa64 ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
vpermq ymm18, ymm1, 226
vpaddq ymm18 {{k3}}, ymm18, ymm1
vpxorq ymm9, ymm9, ymm9
vpaddq ymm9 {{k2}}, ymm9, QWORD PTR [rdi+3048]{{1to4}}
vpaddq ymm9 {{k2}}, ymm9, ymm17
vpermq ymm30, ymm1, 224
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpaddq ymm9 {{k3}}, ymm9, ymm1
vpsllq ymm30, ymm16, 1
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+3808], ymm1
vmovdqa64 ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
vpermq ymm18, ymm2, 226
vpaddq ymm18 {{k3}}, ymm18, ymm2
vpxorq ymm10, ymm10, ymm10
vpaddq ymm10 {{k2}}, ymm10, QWORD PTR [rdi+3080]{{1to4}}
vpaddq ymm10 {{k2}}, ymm10, ymm17
vpermq ymm30, ymm2, 224
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpaddq ymm10 {{k3}}, ymm10, ymm2
vpsllq ymm30, ymm16, 1
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+3840], ymm2
vmovdqa64 ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
vpermq ymm18, ymm3, 226
vpaddq ymm18 {{k3}}, ymm18, ymm3
vpxorq ymm11, ymm11, ymm11
vpaddq ymm11 {{k2}}, ymm11, QWORD PTR [rdi+3112]{{1to4}}
vpaddq ymm11 {{k2}}, ymm11, ymm17
vpermq ymm30, ymm3, 224
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpaddq ymm11 {{k3}}, ymm11, ymm3
vpsllq ymm30, ymm16, 1
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+3872], ymm3
vmovdqa64 ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
vpermq ymm18, ymm4, 226
vpaddq ymm18 {{k3}}, ymm18, ymm4
vpxorq ymm12, ymm12, ymm12
vpaddq ymm12 {{k2}}, ymm12, QWORD PTR [rdi+3144]{{1to4}}
vpaddq ymm12 {{k2}}, ymm12, ymm17
vpermq ymm30, ymm4, 224
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpaddq ymm12 {{k3}}, ymm12, ymm4
vpsllq ymm30, ymm16, 1
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+3904], ymm4
vmovdqa64 ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
vpermq ymm18, ymm5, 226
vpaddq ymm18 {{k3}}, ymm18, ymm5
vpxorq ymm13, ymm13, ymm13
vpaddq ymm13 {{k2}}, ymm13, QWORD PTR [rdi+3176]{{1to4}}
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpermq ymm30, ymm5, 224
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpaddq ymm13 {{k3}}, ymm13, ymm5
vpsllq ymm30, ymm16, 1
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+3936], ymm5
vmovdqa64 ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
vpermq ymm18, ymm6, 226
vpaddq ymm18 {{k3}}, ymm18, ymm6
vpxorq ymm14, ymm14, ymm14
vpaddq ymm14 {{k2}}, ymm14, QWORD PTR [rdi+3208]{{1to4}}
vpaddq ymm14 {{k2}}, ymm14, ymm17
vpermq ymm30, ymm6, 224
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpaddq ymm14 {{k3}}, ymm14, ymm6
vpsllq ymm30, ymm16, 1
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+3968], ymm6
vmovdqa64 ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
vpermq ymm18, ymm7, 226
vpaddq ymm18 {{k3}}, ymm18, ymm7
vpxorq ymm15, ymm15, ymm15
vpaddq ymm15 {{k2}}, ymm15, QWORD PTR [rdi+3240]{{1to4}}
vpaddq ymm15 {{k2}}, ymm15, ymm17
vpermq ymm30, ymm7, 224
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpaddq ymm15 {{k3}}, ymm15, ymm7
vpsllq ymm30, ymm16, 1
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+4000], ymm7
vmovdqa64 ymm7, ymm18
call {vg_p384_mulni_ifma}
mov eax, 3
kmovw k6, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+3776]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1664]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [rdi+3784]{{1to4}}
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+1176]{{1to4}}
vpermq ymm30, ymm0, 212
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm18
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm0, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm19 {{k4}}, ymm19, ymm30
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
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3808]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1696]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [rdi+3816]{{1to4}}
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+1208]{{1to4}}
vpermq ymm30, ymm1, 212
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm18
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm1, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm19 {{k4}}, ymm19, ymm30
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
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3840]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1728]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [rdi+3848]{{1to4}}
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+1240]{{1to4}}
vpermq ymm30, ymm2, 212
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm18
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm2, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm19 {{k4}}, ymm19, ymm30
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
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3872]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1760]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [rdi+3880]{{1to4}}
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+1272]{{1to4}}
vpermq ymm30, ymm3, 212
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm18
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm3, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm19 {{k4}}, ymm19, ymm30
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
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3904]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1792]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [rdi+3912]{{1to4}}
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+1304]{{1to4}}
vpermq ymm30, ymm4, 212
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm18
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm4, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm19 {{k4}}, ymm19, ymm30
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
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3936]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1824]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [rdi+3944]{{1to4}}
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+1336]{{1to4}}
vpermq ymm30, ymm5, 212
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm18
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm5, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm19 {{k4}}, ymm19, ymm30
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
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+3968]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1856]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [rdi+3976]{{1to4}}
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+1368]{{1to4}}
vpermq ymm30, ymm6, 212
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm18
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm6, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm19 {{k4}}, ymm19, ymm30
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
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+4000]
vmovdqu64 ymm17, YMMWORD PTR [rdi+1888]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [rdi+4008]{{1to4}}
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [rdi+1400]{{1to4}}
vpermq ymm30, ymm7, 212
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k4}}, ymm19, ymm18
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm7, 196
vpsllq ymm30, ymm30, 1
vpsubq ymm19 {{k4}}, ymm19, ymm30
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
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
mov eax, 3
kmovw k6, eax
mov eax, 10
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm18, YMMWORD PTR [rdi+640]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm0, 237
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm0, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm0, 230
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm8, ymm8, ymm8
vpermq ymm30, ymm0, 229
vpaddq ymm8 {{k2}}, ymm8, ymm30
vpaddq ymm8 {{k2}}, ymm8, ymm18
vpaddq ymm8 {{k7}}, ymm8, QWORD PTR [rdi+2264]{{1to4}}
vpaddq ymm8 {{k4}}, ymm8, QWORD PTR [rdi+2776]{{1to4}}
vpermq ymm30, ymm0, 230
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqa64 ymm0, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm18, YMMWORD PTR [rdi+672]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm1, 237
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm1, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm1, 230
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm9, ymm9, ymm9
vpermq ymm30, ymm1, 229
vpaddq ymm9 {{k2}}, ymm9, ymm30
vpaddq ymm9 {{k2}}, ymm9, ymm18
vpaddq ymm9 {{k7}}, ymm9, QWORD PTR [rdi+2296]{{1to4}}
vpaddq ymm9 {{k4}}, ymm9, QWORD PTR [rdi+2808]{{1to4}}
vpermq ymm30, ymm1, 230
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqa64 ymm1, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm18, YMMWORD PTR [rdi+704]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm2, 237
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm2, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm2, 230
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm10, ymm10, ymm10
vpermq ymm30, ymm2, 229
vpaddq ymm10 {{k2}}, ymm10, ymm30
vpaddq ymm10 {{k2}}, ymm10, ymm18
vpaddq ymm10 {{k7}}, ymm10, QWORD PTR [rdi+2328]{{1to4}}
vpaddq ymm10 {{k4}}, ymm10, QWORD PTR [rdi+2840]{{1to4}}
vpermq ymm30, ymm2, 230
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqa64 ymm2, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm18, YMMWORD PTR [rdi+736]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm3, 237
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm3, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm3, 230
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm11, ymm11, ymm11
vpermq ymm30, ymm3, 229
vpaddq ymm11 {{k2}}, ymm11, ymm30
vpaddq ymm11 {{k2}}, ymm11, ymm18
vpaddq ymm11 {{k7}}, ymm11, QWORD PTR [rdi+2360]{{1to4}}
vpaddq ymm11 {{k4}}, ymm11, QWORD PTR [rdi+2872]{{1to4}}
vpermq ymm30, ymm3, 230
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqa64 ymm3, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm18, YMMWORD PTR [rdi+768]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm4, 237
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm4, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm4, 230
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm12, ymm12, ymm12
vpermq ymm30, ymm4, 229
vpaddq ymm12 {{k2}}, ymm12, ymm30
vpaddq ymm12 {{k2}}, ymm12, ymm18
vpaddq ymm12 {{k7}}, ymm12, QWORD PTR [rdi+2392]{{1to4}}
vpaddq ymm12 {{k4}}, ymm12, QWORD PTR [rdi+2904]{{1to4}}
vpermq ymm30, ymm4, 230
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqa64 ymm4, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm18, YMMWORD PTR [rdi+800]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm5, 237
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm5, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm5, 230
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm13, ymm13, ymm13
vpermq ymm30, ymm5, 229
vpaddq ymm13 {{k2}}, ymm13, ymm30
vpaddq ymm13 {{k2}}, ymm13, ymm18
vpaddq ymm13 {{k7}}, ymm13, QWORD PTR [rdi+2424]{{1to4}}
vpaddq ymm13 {{k4}}, ymm13, QWORD PTR [rdi+2936]{{1to4}}
vpermq ymm30, ymm5, 230
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqa64 ymm5, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm18, YMMWORD PTR [rdi+832]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm6, 237
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm6, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm6, 230
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm14, ymm14, ymm14
vpermq ymm30, ymm6, 229
vpaddq ymm14 {{k2}}, ymm14, ymm30
vpaddq ymm14 {{k2}}, ymm14, ymm18
vpaddq ymm14 {{k7}}, ymm14, QWORD PTR [rdi+2456]{{1to4}}
vpaddq ymm14 {{k4}}, ymm14, QWORD PTR [rdi+2968]{{1to4}}
vpermq ymm30, ymm6, 230
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqa64 ymm6, ymm19
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+2720]
vmovdqu64 ymm18, YMMWORD PTR [rdi+864]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm7, 237
vpaddq ymm19 {{k6}}, ymm19, ymm30
vpaddq ymm19 {{k2}}, ymm19, ymm18
vpaddq ymm19 {{k4}}, ymm19, ymm16
vpermq ymm30, ymm7, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm19 {{k4}}, ymm19, ymm30
vpaddq ymm19 {{k5}}, ymm19, ymm17
vpermq ymm30, ymm7, 230
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpxorq ymm15, ymm15, ymm15
vpermq ymm30, ymm7, 229
vpaddq ymm15 {{k2}}, ymm15, ymm30
vpaddq ymm15 {{k2}}, ymm15, ymm18
vpaddq ymm15 {{k7}}, ymm15, QWORD PTR [rdi+2488]{{1to4}}
vpaddq ymm15 {{k4}}, ymm15, QWORD PTR [rdi+3000]{{1to4}}
vpermq ymm30, ymm7, 230
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vmovdqa64 ymm7, ymm19
call {vg_p384_mulni_ifma}
mov eax, 6
kmovw k6, eax
mov eax, 5
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm17, YMMWORD PTR [rdi+640]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm0, 229
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k7}}, ymm18, ymm17
vpermq ymm30, ymm16, 216
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpermq ymm30, ymm0, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpermq ymm30, ymm0, 230
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k4}}, ymm18, ymm16
vpxorq ymm8, ymm8, ymm8
vpermq ymm30, ymm0, 229
vpaddq ymm8 {{k2}}, ymm8, ymm30
vpaddq ymm8 {{k5}}, ymm8, ymm30
vpaddq ymm8 {{k2}}, ymm8, ymm17
vpermq ymm30, ymm0, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm8 {{k6}}, ymm8, ymm30
vpermq ymm30, ymm0, 230
vpsubq ymm8 {{k2}}, ymm8, ymm30
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqa64 ymm0, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm17, YMMWORD PTR [rdi+672]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm1, 229
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k7}}, ymm18, ymm17
vpermq ymm30, ymm16, 216
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpermq ymm30, ymm1, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpermq ymm30, ymm1, 230
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k4}}, ymm18, ymm16
vpxorq ymm9, ymm9, ymm9
vpermq ymm30, ymm1, 229
vpaddq ymm9 {{k2}}, ymm9, ymm30
vpaddq ymm9 {{k5}}, ymm9, ymm30
vpaddq ymm9 {{k2}}, ymm9, ymm17
vpermq ymm30, ymm1, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm9 {{k6}}, ymm9, ymm30
vpermq ymm30, ymm1, 230
vpsubq ymm9 {{k2}}, ymm9, ymm30
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqa64 ymm1, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm17, YMMWORD PTR [rdi+704]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm2, 229
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k7}}, ymm18, ymm17
vpermq ymm30, ymm16, 216
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpermq ymm30, ymm2, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpermq ymm30, ymm2, 230
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k4}}, ymm18, ymm16
vpxorq ymm10, ymm10, ymm10
vpermq ymm30, ymm2, 229
vpaddq ymm10 {{k2}}, ymm10, ymm30
vpaddq ymm10 {{k5}}, ymm10, ymm30
vpaddq ymm10 {{k2}}, ymm10, ymm17
vpermq ymm30, ymm2, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm10 {{k6}}, ymm10, ymm30
vpermq ymm30, ymm2, 230
vpsubq ymm10 {{k2}}, ymm10, ymm30
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqa64 ymm2, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm17, YMMWORD PTR [rdi+736]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm3, 229
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k7}}, ymm18, ymm17
vpermq ymm30, ymm16, 216
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpermq ymm30, ymm3, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpermq ymm30, ymm3, 230
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k4}}, ymm18, ymm16
vpxorq ymm11, ymm11, ymm11
vpermq ymm30, ymm3, 229
vpaddq ymm11 {{k2}}, ymm11, ymm30
vpaddq ymm11 {{k5}}, ymm11, ymm30
vpaddq ymm11 {{k2}}, ymm11, ymm17
vpermq ymm30, ymm3, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm11 {{k6}}, ymm11, ymm30
vpermq ymm30, ymm3, 230
vpsubq ymm11 {{k2}}, ymm11, ymm30
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqa64 ymm3, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm17, YMMWORD PTR [rdi+768]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm4, 229
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k7}}, ymm18, ymm17
vpermq ymm30, ymm16, 216
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpermq ymm30, ymm4, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpermq ymm30, ymm4, 230
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k4}}, ymm18, ymm16
vpxorq ymm12, ymm12, ymm12
vpermq ymm30, ymm4, 229
vpaddq ymm12 {{k2}}, ymm12, ymm30
vpaddq ymm12 {{k5}}, ymm12, ymm30
vpaddq ymm12 {{k2}}, ymm12, ymm17
vpermq ymm30, ymm4, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm12 {{k6}}, ymm12, ymm30
vpermq ymm30, ymm4, 230
vpsubq ymm12 {{k2}}, ymm12, ymm30
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqa64 ymm4, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm17, YMMWORD PTR [rdi+800]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm5, 229
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k7}}, ymm18, ymm17
vpermq ymm30, ymm16, 216
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpermq ymm30, ymm5, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpermq ymm30, ymm5, 230
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k4}}, ymm18, ymm16
vpxorq ymm13, ymm13, ymm13
vpermq ymm30, ymm5, 229
vpaddq ymm13 {{k2}}, ymm13, ymm30
vpaddq ymm13 {{k5}}, ymm13, ymm30
vpaddq ymm13 {{k2}}, ymm13, ymm17
vpermq ymm30, ymm5, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm13 {{k6}}, ymm13, ymm30
vpermq ymm30, ymm5, 230
vpsubq ymm13 {{k2}}, ymm13, ymm30
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqa64 ymm5, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm17, YMMWORD PTR [rdi+832]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm6, 229
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k7}}, ymm18, ymm17
vpermq ymm30, ymm16, 216
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpermq ymm30, ymm6, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpermq ymm30, ymm6, 230
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k4}}, ymm18, ymm16
vpxorq ymm14, ymm14, ymm14
vpermq ymm30, ymm6, 229
vpaddq ymm14 {{k2}}, ymm14, ymm30
vpaddq ymm14 {{k5}}, ymm14, ymm30
vpaddq ymm14 {{k2}}, ymm14, ymm17
vpermq ymm30, ymm6, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm14 {{k6}}, ymm14, ymm30
vpermq ymm30, ymm6, 230
vpsubq ymm14 {{k2}}, ymm14, ymm30
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqa64 ymm6, ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm17, YMMWORD PTR [rdi+864]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm7, 229
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k7}}, ymm18, ymm17
vpermq ymm30, ymm16, 216
vpaddq ymm18 {{k6}}, ymm18, ymm30
vpermq ymm30, ymm7, 36
vpsllq ymm30, ymm30, 2
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpermq ymm30, ymm7, 230
vpsubq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k4}}, ymm18, ymm16
vpxorq ymm15, ymm15, ymm15
vpermq ymm30, ymm7, 229
vpaddq ymm15 {{k2}}, ymm15, ymm30
vpaddq ymm15 {{k5}}, ymm15, ymm30
vpaddq ymm15 {{k2}}, ymm15, ymm17
vpermq ymm30, ymm7, 192
vpsllq ymm30, ymm30, 2
vpaddq ymm15 {{k6}}, ymm15, ymm30
vpermq ymm30, ymm7, 230
vpsubq ymm15 {{k2}}, ymm15, ymm30
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
vmovdqa64 ymm7, ymm18
call {vg_p384_mulni_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 3
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3776]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1920]
vmovdqu64 ymm19, YMMWORD PTR [rdi+640]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 233
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpermq ymm30, ymm0, 196
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2256]{{1to4}}
vpsubq ymm20 {{k4}}, ymm20, ymm0
vpermq ymm30, ymm0, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpermq ymm30, ymm0, 244
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm8, ymm8, ymm8
vpermq ymm30, ymm0, 200
vpaddq ymm8 {{k2}}, ymm8, ymm30
vpaddq ymm8 {{k3}}, ymm8, ymm30
vpaddq ymm8 {{k4}}, ymm8, ymm30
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
vmovdqa64 ymm0, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3808]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1952]
vmovdqu64 ymm19, YMMWORD PTR [rdi+672]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 233
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpermq ymm30, ymm1, 196
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2288]{{1to4}}
vpsubq ymm20 {{k4}}, ymm20, ymm1
vpermq ymm30, ymm1, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpermq ymm30, ymm1, 244
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm9, ymm9, ymm9
vpermq ymm30, ymm1, 200
vpaddq ymm9 {{k2}}, ymm9, ymm30
vpaddq ymm9 {{k3}}, ymm9, ymm30
vpaddq ymm9 {{k4}}, ymm9, ymm30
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
vmovdqa64 ymm1, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3840]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1984]
vmovdqu64 ymm19, YMMWORD PTR [rdi+704]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 233
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpermq ymm30, ymm2, 196
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2320]{{1to4}}
vpsubq ymm20 {{k4}}, ymm20, ymm2
vpermq ymm30, ymm2, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpermq ymm30, ymm2, 244
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm10, ymm10, ymm10
vpermq ymm30, ymm2, 200
vpaddq ymm10 {{k2}}, ymm10, ymm30
vpaddq ymm10 {{k3}}, ymm10, ymm30
vpaddq ymm10 {{k4}}, ymm10, ymm30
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
vmovdqa64 ymm2, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3872]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2016]
vmovdqu64 ymm19, YMMWORD PTR [rdi+736]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 233
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpermq ymm30, ymm3, 196
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2352]{{1to4}}
vpsubq ymm20 {{k4}}, ymm20, ymm3
vpermq ymm30, ymm3, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpermq ymm30, ymm3, 244
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm11, ymm11, ymm11
vpermq ymm30, ymm3, 200
vpaddq ymm11 {{k2}}, ymm11, ymm30
vpaddq ymm11 {{k3}}, ymm11, ymm30
vpaddq ymm11 {{k4}}, ymm11, ymm30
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
vmovdqa64 ymm3, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3904]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2048]
vmovdqu64 ymm19, YMMWORD PTR [rdi+768]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 233
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpermq ymm30, ymm4, 196
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2384]{{1to4}}
vpsubq ymm20 {{k4}}, ymm20, ymm4
vpermq ymm30, ymm4, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpermq ymm30, ymm4, 244
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm12, ymm12, ymm12
vpermq ymm30, ymm4, 200
vpaddq ymm12 {{k2}}, ymm12, ymm30
vpaddq ymm12 {{k3}}, ymm12, ymm30
vpaddq ymm12 {{k4}}, ymm12, ymm30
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
vmovdqa64 ymm4, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3936]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2080]
vmovdqu64 ymm19, YMMWORD PTR [rdi+800]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 233
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpermq ymm30, ymm5, 196
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2416]{{1to4}}
vpsubq ymm20 {{k4}}, ymm20, ymm5
vpermq ymm30, ymm5, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpermq ymm30, ymm5, 244
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm13, ymm13, ymm13
vpermq ymm30, ymm5, 200
vpaddq ymm13 {{k2}}, ymm13, ymm30
vpaddq ymm13 {{k3}}, ymm13, ymm30
vpaddq ymm13 {{k4}}, ymm13, ymm30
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
vmovdqa64 ymm5, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3968]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2112]
vmovdqu64 ymm19, YMMWORD PTR [rdi+832]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 233
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpermq ymm30, ymm6, 196
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2448]{{1to4}}
vpsubq ymm20 {{k4}}, ymm20, ymm6
vpermq ymm30, ymm6, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpermq ymm30, ymm6, 244
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm14, ymm14, ymm14
vpermq ymm30, ymm6, 200
vpaddq ymm14 {{k2}}, ymm14, ymm30
vpaddq ymm14 {{k3}}, ymm14, ymm30
vpaddq ymm14 {{k4}}, ymm14, ymm30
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
vmovdqa64 ymm6, ymm20
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vmovdqu64 ymm17, YMMWORD PTR [rdi+4000]
vmovdqu64 ymm18, YMMWORD PTR [rdi+2144]
vmovdqu64 ymm19, YMMWORD PTR [rdi+864]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 233
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpermq ymm30, ymm7, 196
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpaddq ymm20 {{k5}}, ymm20, ymm18
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2480]{{1to4}}
vpsubq ymm20 {{k4}}, ymm20, ymm7
vpermq ymm30, ymm7, 212
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpermq ymm30, ymm7, 244
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm15, ymm15, ymm15
vpermq ymm30, ymm7, 200
vpaddq ymm15 {{k2}}, ymm15, ymm30
vpaddq ymm15 {{k3}}, ymm15, ymm30
vpaddq ymm15 {{k4}}, ymm15, ymm30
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
vmovdqa64 ymm7, ymm20
call {vg_p384_mulni_ifma}
mov eax, 7
kmovw k6, eax
mov eax, 13
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3008]
vmovdqu64 ymm18, YMMWORD PTR [rdi+896]
vmovdqu64 ymm19, YMMWORD PTR [rdi+640]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [rdi+3016]{{1to4}}
vpermq ymm30, ymm0, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2512]{{1to4}}
vpermq ymm30, ymm16, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpermq ymm30, ymm0, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsllq ymm30, ymm0, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k7}}, ymm21, ymm18
vpermq ymm30, ymm0, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [rdi+3776], ymm20
vmovdqu64 YMMWORD PTR [rdi+896], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3040]
vmovdqu64 ymm18, YMMWORD PTR [rdi+928]
vmovdqu64 ymm19, YMMWORD PTR [rdi+672]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [rdi+3048]{{1to4}}
vpermq ymm30, ymm1, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2544]{{1to4}}
vpermq ymm30, ymm16, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpermq ymm30, ymm1, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsllq ymm30, ymm1, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k7}}, ymm21, ymm18
vpermq ymm30, ymm1, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [rdi+3808], ymm20
vmovdqu64 YMMWORD PTR [rdi+928], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3072]
vmovdqu64 ymm18, YMMWORD PTR [rdi+960]
vmovdqu64 ymm19, YMMWORD PTR [rdi+704]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [rdi+3080]{{1to4}}
vpermq ymm30, ymm2, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2576]{{1to4}}
vpermq ymm30, ymm16, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpermq ymm30, ymm2, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsllq ymm30, ymm2, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k7}}, ymm21, ymm18
vpermq ymm30, ymm2, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [rdi+3840], ymm20
vmovdqu64 YMMWORD PTR [rdi+960], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3104]
vmovdqu64 ymm18, YMMWORD PTR [rdi+992]
vmovdqu64 ymm19, YMMWORD PTR [rdi+736]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [rdi+3112]{{1to4}}
vpermq ymm30, ymm3, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2608]{{1to4}}
vpermq ymm30, ymm16, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpermq ymm30, ymm3, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsllq ymm30, ymm3, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k7}}, ymm21, ymm18
vpermq ymm30, ymm3, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [rdi+3872], ymm20
vmovdqu64 YMMWORD PTR [rdi+992], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3136]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1024]
vmovdqu64 ymm19, YMMWORD PTR [rdi+768]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [rdi+3144]{{1to4}}
vpermq ymm30, ymm4, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2640]{{1to4}}
vpermq ymm30, ymm16, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpermq ymm30, ymm4, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsllq ymm30, ymm4, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k7}}, ymm21, ymm18
vpermq ymm30, ymm4, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [rdi+3904], ymm20
vmovdqu64 YMMWORD PTR [rdi+1024], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3168]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1056]
vmovdqu64 ymm19, YMMWORD PTR [rdi+800]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [rdi+3176]{{1to4}}
vpermq ymm30, ymm5, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2672]{{1to4}}
vpermq ymm30, ymm16, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpermq ymm30, ymm5, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsllq ymm30, ymm5, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k7}}, ymm21, ymm18
vpermq ymm30, ymm5, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [rdi+3936], ymm20
vmovdqu64 YMMWORD PTR [rdi+1056], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3200]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1088]
vmovdqu64 ymm19, YMMWORD PTR [rdi+832]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [rdi+3208]{{1to4}}
vpermq ymm30, ymm6, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2704]{{1to4}}
vpermq ymm30, ymm16, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpermq ymm30, ymm6, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsllq ymm30, ymm6, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k7}}, ymm21, ymm18
vpermq ymm30, ymm6, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [rdi+3968], ymm20
vmovdqu64 YMMWORD PTR [rdi+1088], ymm21
vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3232]
vmovdqu64 ymm18, YMMWORD PTR [rdi+1120]
vmovdqu64 ymm19, YMMWORD PTR [rdi+864]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k6}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [rdi+3240]{{1to4}}
vpermq ymm30, ymm7, 164
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k5}}, ymm20, ymm30
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [rdi+2736]{{1to4}}
vpermq ymm30, ymm16, 229
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpermq ymm30, ymm7, 224
vpsllq ymm30, ymm30, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsllq ymm30, ymm7, 1
vpsubq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k7}}, ymm21, ymm18
vpermq ymm30, ymm7, 236
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [rdi+4000], ymm20
vmovdqu64 YMMWORD PTR [rdi+1120], ymm21
ret"#,
        vg_p384_mulni_ifma = sym self::vg_p384_mulni_ifma,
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
