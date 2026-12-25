//! Prototype.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mlkem_prf8_avx512() {
    core::arch::naked_asm!(
        r#"vpbroadcastq zmm0, QWORD PTR [rsi+0]
vpbroadcastq zmm1, QWORD PTR [rsi+8]
vpbroadcastq zmm16, QWORD PTR [rsi+16]
vpbroadcastq zmm17, QWORD PTR [rsi+24]
mov eax, 1
vmovq xmm10, r9
mov rax, 0x0706050403020100
vmovq xmm11, rax
vpmovzxbq zmm11, xmm11
vpbroadcastq zmm10, xmm10
vpaddq zmm18, zmm10, zmm11
vpxord zmm19, zmm19, zmm19
vpxord zmm20, zmm20, zmm20
vpxord zmm2, zmm2, zmm2
vpxord zmm3, zmm3, zmm3
vpxord zmm21, zmm21, zmm21
vpxord zmm5, zmm5, zmm5
vpxord zmm22, zmm22, zmm22
vpxord zmm23, zmm23, zmm23
vpxord zmm24, zmm24, zmm24
vpxord zmm4, zmm4, zmm4
vpxord zmm25, zmm25, zmm25
vpxord zmm7, zmm7, zmm7
vpxord zmm26, zmm26, zmm26
vpxord zmm27, zmm27, zmm27
vpxord zmm28, zmm28, zmm28
vpxord zmm29, zmm29, zmm29
vpxord zmm30, zmm30, zmm30
vpxord zmm8, zmm8, zmm8
vpxord zmm9, zmm9, zmm9
mov rax, 0x8000000000000000
vpbroadcastq zmm6, rax
mov r10, rdx
call {vg_keccak_regs8_avx512}
vpunpcklqdq zmm10, zmm0, zmm1
vpunpckhqdq zmm11, zmm0, zmm1
vpunpcklqdq zmm12, zmm16, zmm17
vpunpckhqdq zmm13, zmm16, zmm17
vpunpcklqdq zmm14, zmm18, zmm19
vpunpckhqdq zmm15, zmm18, zmm19
vpunpcklqdq zmm31, zmm20, zmm2
vpunpckhqdq zmm2, zmm20, zmm2
vshufi32x4 zmm0, zmm10, zmm12, 0x88
vshufi32x4 zmm1, zmm10, zmm12, 0xdd
vshufi32x4 zmm16, zmm14, zmm31, 0x88
vshufi32x4 zmm17, zmm14, zmm31, 0xdd
vshufi32x4 zmm18, zmm0, zmm16, 136
vmovdqu64 ZMMWORD PTR [r8+0], zmm18
vshufi32x4 zmm18, zmm0, zmm16, 221
vmovdqu64 ZMMWORD PTR [r8+512], zmm18
vshufi32x4 zmm18, zmm1, zmm17, 136
vmovdqu64 ZMMWORD PTR [r8+256], zmm18
vshufi32x4 zmm18, zmm1, zmm17, 221
vmovdqu64 ZMMWORD PTR [r8+768], zmm18
vshufi32x4 zmm0, zmm11, zmm13, 0x88
vshufi32x4 zmm1, zmm11, zmm13, 0xdd
vshufi32x4 zmm16, zmm15, zmm2, 0x88
vshufi32x4 zmm17, zmm15, zmm2, 0xdd
vshufi32x4 zmm18, zmm0, zmm16, 136
vmovdqu64 ZMMWORD PTR [r8+128], zmm18
vshufi32x4 zmm18, zmm0, zmm16, 221
vmovdqu64 ZMMWORD PTR [r8+640], zmm18
vshufi32x4 zmm18, zmm1, zmm17, 136
vmovdqu64 ZMMWORD PTR [r8+384], zmm18
vshufi32x4 zmm18, zmm1, zmm17, 221
vmovdqu64 ZMMWORD PTR [r8+896], zmm18
vpunpcklqdq zmm10, zmm3, zmm21
vpunpckhqdq zmm11, zmm3, zmm21
vpunpcklqdq zmm12, zmm5, zmm22
vpunpckhqdq zmm13, zmm5, zmm22
vpunpcklqdq zmm14, zmm23, zmm24
vpunpckhqdq zmm15, zmm23, zmm24
vpunpcklqdq zmm31, zmm4, zmm25
vpunpckhqdq zmm25, zmm4, zmm25
vshufi32x4 zmm3, zmm10, zmm12, 0x88
vshufi32x4 zmm21, zmm10, zmm12, 0xdd
vshufi32x4 zmm5, zmm14, zmm31, 0x88
vshufi32x4 zmm22, zmm14, zmm31, 0xdd
vshufi32x4 zmm23, zmm3, zmm5, 136
vmovdqu64 ZMMWORD PTR [r8+64], zmm23
vshufi32x4 zmm23, zmm3, zmm5, 221
vmovdqu64 ZMMWORD PTR [r8+576], zmm23
vshufi32x4 zmm23, zmm21, zmm22, 136
vmovdqu64 ZMMWORD PTR [r8+320], zmm23
vshufi32x4 zmm23, zmm21, zmm22, 221
vmovdqu64 ZMMWORD PTR [r8+832], zmm23
vshufi32x4 zmm3, zmm11, zmm13, 0x88
vshufi32x4 zmm21, zmm11, zmm13, 0xdd
vshufi32x4 zmm5, zmm15, zmm25, 0x88
vshufi32x4 zmm22, zmm15, zmm25, 0xdd
vshufi32x4 zmm23, zmm3, zmm5, 136
vmovdqu64 ZMMWORD PTR [r8+192], zmm23
vshufi32x4 zmm23, zmm3, zmm5, 221
vmovdqu64 ZMMWORD PTR [r8+704], zmm23
vshufi32x4 zmm23, zmm21, zmm22, 136
vmovdqu64 ZMMWORD PTR [r8+448], zmm23
vshufi32x4 zmm23, zmm21, zmm22, 221
vmovdqu64 ZMMWORD PTR [r8+960], zmm23
vzeroupper
ret
.p2align 6"#,
        vg_keccak_regs8_avx512 = sym crate::mldsa44::vg_keccak_regs8_avx512::vg_keccak_regs8_avx512,
    )
}
