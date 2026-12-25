//! Prototype.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mlkem_kg8_avx512() {
    core::arch::naked_asm!(
        r#"mov eax, 0x08
kmovw k1, eax
mov eax, 0x80
kmovw k2, eax
mov eax, 0x88
kmovw k3, eax
vpxord zmm10, zmm10, zmm10
xor eax, eax
mov [rdx], rax
mov rax, 0x8000000000000000
mov [rdx+8], rax
vpbroadcastq zmm0, QWORD PTR [rdi+0]
vpbroadcastq zmm1, QWORD PTR [rdi+8]
vpbroadcastq zmm16, QWORD PTR [rdi+16]
vpbroadcastq zmm17, QWORD PTR [rdi+24]
mov DWORD PTR [rdx+64], 2031616
mov DWORD PTR [rdx+68], 0
mov DWORD PTR [rdx+72], 2031617
mov DWORD PTR [rdx+76], 0
mov DWORD PTR [rdx+80], 2031618
mov DWORD PTR [rdx+84], 0
mov DWORD PTR [rdx+88], 0
mov DWORD PTR [rdx+92], 0
mov DWORD PTR [rdx+96], 2031872
mov DWORD PTR [rdx+100], 0
mov DWORD PTR [rdx+104], 2031873
mov DWORD PTR [rdx+108], 0
mov DWORD PTR [rdx+112], 2031874
mov DWORD PTR [rdx+116], 0
mov DWORD PTR [rdx+120], 0
mov DWORD PTR [rdx+124], 0
vmovdqu64 zmm18, ZMMWORD PTR [rdx+64]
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
vpxord zmm6, zmm6, zmm6
vpxord zmm7, zmm7, zmm7
vpxord zmm26, zmm26, zmm26
vpxord zmm27, zmm27, zmm27
vpxord zmm29, zmm29, zmm29
vpxord zmm30, zmm30, zmm30
vpxord zmm8, zmm8, zmm8
vpxord zmm9, zmm9, zmm9
vpbroadcastq zmm28, QWORD PTR [rdx+8]
mov r8, rdx
lea r8, [rdx+2368]
lea r9, [rdx+10560]
mov r10d, 0x1f00
mov r11, rdx
20:
vpxord zmm10, zmm10, zmm10
vpaddq zmm0 {{k3}}, zmm10, QWORD PTR [rsi+0]{{1to8}}
vpaddq zmm1 {{k3}}, zmm10, QWORD PTR [rsi+8]{{1to8}}
vpaddq zmm16 {{k3}}, zmm10, QWORD PTR [rsi+16]{{1to8}}
vpaddq zmm17 {{k3}}, zmm10, QWORD PTR [rsi+24]{{1to8}}
mov [r11+16], r10
lea rax, [r10+3]
mov [r11+24], rax
vpaddq zmm18 {{k1}}, zmm10, QWORD PTR [r11+16]{{1to8}}
vpaddq zmm18 {{k2}}, zmm10, QWORD PTR [r11+24]{{1to8}}
vpaddq zmm19 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm20 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm2 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm3 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm21 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm5 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm22 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm23 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm24 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm4 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm25 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm6 {{k3}}, zmm10, QWORD PTR [r11+8]{{1to8}}
vpaddq zmm7 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm26 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm27 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm28 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm29 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm30 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm8 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
vpaddq zmm9 {{k3}}, zmm10, QWORD PTR [r11+0]{{1to8}}
call {vg_keccak_regs8_avx512}
vpunpcklqdq zmm10, zmm0, zmm1
vpunpcklqdq zmm11, zmm16, zmm17
vpunpcklqdq zmm12, zmm18, zmm19
vpunpcklqdq zmm13, zmm20, zmm2
vshufi32x4 zmm14, zmm10, zmm11, 0x88
vshufi32x4 zmm10, zmm10, zmm11, 0xdd
vshufi32x4 zmm15, zmm12, zmm13, 0x88
vshufi32x4 zmm11, zmm12, zmm13, 0xdd
vshufi32x4 zmm12, zmm14, zmm15, 136
vmovdqu64 ZMMWORD PTR [r8+0], zmm12
vshufi32x4 zmm12, zmm14, zmm15, 221
vmovdqu64 ZMMWORD PTR [r9+0], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 136
vmovdqu64 ZMMWORD PTR [r8+1008], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 221
vmovdqu64 ZMMWORD PTR [r9+1008], zmm12
vpunpckhqdq zmm10, zmm0, zmm1
vpunpckhqdq zmm11, zmm16, zmm17
vpunpckhqdq zmm12, zmm18, zmm19
vpunpckhqdq zmm13, zmm20, zmm2
vshufi32x4 zmm14, zmm10, zmm11, 0x88
vshufi32x4 zmm10, zmm10, zmm11, 0xdd
vshufi32x4 zmm15, zmm12, zmm13, 0x88
vshufi32x4 zmm11, zmm12, zmm13, 0xdd
vshufi32x4 zmm12, zmm14, zmm15, 136
vmovdqu64 ZMMWORD PTR [r8+504], zmm12
vshufi32x4 zmm12, zmm14, zmm15, 221
vmovdqu64 ZMMWORD PTR [r9+504], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 136
vmovdqu64 ZMMWORD PTR [r8+1512], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 221
vmovdqu64 ZMMWORD PTR [r9+1512], zmm12
vpunpcklqdq zmm10, zmm3, zmm21
vpunpcklqdq zmm11, zmm5, zmm22
vpunpcklqdq zmm12, zmm23, zmm24
vpunpcklqdq zmm13, zmm4, zmm25
vshufi32x4 zmm14, zmm10, zmm11, 0x88
vshufi32x4 zmm10, zmm10, zmm11, 0xdd
vshufi32x4 zmm15, zmm12, zmm13, 0x88
vshufi32x4 zmm11, zmm12, zmm13, 0xdd
vshufi32x4 zmm12, zmm14, zmm15, 136
vmovdqu64 ZMMWORD PTR [r8+64], zmm12
vshufi32x4 zmm12, zmm14, zmm15, 221
vmovdqu64 ZMMWORD PTR [r9+64], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 136
vmovdqu64 ZMMWORD PTR [r8+1072], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 221
vmovdqu64 ZMMWORD PTR [r9+1072], zmm12
vpunpckhqdq zmm10, zmm3, zmm21
vpunpckhqdq zmm11, zmm5, zmm22
vpunpckhqdq zmm12, zmm23, zmm24
vpunpckhqdq zmm13, zmm4, zmm25
vshufi32x4 zmm14, zmm10, zmm11, 0x88
vshufi32x4 zmm10, zmm10, zmm11, 0xdd
vshufi32x4 zmm15, zmm12, zmm13, 0x88
vshufi32x4 zmm11, zmm12, zmm13, 0xdd
vshufi32x4 zmm12, zmm14, zmm15, 136
vmovdqu64 ZMMWORD PTR [r8+568], zmm12
vshufi32x4 zmm12, zmm14, zmm15, 221
vmovdqu64 ZMMWORD PTR [r9+568], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 136
vmovdqu64 ZMMWORD PTR [r8+1576], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 221
vmovdqu64 ZMMWORD PTR [r9+1576], zmm12
vpunpcklqdq zmm10, zmm24, zmm4
vpunpcklqdq zmm11, zmm25, zmm6
vpunpcklqdq zmm12, zmm7, zmm26
vpunpcklqdq zmm13, zmm27, zmm28
vshufi32x4 zmm14, zmm10, zmm11, 0x88
vshufi32x4 zmm10, zmm10, zmm11, 0xdd
vshufi32x4 zmm15, zmm12, zmm13, 0x88
vshufi32x4 zmm11, zmm12, zmm13, 0xdd
vshufi32x4 zmm12, zmm14, zmm15, 136
vmovdqu64 ZMMWORD PTR [r8+104], zmm12
vshufi32x4 zmm12, zmm14, zmm15, 221
vmovdqu64 ZMMWORD PTR [r9+104], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 136
vmovdqu64 ZMMWORD PTR [r8+1112], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 221
vmovdqu64 ZMMWORD PTR [r9+1112], zmm12
vpunpckhqdq zmm10, zmm24, zmm4
vpunpckhqdq zmm11, zmm25, zmm6
vpunpckhqdq zmm12, zmm7, zmm26
vpunpckhqdq zmm13, zmm27, zmm28
vshufi32x4 zmm14, zmm10, zmm11, 0x88
vshufi32x4 zmm10, zmm10, zmm11, 0xdd
vshufi32x4 zmm15, zmm12, zmm13, 0x88
vshufi32x4 zmm11, zmm12, zmm13, 0xdd
vshufi32x4 zmm12, zmm14, zmm15, 136
vmovdqu64 ZMMWORD PTR [r8+608], zmm12
vshufi32x4 zmm12, zmm14, zmm15, 221
vmovdqu64 ZMMWORD PTR [r9+608], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 136
vmovdqu64 ZMMWORD PTR [r8+1616], zmm12
vshufi32x4 zmm12, zmm10, zmm11, 221
vmovdqu64 ZMMWORD PTR [r9+1616], zmm12
add r8, 168
add r9, 168
add r10, 1
cmp r10, 0x1f03
jne 20b
vmovdqu64 YMMWORD PTR [r11+0], ymm0
vextracti64x4 YMMWORD PTR [r11+8192], zmm0, 1
vmovdqu64 YMMWORD PTR [r11+32], ymm1
vextracti64x4 YMMWORD PTR [r11+8224], zmm1, 1
vmovdqu64 YMMWORD PTR [r11+64], ymm16
vextracti64x4 YMMWORD PTR [r11+8256], zmm16, 1
vmovdqu64 YMMWORD PTR [r11+96], ymm17
vextracti64x4 YMMWORD PTR [r11+8288], zmm17, 1
vmovdqu64 YMMWORD PTR [r11+128], ymm18
vextracti64x4 YMMWORD PTR [r11+8320], zmm18, 1
vmovdqu64 YMMWORD PTR [r11+160], ymm19
vextracti64x4 YMMWORD PTR [r11+8352], zmm19, 1
vmovdqu64 YMMWORD PTR [r11+192], ymm20
vextracti64x4 YMMWORD PTR [r11+8384], zmm20, 1
vmovdqu64 YMMWORD PTR [r11+224], ymm2
vextracti64x4 YMMWORD PTR [r11+8416], zmm2, 1
vmovdqu64 YMMWORD PTR [r11+256], ymm3
vextracti64x4 YMMWORD PTR [r11+8448], zmm3, 1
vmovdqu64 YMMWORD PTR [r11+288], ymm21
vextracti64x4 YMMWORD PTR [r11+8480], zmm21, 1
vmovdqu64 YMMWORD PTR [r11+320], ymm5
vextracti64x4 YMMWORD PTR [r11+8512], zmm5, 1
vmovdqu64 YMMWORD PTR [r11+352], ymm22
vextracti64x4 YMMWORD PTR [r11+8544], zmm22, 1
vmovdqu64 YMMWORD PTR [r11+384], ymm23
vextracti64x4 YMMWORD PTR [r11+8576], zmm23, 1
vmovdqu64 YMMWORD PTR [r11+416], ymm24
vextracti64x4 YMMWORD PTR [r11+8608], zmm24, 1
vmovdqu64 YMMWORD PTR [r11+448], ymm4
vextracti64x4 YMMWORD PTR [r11+8640], zmm4, 1
vmovdqu64 YMMWORD PTR [r11+480], ymm25
vextracti64x4 YMMWORD PTR [r11+8672], zmm25, 1
vmovdqu64 YMMWORD PTR [r11+512], ymm6
vextracti64x4 YMMWORD PTR [r11+8704], zmm6, 1
vmovdqu64 YMMWORD PTR [r11+544], ymm7
vextracti64x4 YMMWORD PTR [r11+8736], zmm7, 1
vmovdqu64 YMMWORD PTR [r11+576], ymm26
vextracti64x4 YMMWORD PTR [r11+8768], zmm26, 1
vmovdqu64 YMMWORD PTR [r11+608], ymm27
vextracti64x4 YMMWORD PTR [r11+8800], zmm27, 1
vmovdqu64 YMMWORD PTR [r11+640], ymm28
vextracti64x4 YMMWORD PTR [r11+8832], zmm28, 1
vmovdqu64 YMMWORD PTR [r11+672], ymm29
vextracti64x4 YMMWORD PTR [r11+8864], zmm29, 1
vmovdqu64 YMMWORD PTR [r11+704], ymm30
vextracti64x4 YMMWORD PTR [r11+8896], zmm30, 1
vmovdqu64 YMMWORD PTR [r11+736], ymm8
vextracti64x4 YMMWORD PTR [r11+8928], zmm8, 1
vmovdqu64 YMMWORD PTR [r11+768], ymm9
vextracti64x4 YMMWORD PTR [r11+8960], zmm9, 1
vzeroupper
ret
.p2align 6"#,
        vg_keccak_regs8_avx512 = sym crate::mldsa44::vg_keccak_regs8_avx512::vg_keccak_regs8_avx512,
    )
}
