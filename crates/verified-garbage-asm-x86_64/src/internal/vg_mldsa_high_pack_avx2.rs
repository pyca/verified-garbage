// Prototype (bench/ only): the generated code of `vg_mldsa_high_pack_avx512` (Lean, unproven yet) in place of `vg_mldsa_high_pack_avx2`.
#![allow(dead_code)]

#[repr(C, align(64))]
pub(crate) struct ZTab(pub [u8; 256]);
pub(crate) static VG_W1Z_TBL: ZTab = ZTab([0, 0, 8, 0, 16, 0, 24, 0, 2, 0, 10, 0, 18, 0, 26, 0, 4, 0, 12, 0, 20, 0, 28, 0, 6, 0, 14, 0, 22, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 9, 0, 16, 0, 17, 0, 24, 0, 25, 0, 2, 0, 3, 0, 10, 0, 11, 0, 18, 0, 19, 0, 26, 0, 27, 0, 4, 0, 5, 0, 12, 0, 13, 0, 20, 0, 21, 0, 28, 0, 29, 0, 6, 0, 7, 0, 14, 0, 15, 0, 22, 0, 23, 0, 30, 0, 31, 0, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 128, 128, 128, 128, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 128, 128, 128, 128, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 128, 128, 128, 128, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 128, 128, 128, 128, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 0, 10, 0, 0, 0, 12, 0, 0, 0, 13, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_high_pack_avx2() {
    core::arch::naked_asm!(
        r#"mov esi, esi
cmp esi, 261888
mov rsi, rdi
mov r8, rdx
je 20f
lea rax, [rip + {tbl}]
vmovdqu32 zmm5, ZMMWORD PTR [rax+64]
vmovdqu32 zmm6, ZMMWORD PTR [rax+128]
vmovdqu32 zmm7, ZMMWORD PTR [rax+192]
mov eax, 95487
vmovq xmm8, rax
vpbroadcastd ymm8, xmm8
vpbroadcastq zmm8, xmm8
mov eax, 1477859350
vmovq xmm9, rax
vpbroadcastd ymm9, xmm9
vpbroadcastq zmm9, xmm9
mov eax, 2883628
vmovq xmm10, rax
vpbroadcastd ymm10, xmm10
vpbroadcastq zmm10, xmm10
mov eax, 4194305
vmovq xmm11, rax
vpbroadcastd ymm11, xmm11
vpbroadcastq zmm11, xmm11
mov eax, 268435457
vmovq xmm12, rax
vpbroadcastd ymm12, xmm12
vpbroadcastq zmm12, xmm12
mov ecx, 4
22:
vmovdqu32 zmm0, ZMMWORD PTR [rsi]
vmovdqu32 zmm1, ZMMWORD PTR [rsi+64]
vpaddd zmm0, zmm0, zmm8
vpaddd zmm1, zmm1, zmm8
vpsrld zmm0, zmm0, 8
vpsrld zmm1, zmm1, 8
vpackssdw zmm0, zmm0, zmm1
vpmulhw zmm0, zmm0, zmm9
vpsrlw zmm0, zmm0, 8
vpsubw zmm1, zmm0, zmm10
vpsrlw zmm1, zmm1, 15
vpmullw zmm0, zmm0, zmm1
vpmaddwd zmm4, zmm0, zmm11
vmovdqu32 zmm0, ZMMWORD PTR [rsi+128]
vmovdqu32 zmm1, ZMMWORD PTR [rsi+192]
vpaddd zmm0, zmm0, zmm8
vpaddd zmm1, zmm1, zmm8
vpsrld zmm0, zmm0, 8
vpsrld zmm1, zmm1, 8
vpackssdw zmm0, zmm0, zmm1
vpmulhw zmm0, zmm0, zmm9
vpsrlw zmm0, zmm0, 8
vpsubw zmm1, zmm0, zmm10
vpsrlw zmm1, zmm1, 15
vpmullw zmm0, zmm0, zmm1
vpmaddwd zmm0, zmm0, zmm11
vpackssdw zmm4, zmm4, zmm0
vpmaddwd zmm4, zmm4, zmm12
vpermw zmm4, zmm5, zmm4
vpshufb zmm4, zmm4, zmm6
vpermt2d zmm4, zmm7, zmm4
vmovdqu YMMWORD PTR [r8], ymm4
vextracti32x4 xmm0, zmm4, 2
vmovdqu XMMWORD PTR [r8+32], xmm0
add r8, 48
add rsi, 256
sub rcx, 1
jne 22b
jmp 21f
20:
lea rax, [rip + {tbl}]
vmovdqu32 zmm5, ZMMWORD PTR [rax]
mov eax, 262143
vmovq xmm8, rax
vpbroadcastd ymm8, xmm8
vpbroadcastq zmm8, xmm8
mov eax, 1074806800
vmovq xmm9, rax
vpbroadcastd ymm9, xmm9
vpbroadcastq zmm9, xmm9
mov eax, 983055
vmovq xmm10, rax
vpbroadcastd ymm10, xmm10
vpbroadcastq zmm10, xmm10
mov eax, 1048577
vmovq xmm11, rax
vpbroadcastd ymm11, xmm11
vpbroadcastq zmm11, xmm11
mov eax, 16777217
vmovq xmm12, rax
vpbroadcastd ymm12, xmm12
vpbroadcastq zmm12, xmm12
mov ecx, 4
23:
vmovdqu32 zmm0, ZMMWORD PTR [rsi]
vmovdqu32 zmm1, ZMMWORD PTR [rsi+64]
vpaddd zmm0, zmm0, zmm8
vpaddd zmm1, zmm1, zmm8
vpsrld zmm0, zmm0, 8
vpsrld zmm1, zmm1, 8
vpackssdw zmm0, zmm0, zmm1
vpmulhw zmm0, zmm0, zmm9
vpsrlw zmm0, zmm0, 9
vpandq zmm0, zmm0, zmm10
vpmaddwd zmm4, zmm0, zmm11
vmovdqu32 zmm0, ZMMWORD PTR [rsi+128]
vmovdqu32 zmm1, ZMMWORD PTR [rsi+192]
vpaddd zmm0, zmm0, zmm8
vpaddd zmm1, zmm1, zmm8
vpsrld zmm0, zmm0, 8
vpsrld zmm1, zmm1, 8
vpackssdw zmm0, zmm0, zmm1
vpmulhw zmm0, zmm0, zmm9
vpsrlw zmm0, zmm0, 9
vpandq zmm0, zmm0, zmm10
vpmaddwd zmm0, zmm0, zmm11
vpackssdw zmm4, zmm4, zmm0
vpmaddwd zmm4, zmm4, zmm12
vpermw zmm4, zmm5, zmm4
vmovdqu YMMWORD PTR [r8], ymm4
add r8, 32
add rsi, 256
sub rcx, 1
jne 23b
21:
vzeroupper
ret"#,
        tbl = sym VG_W1Z_TBL,
    )
}
