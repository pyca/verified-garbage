// Prototype (bench/ only): AVX-512 `vg_mldsa_use_hint_pack`, 64 coefficients a pass. Not generated, not proven.
#![allow(dead_code)]

#[repr(C, align(64))]
pub(crate) struct ZTab(pub [u8; 256]);
pub(crate) static VG_W1Z_TBL: ZTab = ZTab([0, 0, 8, 0, 16, 0, 24, 0, 2, 0, 10, 0, 18, 0, 26, 0, 4, 0, 12, 0, 20, 0, 28, 0, 6, 0, 14, 0, 22, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 9, 0, 16, 0, 17, 0, 24, 0, 25, 0, 2, 0, 3, 0, 10, 0, 11, 0, 18, 0, 19, 0, 26, 0, 27, 0, 4, 0, 5, 0, 12, 0, 13, 0, 20, 0, 21, 0, 28, 0, 29, 0, 6, 0, 7, 0, 14, 0, 15, 0, 22, 0, 23, 0, 30, 0, 31, 0, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 128, 128, 128, 128, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 128, 128, 128, 128, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 128, 128, 128, 128, 0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 128, 128, 128, 128, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 8, 0, 0, 0, 9, 0, 0, 0, 10, 0, 0, 0, 12, 0, 0, 0, 13, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mldsa_use_hint_pack_avx2() {
    core::arch::naked_asm!(
        r#"mov edx, edx
cmp edx, 261888
mov r8, rcx
lea rax, [rip + {tbl}]
je 20f
vmovdqu32 zmm5, [rax+64]
vmovdqu32 zmm6, [rax+128]
vmovdqu32 zmm7, [rax+192]
mov eax, 95487
vpbroadcastd zmm8, eax
mov eax, 1477859350
vpbroadcastd zmm9, eax
mov eax, 2883628
vpbroadcastd zmm10, eax
mov eax, 4194305
vpbroadcastd zmm11, eax
mov eax, 268435457
vpbroadcastd zmm12, eax
mov eax, 48759528
vpbroadcastd zmm14, eax
mov eax, 24379764
vpbroadcastd zmm15, eax
mov ecx, 4
22:
vmovdqu32 zmm0, [rsi+0]
vmovdqu32 zmm1, [rsi+64]
vmovdqu32 zmm2, [rdi+0]
vmovdqu32 zmm3, [rdi+64]
vpaddd zmm0, zmm0, zmm8
vpaddd zmm1, zmm1, zmm8
vpsrld zmm0, zmm0, 8
vpsrld zmm1, zmm1, 8
vpackssdw zmm0, zmm0, zmm1
vpackssdw zmm2, zmm2, zmm3
vmovdqa64 zmm1, zmm0
vpmulhw zmm0, zmm0, zmm9
vpsrlw zmm0, zmm0, 8
vpmullw zmm3, zmm0, zmm14
vpaddw zmm3, zmm3, zmm15
vpsubw zmm3, zmm3, zmm1
vpsraw zmm3, zmm3, 15
vpandq zmm3, zmm3, zmm2
vpaddw zmm3, zmm3, zmm3
vpsubw zmm0, zmm0, zmm2
vpaddw zmm0, zmm0, zmm3
vpsraw zmm1, zmm0, 15
vpandq zmm1, zmm1, zmm10
vpaddw zmm0, zmm0, zmm1
vpsubw zmm1, zmm0, zmm10
vpsraw zmm1, zmm1, 15
vpandq zmm0, zmm0, zmm1
vpmaddwd zmm0, zmm0, zmm11
vmovdqa64 zmm4, zmm0
vmovdqu32 zmm0, [rsi+128]
vmovdqu32 zmm1, [rsi+192]
vmovdqu32 zmm2, [rdi+128]
vmovdqu32 zmm3, [rdi+192]
vpaddd zmm0, zmm0, zmm8
vpaddd zmm1, zmm1, zmm8
vpsrld zmm0, zmm0, 8
vpsrld zmm1, zmm1, 8
vpackssdw zmm0, zmm0, zmm1
vpackssdw zmm2, zmm2, zmm3
vmovdqa64 zmm1, zmm0
vpmulhw zmm0, zmm0, zmm9
vpsrlw zmm0, zmm0, 8
vpmullw zmm3, zmm0, zmm14
vpaddw zmm3, zmm3, zmm15
vpsubw zmm3, zmm3, zmm1
vpsraw zmm3, zmm3, 15
vpandq zmm3, zmm3, zmm2
vpaddw zmm3, zmm3, zmm3
vpsubw zmm0, zmm0, zmm2
vpaddw zmm0, zmm0, zmm3
vpsraw zmm1, zmm0, 15
vpandq zmm1, zmm1, zmm10
vpaddw zmm0, zmm0, zmm1
vpsubw zmm1, zmm0, zmm10
vpsraw zmm1, zmm1, 15
vpandq zmm0, zmm0, zmm1
vpmaddwd zmm0, zmm0, zmm11
vpackssdw zmm4, zmm4, zmm0
vpmaddwd zmm4, zmm4, zmm12
vpermw zmm4, zmm5, zmm4
vpshufb zmm4, zmm4, zmm6
vpermt2d zmm4, zmm7, zmm4
vmovdqu [r8], ymm4
vextracti32x4 xmm0, zmm4, 2
vmovdqu [r8+32], xmm0
add r8, 48
add rdi, 256
add rsi, 256
sub rcx, 1
jne 22b
jmp 21f
20:
vmovdqu32 zmm5, [rax]
mov eax, 262143
vpbroadcastd zmm8, eax
mov eax, 1074806800
vpbroadcastd zmm9, eax
mov eax, 983055
vpbroadcastd zmm10, eax
mov eax, 1048577
vpbroadcastd zmm11, eax
mov eax, 16777217
vpbroadcastd zmm12, eax
mov eax, 134088702
vpbroadcastd zmm14, eax
mov eax, 67044351
vpbroadcastd zmm15, eax
mov ecx, 4
23:
vmovdqu32 zmm0, [rsi+0]
vmovdqu32 zmm1, [rsi+64]
vmovdqu32 zmm2, [rdi+0]
vmovdqu32 zmm3, [rdi+64]
vpaddd zmm0, zmm0, zmm8
vpaddd zmm1, zmm1, zmm8
vpsrld zmm0, zmm0, 8
vpsrld zmm1, zmm1, 8
vpackssdw zmm0, zmm0, zmm1
vpackssdw zmm2, zmm2, zmm3
vmovdqa64 zmm1, zmm0
vpmulhw zmm0, zmm0, zmm9
vpsrlw zmm0, zmm0, 9
vpmullw zmm3, zmm0, zmm14
vpaddw zmm3, zmm3, zmm15
vpsubw zmm3, zmm3, zmm1
vpsraw zmm3, zmm3, 15
vpandq zmm3, zmm3, zmm2
vpaddw zmm3, zmm3, zmm3
vpsubw zmm0, zmm0, zmm2
vpaddw zmm0, zmm0, zmm3
vpandq zmm0, zmm0, zmm10
vpmaddwd zmm0, zmm0, zmm11
vmovdqa64 zmm4, zmm0
vmovdqu32 zmm0, [rsi+128]
vmovdqu32 zmm1, [rsi+192]
vmovdqu32 zmm2, [rdi+128]
vmovdqu32 zmm3, [rdi+192]
vpaddd zmm0, zmm0, zmm8
vpaddd zmm1, zmm1, zmm8
vpsrld zmm0, zmm0, 8
vpsrld zmm1, zmm1, 8
vpackssdw zmm0, zmm0, zmm1
vpackssdw zmm2, zmm2, zmm3
vmovdqa64 zmm1, zmm0
vpmulhw zmm0, zmm0, zmm9
vpsrlw zmm0, zmm0, 9
vpmullw zmm3, zmm0, zmm14
vpaddw zmm3, zmm3, zmm15
vpsubw zmm3, zmm3, zmm1
vpsraw zmm3, zmm3, 15
vpandq zmm3, zmm3, zmm2
vpaddw zmm3, zmm3, zmm3
vpsubw zmm0, zmm0, zmm2
vpaddw zmm0, zmm0, zmm3
vpandq zmm0, zmm0, zmm10
vpmaddwd zmm0, zmm0, zmm11
vpackssdw zmm4, zmm4, zmm0
vpmaddwd zmm4, zmm4, zmm12
vpermw zmm4, zmm5, zmm4
vmovdqu [r8], ymm4
add r8, 32
add rdi, 256
add rsi, 256
sub rcx, 1
jne 23b
21:
vzeroupper
ret
.p2align 6"#,
        tbl = sym VG_W1Z_TBL,
    )
}
