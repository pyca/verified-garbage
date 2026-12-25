//! Prototype.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_mlkem16_sample_hashe_vbmi2() {
    core::arch::naked_asm!(
        r#"mov [rdx+4384], rbx
mov [rdx+4392], r15
mov [rdx+4400], r12
mov [rdx+4408], r13
mov [rdx+4416], r14
mov rbx, rdx
mov r12, rdi
mov r13, rsi
mov r14d, 1
vpbroadcastq ymm10, QWORD PTR [rdi+0]
vmovq xmm11, QWORD PTR [rbx+6720]
vpblendd ymm10, ymm10, ymm11, 3
vmovdqa64 ymm0, ymm10
vpbroadcastq ymm10, QWORD PTR [rdi+8]
vmovq xmm11, QWORD PTR [rbx+6728]
vpblendd ymm10, ymm10, ymm11, 3
vmovdqa64 ymm1, ymm10
vpbroadcastq ymm10, QWORD PTR [rdi+16]
vmovq xmm11, QWORD PTR [rbx+6736]
vpblendd ymm10, ymm10, ymm11, 3
vmovdqa64 ymm16, ymm10
vpbroadcastq ymm10, QWORD PTR [rdi+24]
vmovq xmm11, QWORD PTR [rbx+6744]
vpblendd ymm10, ymm10, ymm11, 3
vmovdqa64 ymm17, ymm10
movzx eax, r8w
or eax, 0x1f0000
vmovq xmm10, QWORD PTR [rbx+6752]
vpinsrq xmm10, xmm10, rax, 1
shr r8, 16
movzx eax, r8w
or eax, 0x1f0000
vmovq xmm11, rax
shr r8, 16
movzx eax, r8w
or eax, 0x1f0000
vpinsrq xmm11, xmm11, rax, 1
vinserti128 ymm10, ymm10, xmm11, 1
vmovdqa64 ymm18, ymm10
vmovq xmm19, QWORD PTR [rbx+6760]
vmovq xmm20, QWORD PTR [rbx+6768]
vmovq xmm2, QWORD PTR [rbx+6776]
vmovq xmm3, QWORD PTR [rbx+6784]
vmovq xmm21, QWORD PTR [rbx+6792]
vmovq xmm5, QWORD PTR [rbx+6800]
vmovq xmm22, QWORD PTR [rbx+6808]
vmovq xmm23, QWORD PTR [rbx+6816]
vmovq xmm24, QWORD PTR [rbx+6824]
vmovq xmm4, QWORD PTR [rbx+6832]
vmovq xmm25, QWORD PTR [rbx+6840]
vmovq xmm6, QWORD PTR [rbx+6848]
vmovq xmm7, QWORD PTR [rbx+6856]
vmovq xmm26, QWORD PTR [rbx+6864]
vmovq xmm27, QWORD PTR [rbx+6872]
mov rax, 0x8000000000000000
vmovq xmm10, rax
vpbroadcastq ymm10, xmm10
vmovq xmm11, QWORD PTR [rbx+6880]
vpblendd ymm10, ymm10, ymm11, 3
vmovdqa64 ymm28, ymm10
vmovq xmm29, QWORD PTR [rbx+6888]
vmovq xmm30, QWORD PTR [rbx+6896]
vmovq xmm8, QWORD PTR [rbx+6904]
vmovq xmm9, QWORD PTR [rbx+6912]
mov r8, rcx
lea r15, [rbx+2368]
mov r10d, 3
20:
vmovq xmm10, QWORD PTR [r8+0]
vpxorq ymm0, ymm0, ymm10
vmovq xmm10, QWORD PTR [r8+8]
vpxorq ymm1, ymm1, ymm10
vmovq xmm10, QWORD PTR [r8+16]
vpxorq ymm16, ymm16, ymm10
vmovq xmm10, QWORD PTR [r8+24]
vpxorq ymm17, ymm17, ymm10
vmovq xmm10, QWORD PTR [r8+32]
vpxorq ymm18, ymm18, ymm10
vmovq xmm10, QWORD PTR [r8+40]
vpxorq ymm19, ymm19, ymm10
vmovq xmm10, QWORD PTR [r8+48]
vpxorq ymm20, ymm20, ymm10
vmovq xmm10, QWORD PTR [r8+56]
vpxorq ymm2, ymm2, ymm10
vmovq xmm10, QWORD PTR [r8+64]
vpxorq ymm3, ymm3, ymm10
vmovq xmm10, QWORD PTR [r8+72]
vpxorq ymm21, ymm21, ymm10
vmovq xmm10, QWORD PTR [r8+80]
vpxorq ymm5, ymm5, ymm10
vmovq xmm10, QWORD PTR [r8+88]
vpxorq ymm22, ymm22, ymm10
vmovq xmm10, QWORD PTR [r8+96]
vpxorq ymm23, ymm23, ymm10
vmovq xmm10, QWORD PTR [r8+104]
vpxorq ymm24, ymm24, ymm10
vmovq xmm10, QWORD PTR [r8+112]
vpxorq ymm4, ymm4, ymm10
vmovq xmm10, QWORD PTR [r8+120]
vpxorq ymm25, ymm25, ymm10
vmovq xmm10, QWORD PTR [r8+128]
vpxorq ymm6, ymm6, ymm10
add r8, 136
call {vg_keccak_regs4_avx512}
vpunpcklqdq ymm14, ymm0, ymm1
vpunpckhqdq ymm31, ymm0, ymm1
vpunpcklqdq ymm12, ymm16, ymm17
vpunpckhqdq ymm13, ymm16, ymm17
vshufi64x2 ymm10, ymm31, ymm13, 0
vmovdqu [r15+0], ymm10
vshufi64x2 ymm10, ymm14, ymm12, 3
vmovdqu [r15+504], ymm10
vshufi64x2 ymm10, ymm31, ymm13, 3
vmovdqu [r15+1008], ymm10
vpunpcklqdq ymm14, ymm18, ymm19
vpunpckhqdq ymm31, ymm18, ymm19
vpunpcklqdq ymm12, ymm20, ymm2
vpunpckhqdq ymm13, ymm20, ymm2
vshufi64x2 ymm10, ymm31, ymm13, 0
vmovdqu [r15+32], ymm10
vshufi64x2 ymm10, ymm14, ymm12, 3
vmovdqu [r15+536], ymm10
vshufi64x2 ymm10, ymm31, ymm13, 3
vmovdqu [r15+1040], ymm10
vpunpcklqdq ymm14, ymm3, ymm21
vpunpckhqdq ymm31, ymm3, ymm21
vpunpcklqdq ymm12, ymm5, ymm22
vpunpckhqdq ymm13, ymm5, ymm22
vshufi64x2 ymm10, ymm31, ymm13, 0
vmovdqu [r15+64], ymm10
vshufi64x2 ymm10, ymm14, ymm12, 3
vmovdqu [r15+568], ymm10
vshufi64x2 ymm10, ymm31, ymm13, 3
vmovdqu [r15+1072], ymm10
vpunpcklqdq ymm14, ymm23, ymm24
vpunpckhqdq ymm31, ymm23, ymm24
vpunpcklqdq ymm12, ymm4, ymm25
vpunpckhqdq ymm13, ymm4, ymm25
vshufi64x2 ymm10, ymm31, ymm13, 0
vmovdqu [r15+96], ymm10
vshufi64x2 ymm10, ymm14, ymm12, 3
vmovdqu [r15+600], ymm10
vshufi64x2 ymm10, ymm31, ymm13, 3
vmovdqu [r15+1104], ymm10
vpunpcklqdq ymm14, ymm6, ymm7
vpunpckhqdq ymm31, ymm6, ymm7
vpunpcklqdq ymm12, ymm26, ymm27
vpunpckhqdq ymm13, ymm26, ymm27
vshufi64x2 ymm10, ymm31, ymm13, 0
vmovdqu [r15+128], ymm10
vshufi64x2 ymm10, ymm14, ymm12, 3
vmovdqu [r15+632], ymm10
vshufi64x2 ymm10, ymm31, ymm13, 3
vmovdqu [r15+1136], ymm10
vmovdqa64 ymm10, ymm28
vmovhps QWORD PTR [r15+160], xmm10
vextracti128 xmm10, ymm10, 1
vmovq QWORD PTR [r15+664], xmm10
vmovhps QWORD PTR [r15+1168], xmm10
add r15, 168
sub r10, 1
jne 20b
vmovq QWORD PTR [rbx+6720], xmm0
vpermq ymm10, ymm0, 0x39
vmovdqu YMMWORD PTR [rbx+0], ymm10
vmovq QWORD PTR [rbx+6728], xmm1
vpermq ymm10, ymm1, 0x39
vmovdqu YMMWORD PTR [rbx+32], ymm10
vmovq QWORD PTR [rbx+6736], xmm16
vpermq ymm10, ymm16, 0x39
vmovdqu YMMWORD PTR [rbx+64], ymm10
vmovq QWORD PTR [rbx+6744], xmm17
vpermq ymm10, ymm17, 0x39
vmovdqu YMMWORD PTR [rbx+96], ymm10
vmovq QWORD PTR [rbx+6752], xmm18
vpermq ymm10, ymm18, 0x39
vmovdqu YMMWORD PTR [rbx+128], ymm10
vmovq QWORD PTR [rbx+6760], xmm19
vpermq ymm10, ymm19, 0x39
vmovdqu YMMWORD PTR [rbx+160], ymm10
vmovq QWORD PTR [rbx+6768], xmm20
vpermq ymm10, ymm20, 0x39
vmovdqu YMMWORD PTR [rbx+192], ymm10
vmovq QWORD PTR [rbx+6776], xmm2
vpermq ymm10, ymm2, 0x39
vmovdqu YMMWORD PTR [rbx+224], ymm10
vmovq QWORD PTR [rbx+6784], xmm3
vpermq ymm10, ymm3, 0x39
vmovdqu YMMWORD PTR [rbx+256], ymm10
vmovq QWORD PTR [rbx+6792], xmm21
vpermq ymm10, ymm21, 0x39
vmovdqu YMMWORD PTR [rbx+288], ymm10
vmovq QWORD PTR [rbx+6800], xmm5
vpermq ymm10, ymm5, 0x39
vmovdqu YMMWORD PTR [rbx+320], ymm10
vmovq QWORD PTR [rbx+6808], xmm22
vpermq ymm10, ymm22, 0x39
vmovdqu YMMWORD PTR [rbx+352], ymm10
vmovq QWORD PTR [rbx+6816], xmm23
vpermq ymm10, ymm23, 0x39
vmovdqu YMMWORD PTR [rbx+384], ymm10
vmovq QWORD PTR [rbx+6824], xmm24
vpermq ymm10, ymm24, 0x39
vmovdqu YMMWORD PTR [rbx+416], ymm10
vmovq QWORD PTR [rbx+6832], xmm4
vpermq ymm10, ymm4, 0x39
vmovdqu YMMWORD PTR [rbx+448], ymm10
vmovq QWORD PTR [rbx+6840], xmm25
vpermq ymm10, ymm25, 0x39
vmovdqu YMMWORD PTR [rbx+480], ymm10
vmovq QWORD PTR [rbx+6848], xmm6
vpermq ymm10, ymm6, 0x39
vmovdqu YMMWORD PTR [rbx+512], ymm10
vmovq QWORD PTR [rbx+6856], xmm7
vpermq ymm10, ymm7, 0x39
vmovdqu YMMWORD PTR [rbx+544], ymm10
vmovq QWORD PTR [rbx+6864], xmm26
vpermq ymm10, ymm26, 0x39
vmovdqu YMMWORD PTR [rbx+576], ymm10
vmovq QWORD PTR [rbx+6872], xmm27
vpermq ymm10, ymm27, 0x39
vmovdqu YMMWORD PTR [rbx+608], ymm10
vmovq QWORD PTR [rbx+6880], xmm28
vpermq ymm10, ymm28, 0x39
vmovdqu YMMWORD PTR [rbx+640], ymm10
vmovq QWORD PTR [rbx+6888], xmm29
vpermq ymm10, ymm29, 0x39
vmovdqu YMMWORD PTR [rbx+672], ymm10
vmovq QWORD PTR [rbx+6896], xmm30
vpermq ymm10, ymm30, 0x39
vmovdqu YMMWORD PTR [rbx+704], ymm10
vmovq QWORD PTR [rbx+6904], xmm8
vpermq ymm10, ymm8, 0x39
vmovdqu YMMWORD PTR [rbx+736], ymm10
vmovq QWORD PTR [rbx+6912], xmm9
vpermq ymm10, ymm9, 0x39
vmovdqu YMMWORD PTR [rbx+768], ymm10
call {tail}
ret
.p2align 6"#,
        vg_keccak_regs4_avx512 = sym crate::mldsa44::vg_keccak_regs4_avx512::vg_keccak_regs4_avx512,
        tail = sym crate::mlkem1024::vg_mlkem16_sample_tail_vbmi2::vg_mlkem16_sample_tail_vbmi2,
    )
}
