#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_hcomb_point_ifma() {
    core::arch::naked_asm!(
        r#"mov rax, rbx
mov ecx, 24
mul rcx
mov rcx, rax
movzx eax, BYTE PTR [rdi+rcx*1+6292]
sub rax, 1
mov rcx, rax
mov r9, rcx
mov rax, rbx
mov ecx, 24
mul rcx
mov rcx, rax
xor eax, eax
add rax, rax
movzx edx, BYTE PTR [rdi+rcx*1+6288]
add rax, rdx
add rax, rax
movzx edx, BYTE PTR [rdi+rcx*1+6284]
add rax, rdx
add rax, rax
movzx edx, BYTE PTR [rdi+rcx*1+6280]
add rax, rdx
add rax, rax
movzx edx, BYTE PTR [rdi+rcx*1+6276]
add rax, rdx
add rax, rax
movzx edx, BYTE PTR [rdi+rcx*1+6272]
add rax, rdx
movzx edx, BYTE PTR [rdi+rcx*1+6292]
sub rdx, 1
and rdx, 31
xor rax, rdx
add rax, 1
mov r8, rax
mov r8, rax
sub r8, 1
sbb r12, r12
mov rax, rbx
and rax, 15
mov ecx, 3072
mul rcx
lea rdx, [rip + {VG_P384_HCOMB4T}]
add rdx, rax
mov rax, r8
and rax, 15
add rax, rax
mov rcx, rax
add rcx, 1
shl rcx, 32
or rax, rcx
vmovq xmm10, rax
vpbroadcastq zmm10, xmm10
mov rax, r8
shr rax, 4
and rax, 1
xor ecx, ecx
sub rcx, rax
vmovq xmm11, rcx
vpbroadcastq zmm11, xmm11
vmovdqu64 zmm0, ZMMWORD PTR [rdx]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+64]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+128]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+192]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3648], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+256]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+320]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+384]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+448]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3656], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+512]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+576]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+640]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+704]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3664], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+768]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+832]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+896]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+960]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3672], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+1024]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1088]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1152]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1216]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+1280]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1344]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1408]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1472]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3688], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+1536]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1600]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1664]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1728]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3696], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+1792]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1856]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1920]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1984]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3704], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+2048]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2112]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2176]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+2240]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3712], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+2304]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2368]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2432]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+2496]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3720], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+2560]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2624]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2688]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+2752]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3728], ymm0
vmovdqu64 zmm0, ZMMWORD PTR [rdx+2816]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2880]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2944]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+3008]
vpermt2d zmm0, zmm10, zmm1
vpermt2d zmm2, zmm10, zmm3
vpternlogq zmm0, zmm2, zmm11, 216
vmovdqu64 YMMWORD PTR [rdi+3736], ymm0
vzeroupper
mov rdx, rdi
add rdx, 3648
vmovq xmm30, r9
vpermq ymm30, ymm30, 81
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm28, YMMWORD PTR [r10+176]
vmovdqu64 ymm27, YMMWORD PTR [r10+96]
vpandq ymm28, ymm28, ymm27
vpbroadcastq ymm0, QWORD PTR [rdx]
vpbroadcastq ymm17, QWORD PTR [rdx+48]
vpternlogq ymm0, ymm17, ymm29, 216
vpandq ymm0, ymm0, ymm28
vpxorq ymm0, ymm0, ymm30
vpsubq ymm0, ymm0, ymm30
vpbroadcastq ymm1, QWORD PTR [rdx+6]
vpbroadcastq ymm17, QWORD PTR [rdx+54]
vpternlogq ymm1, ymm17, ymm29, 216
vpandq ymm1, ymm1, ymm28
vpxorq ymm1, ymm1, ymm30
vpsubq ymm1, ymm1, ymm30
vpbroadcastq ymm2, QWORD PTR [rdx+12]
vpbroadcastq ymm17, QWORD PTR [rdx+60]
vpternlogq ymm2, ymm17, ymm29, 216
vpandq ymm2, ymm2, ymm28
vpxorq ymm2, ymm2, ymm30
vpsubq ymm2, ymm2, ymm30
vpbroadcastq ymm3, QWORD PTR [rdx+18]
vpbroadcastq ymm17, QWORD PTR [rdx+66]
vpternlogq ymm3, ymm17, ymm29, 216
vpandq ymm3, ymm3, ymm28
vpxorq ymm3, ymm3, ymm30
vpsubq ymm3, ymm3, ymm30
vpbroadcastq ymm4, QWORD PTR [rdx+24]
vpbroadcastq ymm17, QWORD PTR [rdx+72]
vpternlogq ymm4, ymm17, ymm29, 216
vpandq ymm4, ymm4, ymm28
vpxorq ymm4, ymm4, ymm30
vpsubq ymm4, ymm4, ymm30
vpbroadcastq ymm5, QWORD PTR [rdx+30]
vpbroadcastq ymm17, QWORD PTR [rdx+78]
vpternlogq ymm5, ymm17, ymm29, 216
vpandq ymm5, ymm5, ymm28
vpxorq ymm5, ymm5, ymm30
vpsubq ymm5, ymm5, ymm30
vpbroadcastq ymm6, QWORD PTR [rdx+36]
vpbroadcastq ymm17, QWORD PTR [rdx+84]
vpternlogq ymm6, ymm17, ymm29, 216
vpandq ymm6, ymm6, ymm28
vpxorq ymm6, ymm6, ymm30
vpsubq ymm6, ymm6, ymm30
vpbroadcastq ymm7, QWORD PTR [rdx+40]
vpbroadcastq ymm17, QWORD PTR [rdx+88]
vpsrlq ymm7, ymm7, 16
vpsrlq ymm17, ymm17, 16
vpternlogq ymm7, ymm17, ymm29, 216
vpandq ymm7, ymm7, ymm28
vpxorq ymm7, ymm7, ymm30
vpsubq ymm7, ymm7, ymm30
ret
.p2align 6"#,
        VG_P384_HCOMB4T = sym crate::consts::VG_P384_HCOMB4T,
    )
}
