// prototype (bench only), hand-written from the generated vg_p521_hcomb_point_ifma
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p521_hcomb_point2a_ifma() {
    core::arch::naked_asm!(
        r#"add rbx, 44
mov rax, rbx
sub rax, 44
sbb rcx, rcx
mov rdx, rcx
add rdx, 1
and rcx, 44
add rax, rcx
mov rcx, rax
shl rcx, 1
add rcx, rax
shl rcx, 2
add rcx, rdx
mov rdx, rcx
shr rdx, 3
add rdx, rdi
mov rax, QWORD PTR [rdx+3024]
and rcx, 7
shr rax, cl
and rax, 1365
mov rdx, rax
shr rdx, 1
or rax, rdx
and rax, 819
mov rdx, rax
shr rdx, 2
or rax, rdx
and rax, 3855
mov rdx, rax
shr rdx, 4
or rax, rdx
and rax, 255
mov rdx, rax
shr rdx, 5
sub rdx, 1
mov r9, rdx
and rdx, 31
and rax, 31
xor rax, rdx
add rax, 1
mov r8, rax
sub r8, 1
sbb r12, r12
mov rax, r8
shl rax, 63
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm15, rcx
vpbroadcastq zmm15, xmm15
mov rax, r8
shl rax, 62
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm16, rcx
vpbroadcastq zmm16, xmm16
mov rax, r8
shl rax, 61
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm17, rcx
vpbroadcastq zmm17, xmm17
mov rax, r8
shl rax, 60
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm18, rcx
vpbroadcastq zmm18, xmm18
mov rax, r8
shl rax, 59
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm19, rcx
vpbroadcastq zmm19, xmm19
sub rbx, 44
mov rax, rbx
sub rax, 44
sbb rcx, rcx
mov rdx, rcx
add rdx, 1
and rcx, 44
add rax, rcx
mov rcx, rax
shl rcx, 1
add rcx, rax
shl rcx, 2
add rcx, rdx
mov rdx, rcx
shr rdx, 3
add rdx, rdi
mov rax, QWORD PTR [rdx+3024]
and rcx, 7
shr rax, cl
and rax, 1365
mov rdx, rax
shr rdx, 1
or rax, rdx
and rax, 819
mov rdx, rax
shr rdx, 2
or rax, rdx
and rax, 3855
mov rdx, rax
shr rdx, 4
or rax, rdx
and rax, 255
mov rdx, rax
shr rdx, 5
sub rdx, 1
mov r9, rdx
and rdx, 31
and rax, 31
xor rax, rdx
add rax, 1
mov r8, rax
sub r8, 1
sbb r12, r12
mov rax, rbx
sub rax, 44
sbb rcx, rcx
and rcx, 44
add rax, rcx
mov ecx, 4608
mul rcx
lea rdx, [rip + {VG_P521_HCOMB6}]
add rdx, rax
mov rax, r8
shl rax, 63
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm10, rcx
vpbroadcastq zmm10, xmm10
mov rax, r8
shl rax, 62
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm11, rcx
vpbroadcastq zmm11, xmm11
mov rax, r8
shl rax, 61
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm12, rcx
vpbroadcastq zmm12, xmm12
mov rax, r8
shl rax, 60
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm13, rcx
vpbroadcastq zmm13, xmm13
mov rax, r8
shl rax, 59
shr rax, 63
xor ecx, ecx
sub rcx, rax
vmovq xmm14, rcx
vpbroadcastq zmm14, xmm14
mov r11, rdi
add r11, 7232
mov ecx, 9
lea rax, [rsp-1400]
20:
vmovdqu32 zmm0, ZMMWORD PTR [rdx+0]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+576]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+1152]
vmovdqu32 zmm3, ZMMWORD PTR [rdx+1728]
vmovdqu32 zmm4, ZMMWORD PTR [rdx+2304]
vmovdqu32 zmm5, ZMMWORD PTR [rdx+2880]
vmovdqu32 zmm6, ZMMWORD PTR [rdx+3456]
vmovdqu32 zmm7, ZMMWORD PTR [rdx+4032]
vmovdqa64 zmm20, zmm0
vpternlogd zmm20, zmm1, zmm12, 216
vmovdqa64 zmm21, zmm2
vpternlogd zmm21, zmm3, zmm12, 216
vpternlogd zmm20, zmm21, zmm13, 216
vmovdqa64 zmm22, zmm4
vpternlogd zmm22, zmm5, zmm12, 216
vmovdqa64 zmm23, zmm6
vpternlogd zmm23, zmm7, zmm12, 216
vpternlogd zmm22, zmm23, zmm13, 216
vpternlogd zmm20, zmm22, zmm14, 216
vmovdqu32 ZMMWORD PTR [r11], zmm20
vmovdqa64 zmm24, zmm0
vpternlogd zmm24, zmm1, zmm17, 216
vmovdqa64 zmm25, zmm2
vpternlogd zmm25, zmm3, zmm17, 216
vpternlogd zmm24, zmm25, zmm18, 216
vmovdqa64 zmm26, zmm4
vpternlogd zmm26, zmm5, zmm17, 216
vmovdqa64 zmm27, zmm6
vpternlogd zmm27, zmm7, zmm17, 216
vpternlogd zmm26, zmm27, zmm18, 216
vpternlogd zmm24, zmm26, zmm19, 216
vmovdqu32 ZMMWORD PTR [rax], zmm24
add rdx, 64
add r11, 64
add rax, 64
sub rcx, 1
jne 20b
mov rdx, rdi
add rdx, 7232
vmovdqu32 zmm0, ZMMWORD PTR [rdx]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
vpternlogd zmm0, zmm1, zmm10, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
vpternlogd zmm1, zmm2, zmm10, 216
vpternlogd zmm0, zmm1, zmm11, 216
vmovdqu32 ZMMWORD PTR [rdi+2880], zmm0
vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
vpternlogd zmm0, zmm1, zmm10, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
vpternlogd zmm1, zmm2, zmm10, 216
vpternlogd zmm0, zmm1, zmm11, 216
vmovdqu32 ZMMWORD PTR [rdi+2944], zmm0
vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
vpternlogd zmm0, zmm1, zmm10, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
vpternlogd zmm1, zmm2, zmm10, 216
vpternlogd zmm0, zmm1, zmm11, 216
vmovdqu32 ZMMWORD PTR [rdi+2960], zmm0
lea rdx, [rsp-1400]
vmovdqu32 zmm0, ZMMWORD PTR [rdx]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+144]
vpternlogd zmm0, zmm1, zmm15, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+288]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+432]
vpternlogd zmm1, zmm2, zmm15, 216
vpternlogd zmm0, zmm1, zmm16, 216
vmovdqu32 ZMMWORD PTR [rsp-700+0], zmm0
vmovdqu32 zmm0, ZMMWORD PTR [rdx+64]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+208]
vpternlogd zmm0, zmm1, zmm15, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+352]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+496]
vpternlogd zmm1, zmm2, zmm15, 216
vpternlogd zmm0, zmm1, zmm16, 216
vmovdqu32 ZMMWORD PTR [rsp-700+64], zmm0
vmovdqu32 zmm0, ZMMWORD PTR [rdx+80]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+224]
vpternlogd zmm0, zmm1, zmm15, 216
vmovdqu32 zmm1, ZMMWORD PTR [rdx+368]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+512]
vpternlogd zmm1, zmm2, zmm15, 216
vpternlogd zmm0, zmm1, zmm16, 216
vmovdqu32 ZMMWORD PTR [rsp-700+80], zmm0
vzeroupper
mov rdx, rdi
add rdx, 2880
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm26, YMMWORD PTR [r10+176]
vmovdqu64 ymm27, YMMWORD PTR [r10+64]
vmovdqu64 ymm28, YMMWORD PTR [r10+96]
vpandq ymm27, ymm27, ymm26
vpandq ymm28, ymm28, ymm26
vpbroadcastq ymm0, QWORD PTR [rdx+6]
vpbroadcastq ymm17, QWORD PTR [rdx+78]
vpternlogq ymm0, ymm17, ymm29, 216
vpsrlq ymm0, ymm0, 7
vpandq ymm0, ymm0, ymm28
vpbroadcastq ymm1, QWORD PTR [rdx+12]
vpbroadcastq ymm17, QWORD PTR [rdx+84]
vpternlogq ymm1, ymm17, ymm29, 216
vpsrlq ymm1, ymm1, 7
vpandq ymm1, ymm1, ymm27
vpbroadcastq ymm2, QWORD PTR [rdx+18]
vpbroadcastq ymm17, QWORD PTR [rdx+90]
vpternlogq ymm2, ymm17, ymm29, 216
vpsrlq ymm2, ymm2, 6
vpandq ymm2, ymm2, ymm28
vpbroadcastq ymm3, QWORD PTR [rdx+24]
vpbroadcastq ymm17, QWORD PTR [rdx+96]
vpternlogq ymm3, ymm17, ymm29, 216
vpsrlq ymm3, ymm3, 6
vpandq ymm3, ymm3, ymm27
vpbroadcastq ymm4, QWORD PTR [rdx+30]
vpbroadcastq ymm17, QWORD PTR [rdx+102]
vpternlogq ymm4, ymm17, ymm29, 216
vpsrlq ymm4, ymm4, 5
vpandq ymm4, ymm4, ymm27
vpbroadcastq ymm5, QWORD PTR [rdx+36]
vpbroadcastq ymm17, QWORD PTR [rdx+108]
vpternlogq ymm5, ymm17, ymm29, 216
vpsrlq ymm5, ymm5, 4
vpandq ymm5, ymm5, ymm28
vpbroadcastq ymm6, QWORD PTR [rdx+42]
vpbroadcastq ymm17, QWORD PTR [rdx+114]
vpternlogq ymm6, ymm17, ymm29, 216
vpsrlq ymm6, ymm6, 4
vpandq ymm6, ymm6, ymm27
vpbroadcastq ymm7, QWORD PTR [rdx+48]
vpbroadcastq ymm17, QWORD PTR [rdx+120]
vpternlogq ymm7, ymm17, ymm29, 216
vpsrlq ymm7, ymm7, 3
vpandq ymm7, ymm7, ymm27
vpbroadcastq ymm8, QWORD PTR [rdx+54]
vpbroadcastq ymm17, QWORD PTR [rdx+126]
vpternlogq ymm8, ymm17, ymm29, 216
vpsrlq ymm8, ymm8, 2
vpandq ymm8, ymm8, ymm28
vpbroadcastq ymm9, QWORD PTR [rdx+60]
vpbroadcastq ymm17, QWORD PTR [rdx+132]
vpternlogq ymm9, ymm17, ymm29, 216
vpsrlq ymm9, ymm9, 2
vpbroadcastq ymm18, QWORD PTR [rdx]
vpbroadcastq ymm17, QWORD PTR [rdx+72]
vpternlogq ymm18, ymm17, ymm29, 216
vpsllq ymm18, ymm18, 39
vpaddq ymm9, ymm9, ymm18
vpandq ymm9, ymm9, ymm27
vpbroadcastq ymm10, QWORD PTR [rdx+1]
vpbroadcastq ymm17, QWORD PTR [rdx+73]
vpternlogq ymm10, ymm17, ymm29, 216
vpsrlq ymm10, ymm10, 0
vpandq ymm10, ymm10, ymm27
vmovq xmm30, r9
vpermq ymm30, ymm30, 81
vpxorq ymm0, ymm0, ymm30
vpsubq ymm0, ymm0, ymm30
vpxorq ymm1, ymm1, ymm30
vpsubq ymm1, ymm1, ymm30
vpxorq ymm2, ymm2, ymm30
vpsubq ymm2, ymm2, ymm30
vpxorq ymm3, ymm3, ymm30
vpsubq ymm3, ymm3, ymm30
vpxorq ymm4, ymm4, ymm30
vpsubq ymm4, ymm4, ymm30
vpxorq ymm5, ymm5, ymm30
vpsubq ymm5, ymm5, ymm30
vpxorq ymm6, ymm6, ymm30
vpsubq ymm6, ymm6, ymm30
vpxorq ymm7, ymm7, ymm30
vpsubq ymm7, ymm7, ymm30
vpxorq ymm8, ymm8, ymm30
vpsubq ymm8, ymm8, ymm30
vpxorq ymm9, ymm9, ymm30
vpsubq ymm9, ymm9, ymm30
vpxorq ymm10, ymm10, ymm30
vpsubq ymm10, ymm10, ymm30
ret
.p2align 6"#,
        VG_P521_HCOMB6 = sym crate::consts::VG_P521_HCOMB6,
    )
}
