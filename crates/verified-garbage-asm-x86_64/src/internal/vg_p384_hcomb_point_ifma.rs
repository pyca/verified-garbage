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
lea rdx, [rip + {VG_P384_HCOMB4}]
add rdx, rax
vpxorq xmm0, xmm0, xmm0
vpxorq xmm1, xmm1, xmm1
xor eax, eax
cmp r8, 0
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+0]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+64]
xor eax, eax
cmp r8, 1
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+96]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+160]
xor eax, eax
cmp r8, 2
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+192]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+256]
xor eax, eax
cmp r8, 3
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+288]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+352]
xor eax, eax
cmp r8, 4
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+384]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+448]
xor eax, eax
cmp r8, 5
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+480]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+544]
xor eax, eax
cmp r8, 6
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+576]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+640]
xor eax, eax
cmp r8, 7
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+672]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+736]
xor eax, eax
cmp r8, 8
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+768]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+832]
xor eax, eax
cmp r8, 9
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+864]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+928]
xor eax, eax
cmp r8, 10
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+960]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+1024]
xor eax, eax
cmp r8, 11
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+1056]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+1120]
xor eax, eax
cmp r8, 12
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+1152]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+1216]
xor eax, eax
cmp r8, 13
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+1248]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+1312]
xor eax, eax
cmp r8, 14
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+1344]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+1408]
xor eax, eax
cmp r8, 15
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+1440]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+1504]
xor eax, eax
cmp r8, 16
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+1536]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+1600]
xor eax, eax
cmp r8, 17
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+1632]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+1696]
xor eax, eax
cmp r8, 18
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+1728]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+1792]
xor eax, eax
cmp r8, 19
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+1824]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+1888]
xor eax, eax
cmp r8, 20
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+1920]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+1984]
xor eax, eax
cmp r8, 21
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+2016]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+2080]
xor eax, eax
cmp r8, 22
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+2112]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+2176]
xor eax, eax
cmp r8, 23
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+2208]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+2272]
xor eax, eax
cmp r8, 24
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+2304]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+2368]
xor eax, eax
cmp r8, 25
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+2400]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+2464]
xor eax, eax
cmp r8, 26
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+2496]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+2560]
xor eax, eax
cmp r8, 27
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+2592]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+2656]
xor eax, eax
cmp r8, 28
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+2688]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+2752]
xor eax, eax
cmp r8, 29
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+2784]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+2848]
xor eax, eax
cmp r8, 30
sete al
neg eax
kmovw k1, eax
vmovdqu64 zmm0{{k1}}, ZMMWORD PTR [rdx+2880]
vmovdqu64 ymm1{{k1}}, YMMWORD PTR [rdx+2944]
xor eax, eax
cmp r8, 31
sete al
neg eax
kmovw k2, eax
vmovdqu64 zmm0{{k2}}, ZMMWORD PTR [rdx+2976]
vmovdqu64 ymm1{{k2}}, YMMWORD PTR [rdx+3040]
vmovdqu64 ZMMWORD PTR [rdi+3648], zmm0
valignq zmm2, zmm1, zmm0, 4
vmovdqu64 ZMMWORD PTR [rdi+3680], zmm2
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
        VG_P384_HCOMB4 = sym crate::consts::VG_P384_HCOMB4,
    )
}
