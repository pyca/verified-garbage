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
mov ecx, 4096
mul rcx
lea rdx, [rip + {VG_P384_HCOMB4S}]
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
add r11, 3776
mov ecx, 4
20:
vmovdqu64 zmm0, ZMMWORD PTR [rdx+0]
vmovdqu64 zmm1, ZMMWORD PTR [rdx+256]
vpternlogd zmm0, zmm1, zmm11, 216
vmovdqu64 zmm1, ZMMWORD PTR [rdx+512]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+768]
vpternlogd zmm1, zmm2, zmm11, 216
vpternlogd zmm0, zmm1, zmm12, 216
vmovdqu64 zmm1, ZMMWORD PTR [rdx+1024]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1280]
vpternlogd zmm1, zmm2, zmm11, 216
vmovdqu64 zmm2, ZMMWORD PTR [rdx+1536]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+1792]
vpternlogd zmm2, zmm3, zmm11, 216
vpternlogd zmm1, zmm2, zmm12, 216
vpternlogd zmm0, zmm1, zmm13, 216
vmovdqu64 zmm1, ZMMWORD PTR [rdx+2048]
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2304]
vpternlogd zmm1, zmm2, zmm11, 216
vmovdqu64 zmm2, ZMMWORD PTR [rdx+2560]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+2816]
vpternlogd zmm2, zmm3, zmm11, 216
vpternlogd zmm1, zmm2, zmm12, 216
vmovdqu64 zmm2, ZMMWORD PTR [rdx+3072]
vmovdqu64 zmm3, ZMMWORD PTR [rdx+3328]
vpternlogd zmm2, zmm3, zmm11, 216
vmovdqu64 zmm3, ZMMWORD PTR [rdx+3584]
vmovdqu64 zmm4, ZMMWORD PTR [rdx+3840]
vpternlogd zmm3, zmm4, zmm11, 216
vpternlogd zmm2, zmm3, zmm12, 216
vpternlogd zmm1, zmm2, zmm13, 216
vpternlogd zmm0, zmm1, zmm14, 216
vmovdqu64 ZMMWORD PTR [r11], zmm0
add rdx, 64
add r11, 64
sub rcx, 1
jne 20b
vmovdqu64 zmm0, ZMMWORD PTR [rdi+3776]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+3904]
vpternlogd zmm0, zmm1, zmm10, 216
vmovdqu64 ZMMWORD PTR [rdi+3648], zmm0
vmovdqu64 zmm0, ZMMWORD PTR [rdi+3840]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+3968]
vpternlogd zmm0, zmm1, zmm10, 216
vmovdqu64 ZMMWORD PTR [rdi+3712], zmm0
vzeroupper
vmovq xmm30, r9
vpermq ymm30, ymm30, 81
vmovdqu xmm0, XMMWORD PTR [rdi+3648]
vpxorq ymm0, ymm0, ymm30
vpsubq ymm0, ymm0, ymm30
vmovdqu xmm1, XMMWORD PTR [rdi+3664]
vpxorq ymm1, ymm1, ymm30
vpsubq ymm1, ymm1, ymm30
vmovdqu xmm2, XMMWORD PTR [rdi+3680]
vpxorq ymm2, ymm2, ymm30
vpsubq ymm2, ymm2, ymm30
vmovdqu xmm3, XMMWORD PTR [rdi+3696]
vpxorq ymm3, ymm3, ymm30
vpsubq ymm3, ymm3, ymm30
vmovdqu xmm4, XMMWORD PTR [rdi+3712]
vpxorq ymm4, ymm4, ymm30
vpsubq ymm4, ymm4, ymm30
vmovdqu xmm5, XMMWORD PTR [rdi+3728]
vpxorq ymm5, ymm5, ymm30
vpsubq ymm5, ymm5, ymm30
vmovdqu xmm6, XMMWORD PTR [rdi+3744]
vpxorq ymm6, ymm6, ymm30
vpsubq ymm6, ymm6, ymm30
vmovdqu xmm7, XMMWORD PTR [rdi+3760]
vpxorq ymm7, ymm7, ymm30
vpsubq ymm7, ymm7, ymm30
ret
.p2align 6"#,
        VG_P384_HCOMB4S = sym crate::consts::VG_P384_HCOMB4S,
    )
}
