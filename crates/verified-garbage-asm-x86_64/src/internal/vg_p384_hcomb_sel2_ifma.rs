#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_p384_hcomb_sel2_ifma() {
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
lea rdx, [rip + {VG_P384_HCOMB4P}]
add rdx, rax
mov rax, r8
shl rax, 63
shr rax, 63
xor ecx, ecx
sub rcx, rax
kmovw k1, ecx
mov rax, r8
shl rax, 62
shr rax, 63
xor ecx, ecx
sub rcx, rax
kmovw k2, ecx
mov rax, r8
shl rax, 61
shr rax, 63
xor ecx, ecx
sub rcx, rax
kmovw k3, ecx
mov rax, r8
shl rax, 60
shr rax, 63
xor ecx, ecx
sub rcx, rax
kmovw k4, ecx
mov rax, r8
shl rax, 59
shr rax, 63
xor ecx, ecx
sub rcx, rax
kmovw k5, ecx
mov r11, rdi
add r11, 3776
mov ecx, 3
20:
vmovdqu32 zmm0, ZMMWORD PTR [rdx]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+192]
vpblendmq zmm0{{k2}}, zmm0, zmm1
vmovdqu32 zmm1, ZMMWORD PTR [rdx+384]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+576]
vpblendmq zmm1{{k2}}, zmm1, zmm2
vpblendmq zmm0{{k3}}, zmm0, zmm1
vmovdqu32 zmm1, ZMMWORD PTR [rdx+768]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+960]
vpblendmq zmm1{{k2}}, zmm1, zmm2
vmovdqu32 zmm2, ZMMWORD PTR [rdx+1152]
vmovdqu32 zmm3, ZMMWORD PTR [rdx+1344]
vpblendmq zmm2{{k2}}, zmm2, zmm3
vpblendmq zmm1{{k3}}, zmm1, zmm2
vpblendmq zmm0{{k4}}, zmm0, zmm1
vmovdqu32 zmm1, ZMMWORD PTR [rdx+1536]
vmovdqu32 zmm2, ZMMWORD PTR [rdx+1728]
vpblendmq zmm1{{k2}}, zmm1, zmm2
vmovdqu32 zmm2, ZMMWORD PTR [rdx+1920]
vmovdqu32 zmm3, ZMMWORD PTR [rdx+2112]
vpblendmq zmm2{{k2}}, zmm2, zmm3
vpblendmq zmm1{{k3}}, zmm1, zmm2
vmovdqu32 zmm2, ZMMWORD PTR [rdx+2304]
vmovdqu32 zmm3, ZMMWORD PTR [rdx+2496]
vpblendmq zmm2{{k2}}, zmm2, zmm3
vmovdqu32 zmm3, ZMMWORD PTR [rdx+2688]
vmovdqu32 zmm4, ZMMWORD PTR [rdx+2880]
vpblendmq zmm3{{k2}}, zmm3, zmm4
vpblendmq zmm2{{k3}}, zmm2, zmm3
vpblendmq zmm1{{k4}}, zmm1, zmm2
vpblendmq zmm0{{k5}}, zmm0, zmm1
vmovdqu32 ZMMWORD PTR [r11], zmm0
add rdx, 64
add r11, 64
sub rcx, 1
jne 20b
mov rdx, rdi
add rdx, 3776
vmovdqu32 zmm0, ZMMWORD PTR [rdx+32]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+128]
vpblendmq zmm0{{k1}}, zmm0, zmm1
vmovdqu32 ZMMWORD PTR [rdi+7984], zmm0
vmovdqu32 zmm0, ZMMWORD PTR [rdx]
vmovdqu32 zmm1, ZMMWORD PTR [rdx+96]
vpblendmq zmm0{{k1}}, zmm0, zmm1
vmovdqu32 ZMMWORD PTR [rdi+7952], zmm0
vzeroupper
ret
.p2align 6"#,
        VG_P384_HCOMB4P = sym crate::consts::VG_P384_HCOMB4P,
    )
}
