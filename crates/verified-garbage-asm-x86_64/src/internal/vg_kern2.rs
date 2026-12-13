#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_kern_ecdh() {
    core::arch::naked_asm!(
        r#"push rax
push rbx
push rcx
push rdx
push rsi
push rdi
push rbp
push r8
push r9
push r10
push r11
push r12
push r13
push r14
push r15
mov rbp, rsp
sub rsp, 8320
and rsp, -64
mov rdi, rsp
lea r10, [rdi+3296]
mov ecx, 256
2:
vmovdqu64 zmm0, ZMMWORD PTR [rdi+4160]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+4224]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+4288]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+4352]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+4416]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+4480]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+4544]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+4608]
vmovdqu64 zmm8, ZMMWORD PTR [rdi+4672]
vmovdqu64 zmm9, ZMMWORD PTR [rdi+4736]
vmovdqu64 zmm10, ZMMWORD PTR [rdi+4800]
vmovdqu64 zmm11, ZMMWORD PTR [rdi+4864]
vmovdqu64 zmm12, ZMMWORD PTR [rdi+4928]
vmovdqu64 zmm13, ZMMWORD PTR [rdi+4992]
vmovdqu64 zmm14, ZMMWORD PTR [rdi+5056]
vmovdqu64 zmm15, ZMMWORD PTR [rdi+5120]
call {mul8}
sub ecx, 1
jnz 2b
vzeroupper
mov rsp, rbp
pop r15
pop r14
pop r13
pop r12
pop r11
pop r10
pop r9
pop r8
pop rbp
pop rdi
pop rsi
pop rdx
pop rcx
pop rbx
pop rax
ret
"#,
        mul8 = sym crate::ec_p384::vg_p384_mul8_ifma::vg_p384_mul8_ifma,
    )
}
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_kern_verify() {
    core::arch::naked_asm!(
        r#"push rax
push rbx
push rcx
push rdx
push rsi
push rdi
push rbp
push r8
push r9
push r10
push r11
push r12
push r13
push r14
push r15
mov rbp, rsp
sub rsp, 8320
and rsp, -64
mov rdi, rsp
lea r10, [rdi+3296]
xor ebx, ebx
2:
call {point}
add rbx, 1
cmp rbx, 64
jne 2b
vzeroupper
mov rsp, rbp
pop r15
pop r14
pop r13
pop r12
pop r11
pop r10
pop r9
pop r8
pop rbp
pop rdi
pop rsi
pop rdx
pop rcx
pop rbx
pop rax
ret
"#,
        point = sym crate::ec_p384::vg_p384_hcomb_point_ifma::vg_p384_hcomb_point_ifma,
    )
}
