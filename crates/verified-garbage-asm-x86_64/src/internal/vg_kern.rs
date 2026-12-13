#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_kern_pk() {
    core::arch::naked_asm!(
        r#"push rcx
push r10
mov r10, rdi
add r10, 3296
mov ecx, 256
2:
call {mul8}
sub ecx, 1
jnz 2b
vzeroupper
pop r10
pop rcx
jmp {mb}
"#,
        mul8 = sym crate::ec_p384::vg_p384_mul8_ifma::vg_p384_mul8_ifma,
        mb = sym crate::ec_p384::vg_p384_mul_base_ifma::vg_p384_mul_base_ifma,
    )
}
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_kern_sign() {
    core::arch::naked_asm!(
        r#"push rcx
push r10
mov r10, rdi
add r10, 3296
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
pop r10
pop rcx
jmp {mb}
"#,
        mul8 = sym crate::ec_p384::vg_p384_mul8_ifma::vg_p384_mul8_ifma,
        mb = sym crate::ec_p384::vg_p384_mul_base_ifma::vg_p384_mul_base_ifma,
    )
}
