#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_kern_pk() {
    core::arch::naked_asm!(
        r#"push rbx
push r12
push r13
push rcx
push r10
mov r10, rdi
add r10, 3296
xor ebx, ebx
2:
call {point}
add rbx, 1
cmp rbx, 64
jne 2b
vzeroupper
pop r10
pop rcx
pop r13
pop r12
pop rbx
jmp {mb}
"#,
        point = sym crate::ec_p384::vg_p384_hcomb_point_ifma::vg_p384_hcomb_point_ifma,
        mb = sym crate::ec_p384::vg_p384_mul_base_ifma::vg_p384_mul_base_ifma,
    )
}
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_kern_sign() {
    core::arch::naked_asm!(
        r#"push rbx
push r12
push r13
push rcx
push r10
mov r10, rdi
add r10, 3296
xor ebx, ebx
2:
vmovdqu64 ZMMWORD PTR [rdi+4160], zmm0
vmovdqu64 ZMMWORD PTR [rdi+4224], zmm1
vmovdqu64 ZMMWORD PTR [rdi+4288], zmm2
vmovdqu64 ZMMWORD PTR [rdi+4352], zmm3
vmovdqu64 ZMMWORD PTR [rdi+4416], zmm4
vmovdqu64 ZMMWORD PTR [rdi+4480], zmm5
vmovdqu64 ZMMWORD PTR [rdi+4544], zmm6
vmovdqu64 ZMMWORD PTR [rdi+4608], zmm7
call {point}
add rbx, 1
call {point}
add rbx, 1
vmovdqu64 zmm0, ZMMWORD PTR [rdi+4160]
vmovdqu64 zmm1, ZMMWORD PTR [rdi+4224]
vmovdqu64 zmm2, ZMMWORD PTR [rdi+4288]
vmovdqu64 zmm3, ZMMWORD PTR [rdi+4352]
vmovdqu64 zmm4, ZMMWORD PTR [rdi+4416]
vmovdqu64 zmm5, ZMMWORD PTR [rdi+4480]
vmovdqu64 zmm6, ZMMWORD PTR [rdi+4544]
vmovdqu64 zmm7, ZMMWORD PTR [rdi+4608]
call {mul8}
call {mul8}
call {mul8}
cmp rbx, 64
jne 2b
vzeroupper
pop r10
pop rcx
pop r13
pop r12
pop rbx
jmp {mb}
"#,
        mul8 = sym crate::ec_p384::vg_p384_mul8_ifma::vg_p384_mul8_ifma,
        point = sym crate::ec_p384::vg_p384_hcomb_point_ifma::vg_p384_hcomb_point_ifma,
        mb = sym crate::ec_p384::vg_p384_mul_base_ifma::vg_p384_mul_base_ifma,
    )
}
