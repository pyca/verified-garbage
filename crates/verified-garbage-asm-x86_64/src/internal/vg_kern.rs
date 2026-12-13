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
call {mul4}
sub ecx, 1
jnz 2b
vzeroupper
pop r10
pop rcx
jmp {mb}
"#,
        mul4 = sym crate::ec_p384::vg_p384_mul4_ifma::vg_p384_mul4_ifma,
        mb = sym crate::ec_p384::vg_p384_mul_base_ifma::vg_p384_mul_base_ifma,
    )
}
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_kern_sign() {
    core::arch::naked_asm!(
        r#"call {mb}
jmp {mb}
"#,
        mb = sym crate::ec_p384::vg_p384_mul_base_ifma::vg_p384_mul_base_ifma,
    )
}
