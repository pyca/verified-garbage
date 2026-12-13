// bench prototype: hand-written, not generated.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_brainpoolp512r1_mul_mod_p() {
    core::arch::naked_asm!(
        r#"mov eax, DWORD PTR [esp+4]
mov ecx, 1480214771
mov DWORD PTR [eax+3796], ecx
mov ecx, 682254422
mov DWORD PTR [eax+3800], ecx
mov ecx, 763545221
mov DWORD PTR [eax+3804], ecx
mov ecx, 679608111
mov DWORD PTR [eax+3808], ecx
mov ecx, -425492250
mov DWORD PTR [eax+3812], ecx
mov ecx, -1362255574
mov DWORD PTR [eax+3816], ecx
mov ecx, -1681495998
mov DWORD PTR [eax+3820], ecx
mov ecx, 2102237952
mov DWORD PTR [eax+3824], ecx
mov ecx, 1882392689
mov DWORD PTR [eax+3828], ecx
mov ecx, -698114870
mov DWORD PTR [eax+3832], ecx
mov ecx, -1278619122
mov DWORD PTR [eax+3836], ecx
mov ecx, -886010445
mov DWORD PTR [eax+3840], ecx
mov ecx, 868875271
mov DWORD PTR [eax+3844], ecx
mov ecx, 1070917294
mov DWORD PTR [eax+3848], ecx
mov ecx, -605436789
mov DWORD PTR [eax+3852], ecx
mov ecx, -1428316744
mov DWORD PTR [eax+3856], ecx
mov ecx, 2106191813
mov DWORD PTR [eax+3860], ecx
call {vg_brainpoolp512r1_mul_mod}
ret
.p2align 6"#,
        vg_brainpoolp512r1_mul_mod = sym crate::ec_brainpoolp512r1::vg_brainpoolp512r1_mul_mod::vg_brainpoolp512r1_mul_mod,
    )
}
