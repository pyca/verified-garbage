// bench prototype: hand-written, not generated.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_brainpoolp384r1_mul_mod_p() {
    core::arch::naked_asm!(
        r#"mov eax, DWORD PTR [esp+4]
mov ecx, 822602835
mov DWORD PTR [eax+3876], ecx
mov ecx, -2025390061
mov DWORD PTR [eax+3880], ecx
mov ecx, -1877140879
mov DWORD PTR [eax+3884], ecx
mov ecx, -1395415255
mov DWORD PTR [eax+3888], ecx
mov ecx, 2142703907
mov DWORD PTR [eax+3892], ecx
mov ecx, 313645593
mov DWORD PTR [eax+3896], ecx
mov ecx, -313239884
mov DWORD PTR [eax+3900], ecx
mov ecx, 355430665
mov DWORD PTR [eax+3904], ecx
mov ecx, 1357267423
mov DWORD PTR [eax+3908], ecx
mov ecx, 257781630
mov DWORD PTR [eax+3912], ecx
mov ecx, -1556583128
mov DWORD PTR [eax+3916], ecx
mov ecx, -1934025086
mov DWORD PTR [eax+3920], ecx
mov ecx, -358692827
mov DWORD PTR [eax+3924], ecx
call {vg_brainpoolp384r1_mul_mod}
ret
.p2align 6"#,
        vg_brainpoolp384r1_mul_mod = sym crate::ec_brainpoolp384r1::vg_brainpoolp384r1_mul_mod::vg_brainpoolp384r1_mul_mod,
    )
}
