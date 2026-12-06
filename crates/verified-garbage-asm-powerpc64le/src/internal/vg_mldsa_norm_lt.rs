// bench prototype: hand-written, not verified
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_mldsa_norm_lt() {
    core::arch::naked_asm!(
        r#"rlwinm 4, 4, 0, 0, 31
addi 4, 4, -1
mtvsrd 33, 4
vspltw 1, 1, 1
lis 12, 127
ori 12, 12, 57345
mtvsrd 34, 12
vspltw 2, 2, 1
vxor 3, 3, 3
li 6, 32
li 10, 16
22:
lxvd2x 32, 0, 3
lxvd2x 37, 3, 10
vsubuwm 4, 2, 0
vminuw 4, 4, 0
vsubuwm 4, 1, 4
vor 3, 3, 4
vsubuwm 6, 2, 5
vminuw 6, 6, 5
vsubuwm 6, 1, 6
vor 3, 3, 6
addi 3, 3, 32
addi 6, 6, -1
cmpldi 0, 6, 0
bne 0, 22b
xxswapd 36, 35
vor 3, 3, 4
mfvsrd 5, 35
rldicl 7, 5, 1, 63
rldicl 8, 5, 33, 63
or 7, 7, 8
xori 3, 7, 1
blr"#,
    )
}
