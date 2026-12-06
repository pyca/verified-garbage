// bench prototype: hand-written, not verified
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_mldsa_low_bits() {
    core::arch::naked_asm!(
        r#"lis 7, 3
ori 7, 7, 65280
cmplw 0, 4, 7
beq 0, 20f
lis 12, 0
ori 12, 12, 11275
mtvsrd 36, 12
vspltw 4, 4, 1
lis 12, 128
ori 12, 12, 0
mtvsrd 37, 12
vspltw 5, 5, 1
vspltisw 6, 8
lis 12, 0
ori 12, 12, 255
mtvsrd 39, 12
vspltw 7, 7, 1
lis 12, 0
ori 12, 12, 44
mtvsrd 40, 12
vspltw 8, 8, 1
lis 12, 2
ori 12, 12, 59392
mtvsrd 43, 12
vspltw 11, 11, 1
b 21f
20:
lis 12, 0
ori 12, 12, 1025
mtvsrd 36, 12
vspltw 4, 4, 1
lis 12, 32
ori 12, 12, 0
mtvsrd 37, 12
vspltw 5, 5, 1
vspltisw 6, 10
lis 12, 0
ori 12, 12, 1023
mtvsrd 39, 12
vspltw 7, 7, 1
lis 12, 0
ori 12, 12, 16
mtvsrd 40, 12
vspltw 8, 8, 1
lis 12, 7
ori 12, 12, 65024
mtvsrd 43, 12
vspltw 11, 11, 1
21:
lis 12, 0
ori 12, 12, 127
mtvsrd 33, 12
vspltw 1, 1, 1
vspltisw 2, -7
lis 12, 511
ori 12, 12, 65535
mtvsrd 35, 12
vspltw 3, 3, 1
lis 12, 127
ori 12, 12, 57345
mtvsrd 44, 12
vspltw 12, 12, 1
li 6, 32
li 10, 16
22:
lxvd2x 42, 0, 3
lxvd2x 46, 3, 10
vadduwm 0, 10, 1
vrlw 0, 0, 2
vand 0, 0, 3
vmuluwm 0, 0, 4
vadduwm 0, 0, 5
vrlw 0, 0, 6
vand 0, 0, 7
vsubuwm 9, 0, 8
vminuw 0, 0, 9
vmuluwm 0, 0, 11
vsubuwm 0, 10, 0
vadduwm 9, 0, 12
vminuw 0, 0, 9
vadduwm 13, 14, 1
vrlw 13, 13, 2
vand 13, 13, 3
vmuluwm 13, 13, 4
vadduwm 13, 13, 5
vrlw 13, 13, 6
vand 13, 13, 7
vsubuwm 9, 13, 8
vminuw 13, 13, 9
vmuluwm 13, 13, 11
vsubuwm 13, 14, 13
vadduwm 9, 13, 12
vminuw 13, 13, 9
stxvd2x 32, 0, 5
stxvd2x 45, 5, 10
addi 3, 3, 32
addi 5, 5, 32
addi 6, 6, -1
cmpldi 0, 6, 0
bne 0, 22b
blr"#,
    )
}
