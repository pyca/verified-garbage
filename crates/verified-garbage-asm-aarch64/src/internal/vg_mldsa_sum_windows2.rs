// Prototype (bench only): hand-edited.
//! The internal function `vg_mldsa_sum_windows2` for `aarch64`, whose text is in
//! `assembly/internal/vg_mldsa_sum_windows2.s`.
#![allow(dead_code)]

/// An internal function of the verified functions of this crate (`VG.Rust.Internal`): code that they call, which is not itself an artifact. It has no contract of its own: the proof of each function that calls it covers its code, which the model runs for the call (`Code.call`), and the emitter checks that every call of it is of this code.
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_mldsa_sum_windows2() {
    core::arch::naked_asm!(
        r"movz w9, #4096, lsl #0
dup v24.4s, w9
movi v25.2d, #0
add x11, x0, #1024
movz x10, #8, lsl #0
20:
ldp q16, q17, [x5, #0]
ldp q18, q19, [x5, #32]
mov v20.16b, v16.16b
mov v21.16b, v17.16b
mov v22.16b, v18.16b
mov v23.16b, v19.16b
add x8, x3, #0
21:
movi v0.2d, #0
movi v1.2d, #0
movi v2.2d, #0
movi v3.2d, #0
movi v26.2d, #0
movi v27.2d, #0
movi v28.2d, #0
movi v29.2d, #0
subs x9, x8, x4
csel x7, x4, x8, hs
sub x8, x8, x7
tbz x7, #0, 30f
ldp w6, w9, [x1, #0]
add x1, x1, #8
add x6, x6, x2
add x9, x9, x2
ldp q4, q5, [x6, #0]
ldp q6, q7, [x9, #0]
add v4.16b, v4.16b, v6.16b
add v5.16b, v5.16b, v7.16b
add v0.16b, v0.16b, v4.16b
usra v2.16b, v4.16b, #4
add v1.16b, v1.16b, v5.16b
usra v3.16b, v5.16b, #4
sub x7, x7, #1
30:
cbz x7, 31f
22:
ldp w6, w9, [x1, #0]
add x1, x1, #8
add x6, x6, x2
add x9, x9, x2
ldp q4, q5, [x6, #0]
ldp q6, q7, [x9, #0]
add v4.16b, v4.16b, v6.16b
add v5.16b, v5.16b, v7.16b
add v0.16b, v0.16b, v4.16b
usra v2.16b, v4.16b, #4
add v1.16b, v1.16b, v5.16b
usra v3.16b, v5.16b, #4
ldp w6, w9, [x1, #0]
add x1, x1, #8
add x6, x6, x2
add x9, x9, x2
ldp q30, q31, [x6, #0]
ldp q6, q7, [x9, #0]
add v30.16b, v30.16b, v6.16b
add v31.16b, v31.16b, v7.16b
add v26.16b, v26.16b, v30.16b
usra v28.16b, v30.16b, #4
add v27.16b, v27.16b, v31.16b
usra v29.16b, v31.16b, #4
sub x7, x7, #2
cbnz x7, 22b
31:
add v0.16b, v0.16b, v26.16b
add v1.16b, v1.16b, v27.16b
add v2.16b, v2.16b, v28.16b
add v3.16b, v3.16b, v29.16b
shl v4.16b, v2.16b, #4
sub v0.16b, v0.16b, v4.16b
uaddw v16.8h, v16.8h, v0.8b
uaddw2 v17.8h, v17.8h, v0.16b
uaddw v20.8h, v20.8h, v2.8b
uaddw2 v21.8h, v21.8h, v2.16b
shl v4.16b, v3.16b, #4
sub v1.16b, v1.16b, v4.16b
uaddw v18.8h, v18.8h, v1.8b
uaddw2 v19.8h, v19.8h, v1.16b
uaddw v22.8h, v22.8h, v3.8b
uaddw2 v23.8h, v23.8h, v3.16b
cbnz x8, 21b
zip1 v4.8h, v16.8h, v25.8h
zip2 v5.8h, v16.8h, v25.8h
sub v4.4s, v4.4s, v24.4s
sub v5.4s, v5.4s, v24.4s
stp q4, q5, [x0, #0]
zip1 v4.8h, v17.8h, v25.8h
zip2 v5.8h, v17.8h, v25.8h
sub v4.4s, v4.4s, v24.4s
sub v5.4s, v5.4s, v24.4s
stp q4, q5, [x0, #32]
zip1 v4.8h, v18.8h, v25.8h
zip2 v5.8h, v18.8h, v25.8h
sub v4.4s, v4.4s, v24.4s
sub v5.4s, v5.4s, v24.4s
stp q4, q5, [x0, #64]
zip1 v4.8h, v19.8h, v25.8h
zip2 v5.8h, v19.8h, v25.8h
sub v4.4s, v4.4s, v24.4s
sub v5.4s, v5.4s, v24.4s
stp q4, q5, [x0, #96]
zip1 v4.8h, v20.8h, v25.8h
zip2 v5.8h, v20.8h, v25.8h
sub v4.4s, v4.4s, v24.4s
sub v5.4s, v5.4s, v24.4s
stp q4, q5, [x11, #0]
zip1 v4.8h, v21.8h, v25.8h
zip2 v5.8h, v21.8h, v25.8h
sub v4.4s, v4.4s, v24.4s
sub v5.4s, v5.4s, v24.4s
stp q4, q5, [x11, #32]
zip1 v4.8h, v22.8h, v25.8h
zip2 v5.8h, v22.8h, v25.8h
sub v4.4s, v4.4s, v24.4s
sub v5.4s, v5.4s, v24.4s
stp q4, q5, [x11, #64]
zip1 v4.8h, v23.8h, v25.8h
zip2 v5.8h, v23.8h, v25.8h
sub v4.4s, v4.4s, v24.4s
sub v5.4s, v5.4s, v24.4s
stp q4, q5, [x11, #96]
lsl x6, x3, #3
sub x1, x1, x6
add x2, x2, #32
add x5, x5, #64
add x0, x0, #128
add x11, x11, #128
sub x10, x10, #1
cbnz x10, 20b
ret
.p2align 6",
    )
}
