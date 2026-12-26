// Prototype (bench only): hand-edited.
//! The internal function `vg_mldsa_dot_inverse4` for `aarch64`, whose text is in
//! `assembly/internal/vg_mldsa_dot_inverse4.s`.
#![allow(dead_code)]

/// An internal function of the verified functions of this crate (`VG.Rust.Internal`): code that they call, which is not itself an artifact. It has no contract of its own: the proof of each function that calls it covers its code, which the model runs for the call (`Code.call`), and the emitter checks that every call of it is of this code.
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_mldsa_dot_inverse4() {
    core::arch::naked_asm!(
        r"add x13, x1, #0
add x14, x2, #0",
        concat!("adrp x1, ", vg_sym_page!("{VG_MLDSA_INV_FOLDED}")),
        concat!("add x1, x1, ", vg_sym_pageoff!("{VG_MLDSA_INV_FOLDED}")),
        r"movz w10, #8193, lsl #0
movk w10, #896, lsl #16
dup v30.4s, w10
movz w9, #57345, lsl #0
movk w9, #127, lsl #16
dup v31.4s, w9
movz x11, #8, lsl #0
20:
ldr q17, [x14, #0]
ldr q16, [x13, #0]
smull v18.2d, v16.2s, v17.2s
smull2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #1024]
ldr q17, [x14, #1024]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q16, [x13, #2048]
ldr q17, [x14, #2048]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q17, [x14, #3072]
ldr q16, [x13, #3072]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q16, [x13, #16]
ldr q17, [x14, #16]
uzp1 v20.4s, v18.4s, v19.4s
mul v20.4s, v20.4s, v30.4s
uzp2 v0.4s, v18.4s, v19.4s
smull2 v19.2d, v16.4s, v17.4s
smull v18.2d, v16.2s, v17.2s
ldr q16, [x13, #1040]
ldr q17, [x14, #1040]
sqdmulh v20.4s, v20.4s, v31.4s
sshr v20.4s, v20.4s, #1
ldr q21, [x1, #16]
smlal2 v19.2d, v16.4s, v17.4s
sub v0.4s, v0.4s, v20.4s
smlal v18.2d, v16.2s, v17.2s
ldr q16, [x13, #2064]
ldr q17, [x14, #2064]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q17, [x14, #3088]
ldr q16, [x13, #3088]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #32]
uzp2 v1.4s, v18.4s, v19.4s
ldr q17, [x14, #32]
uzp1 v20.4s, v18.4s, v19.4s
smull v18.2d, v16.2s, v17.2s
mul v20.4s, v20.4s, v30.4s
smull2 v19.2d, v16.4s, v17.4s
ldr q17, [x14, #1056]
sqdmulh v20.4s, v20.4s, v31.4s
sshr v20.4s, v20.4s, #1
ldr q16, [x13, #1056]
smlal v18.2d, v16.2s, v17.2s
sub v1.4s, v1.4s, v20.4s
smlal2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #2080]
ldr q17, [x14, #2080]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q16, [x13, #3104]
ldr q17, [x14, #3104]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q16, [x13, #48]
uzp2 v2.4s, v18.4s, v19.4s
ldr q17, [x14, #48]
uzp1 v20.4s, v18.4s, v19.4s
mul v20.4s, v20.4s, v30.4s
sqdmulh v20.4s, v20.4s, v31.4s
sshr v20.4s, v20.4s, #1
smull v18.2d, v16.2s, v17.2s
smull2 v19.2d, v16.4s, v17.4s
ldr q17, [x14, #1072]
ldr q16, [x13, #1072]
smlal v18.2d, v16.2s, v17.2s
sub v2.4s, v2.4s, v20.4s
smlal2 v19.2d, v16.4s, v17.4s
ldr q17, [x14, #2096]
ldr q16, [x13, #2096]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #3120]
ldr q17, [x14, #3120]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
uzp1 v20.4s, v18.4s, v19.4s
ldr q16, [x13, #64]
uzp2 v3.4s, v18.4s, v19.4s
ldr q17, [x14, #64]
smull v18.2d, v16.2s, v17.2s
smull2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #1088]
mul v20.4s, v20.4s, v30.4s
sqdmulh v20.4s, v20.4s, v31.4s
ldr q17, [x14, #1088]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q17, [x14, #2112]
ldr q16, [x13, #2112]
sshr v20.4s, v20.4s, #1
sub v3.4s, v3.4s, v20.4s
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q17, [x14, #3136]
ldr q16, [x13, #3136]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q17, [x14, #80]
uzp1 v20.4s, v18.4s, v19.4s
mul v20.4s, v20.4s, v30.4s
ldr q16, [x13, #80]
uzp2 v4.4s, v18.4s, v19.4s
smull2 v19.2d, v16.4s, v17.4s
smull v18.2d, v16.2s, v17.2s
ldr q17, [x14, #1104]
sqdmulh v20.4s, v20.4s, v31.4s
ldr q16, [x13, #1104]
smlal v18.2d, v16.2s, v17.2s
sshr v20.4s, v20.4s, #1
smlal2 v19.2d, v16.4s, v17.4s
ldr q16, [x13, #2128]
ldr q17, [x14, #2128]
smlal v18.2d, v16.2s, v17.2s
sub v4.4s, v4.4s, v20.4s
smlal2 v19.2d, v16.4s, v17.4s
ldr q17, [x14, #3152]
ldr q16, [x13, #3152]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
uzp2 v5.4s, v18.4s, v19.4s
ldr q16, [x13, #96]
ldr q17, [x14, #96]
uzp1 v20.4s, v18.4s, v19.4s
smull2 v19.2d, v16.4s, v17.4s
smull v18.2d, v16.2s, v17.2s
ldr q16, [x13, #1120]
ldr q17, [x14, #1120]
smlal2 v19.2d, v16.4s, v17.4s
mul v20.4s, v20.4s, v30.4s
sqdmulh v20.4s, v20.4s, v31.4s
sshr v20.4s, v20.4s, #1
sub v5.4s, v5.4s, v20.4s
smlal v18.2d, v16.2s, v17.2s
ldr q16, [x13, #2144]
ldr q17, [x14, #2144]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q17, [x14, #3168]
ldr q16, [x13, #3168]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
ldr q17, [x14, #112]
ldr q16, [x13, #112]
uzp1 v20.4s, v18.4s, v19.4s
uzp2 v6.4s, v18.4s, v19.4s
smull2 v19.2d, v16.4s, v17.4s
smull v18.2d, v16.2s, v17.2s
ldr q16, [x13, #1136]
mul v20.4s, v20.4s, v30.4s
sqdmulh v20.4s, v20.4s, v31.4s
ldr q17, [x14, #1136]
smlal2 v19.2d, v16.4s, v17.4s
sshr v20.4s, v20.4s, #1
sub v6.4s, v6.4s, v20.4s
smlal v18.2d, v16.2s, v17.2s
ldr q17, [x14, #2160]
ldr q16, [x13, #2160]
smlal2 v19.2d, v16.4s, v17.4s
smlal v18.2d, v16.2s, v17.2s
ldr q17, [x14, #3184]
ldr q16, [x13, #3184]
smlal v18.2d, v16.2s, v17.2s
smlal2 v19.2d, v16.4s, v17.4s
uzp2 v16.4s, v0.4s, v1.4s
uzp1 v0.4s, v0.4s, v1.4s
uzp1 v20.4s, v18.4s, v19.4s
mul v20.4s, v20.4s, v30.4s
sub v1.4s, v0.4s, v16.4s
add v0.4s, v0.4s, v16.4s
uzp2 v7.4s, v18.4s, v19.4s
sqdmulh v20.4s, v20.4s, v31.4s
sshr v20.4s, v20.4s, #1
sqdmulh v16.4s, v1.4s, v21.4s
sub v7.4s, v7.4s, v20.4s
ldr q20, [x1, #0]
mul v1.4s, v1.4s, v20.4s
mls v1.4s, v16.4s, v31.4s
trn2 v16.4s, v0.4s, v1.4s
trn1 v0.4s, v0.4s, v1.4s
uzp2 v1.4s, v2.4s, v3.4s
uzp1 v2.4s, v2.4s, v3.4s
sub v3.4s, v2.4s, v1.4s
add v2.4s, v2.4s, v1.4s
ldr q20, [x1, #32]
ldr q21, [x1, #48]
sqdmulh v1.4s, v3.4s, v21.4s
mul v3.4s, v3.4s, v20.4s
mls v3.4s, v1.4s, v31.4s
ldr q21, [x1, #80]
ldr q20, [x1, #64]
trn2 v1.4s, v2.4s, v3.4s
trn1 v2.4s, v2.4s, v3.4s
uzp2 v3.4s, v4.4s, v5.4s
uzp1 v4.4s, v4.4s, v5.4s
sub v5.4s, v4.4s, v3.4s
add v4.4s, v4.4s, v3.4s
sqdmulh v3.4s, v5.4s, v21.4s
ldr q21, [x1, #112]
mul v5.4s, v5.4s, v20.4s
mls v5.4s, v3.4s, v31.4s
trn2 v3.4s, v4.4s, v5.4s
trn1 v4.4s, v4.4s, v5.4s
ldr q20, [x1, #96]
uzp2 v5.4s, v6.4s, v7.4s
uzp1 v6.4s, v6.4s, v7.4s
sub v7.4s, v6.4s, v5.4s
add v6.4s, v6.4s, v5.4s
sqdmulh v5.4s, v7.4s, v21.4s
mul v7.4s, v7.4s, v20.4s
ldr q20, [x1, #128]
mls v7.4s, v5.4s, v31.4s
trn2 v5.4s, v6.4s, v7.4s
trn1 v6.4s, v6.4s, v7.4s
ldr q21, [x1, #144]
sub v7.4s, v0.4s, v16.4s
add v0.4s, v0.4s, v16.4s
sqdmulh v16.4s, v7.4s, v21.4s
mul v7.4s, v7.4s, v20.4s
ldr q21, [x1, #176]
mls v7.4s, v16.4s, v31.4s
ldr q20, [x1, #160]
trn2 v16.2d, v0.2d, v7.2d
trn1 v0.2d, v0.2d, v7.2d
sub v7.4s, v2.4s, v1.4s
add v2.4s, v2.4s, v1.4s
sqdmulh v1.4s, v7.4s, v21.4s
mul v7.4s, v7.4s, v20.4s
ldr q21, [x1, #208]
mls v7.4s, v1.4s, v31.4s
trn2 v1.2d, v2.2d, v7.2d
trn1 v2.2d, v2.2d, v7.2d
sub v7.4s, v4.4s, v3.4s
add v4.4s, v4.4s, v3.4s
sqdmulh v3.4s, v7.4s, v21.4s
ldr q20, [x1, #192]
mul v7.4s, v7.4s, v20.4s
ldr q20, [x1, #224]
mls v7.4s, v3.4s, v31.4s
ldr q21, [x1, #240]
trn2 v3.2d, v4.2d, v7.2d
trn1 v4.2d, v4.2d, v7.2d
sub v7.4s, v6.4s, v5.4s
add v6.4s, v6.4s, v5.4s
sqdmulh v5.4s, v7.4s, v21.4s
ldr q21, [x1, #272]
mul v7.4s, v7.4s, v20.4s
ldr q20, [x1, #256]
mls v7.4s, v5.4s, v31.4s
trn2 v5.2d, v6.2d, v7.2d
trn1 v6.2d, v6.2d, v7.2d
sub v7.4s, v0.4s, v16.4s
add v0.4s, v0.4s, v16.4s
sqdmulh v16.4s, v7.4s, v21.4s
mul v7.4s, v7.4s, v20.4s
mls v7.4s, v16.4s, v31.4s
sub v16.4s, v2.4s, v1.4s
ldr q20, [x1, #288]
ldr q21, [x1, #304]
add v2.4s, v2.4s, v1.4s
sqdmulh v1.4s, v16.4s, v21.4s
mul v16.4s, v16.4s, v20.4s
ldr q21, [x1, #336]
ldr q20, [x1, #320]
mls v16.4s, v1.4s, v31.4s
sub v1.4s, v4.4s, v3.4s
add v4.4s, v4.4s, v3.4s
sqdmulh v3.4s, v1.4s, v21.4s
ldr q21, [x1, #368]
mul v1.4s, v1.4s, v20.4s
ldr q20, [x1, #352]
mls v1.4s, v3.4s, v31.4s
sub v3.4s, v6.4s, v5.4s
add v6.4s, v6.4s, v5.4s
sqdmulh v5.4s, v3.4s, v21.4s
mul v3.4s, v3.4s, v20.4s
mls v3.4s, v5.4s, v31.4s
sub v5.4s, v0.4s, v2.4s
add v0.4s, v0.4s, v2.4s
ldr q20, [x1, #384]
ldr q21, [x1, #400]
sqdmulh v2.4s, v5.4s, v21.4s
mul v5.4s, v5.4s, v20.4s
mls v5.4s, v2.4s, v31.4s
sub v2.4s, v7.4s, v16.4s
add v7.4s, v7.4s, v16.4s
sqdmulh v16.4s, v2.4s, v21.4s
mul v2.4s, v2.4s, v20.4s
mls v2.4s, v16.4s, v31.4s
sub v16.4s, v4.4s, v6.4s
ldr q21, [x1, #432]
ldr q20, [x1, #416]
add v4.4s, v4.4s, v6.4s
sqdmulh v6.4s, v16.4s, v21.4s
mul v16.4s, v16.4s, v20.4s
mls v16.4s, v6.4s, v31.4s
sub v6.4s, v1.4s, v3.4s
add v1.4s, v1.4s, v3.4s
sqdmulh v3.4s, v6.4s, v21.4s
mul v6.4s, v6.4s, v20.4s
ldr q20, [x1, #448]
mls v6.4s, v3.4s, v31.4s
sub v3.4s, v0.4s, v4.4s
add v0.4s, v0.4s, v4.4s
ldr q21, [x1, #464]
sqdmulh v4.4s, v3.4s, v21.4s
mul v3.4s, v3.4s, v20.4s
str q0, [x0, #0]
mls v3.4s, v4.4s, v31.4s
sub v4.4s, v7.4s, v1.4s
add v7.4s, v7.4s, v1.4s
sqdmulh v1.4s, v4.4s, v21.4s
mul v4.4s, v4.4s, v20.4s
mls v4.4s, v1.4s, v31.4s
str q3, [x0, #64]
sub v1.4s, v5.4s, v16.4s
str q7, [x0, #16]
add v5.4s, v5.4s, v16.4s
sqdmulh v16.4s, v1.4s, v21.4s
str q4, [x0, #80]
mul v1.4s, v1.4s, v20.4s
mls v1.4s, v16.4s, v31.4s
sub v16.4s, v2.4s, v6.4s
add v2.4s, v2.4s, v6.4s
sqdmulh v6.4s, v16.4s, v21.4s
mul v16.4s, v16.4s, v20.4s
str q1, [x0, #96]
str q2, [x0, #48]
mls v16.4s, v6.4s, v31.4s
str q16, [x0, #112]
str q5, [x0, #32]
add x13, x13, #128
add x14, x14, #128
add x0, x0, #128
add x1, x1, #480
sub x11, x11, #1
cbnz x11, 20b
sub x0, x0, #1024
add x2, x0, #0
movz x12, #8, lsl #0
ldr q27, [x1, #0]
ldr q28, [x1, #32]
dup v17.4s, v27.s[0]
dup v18.4s, v28.s[0]
dup v19.4s, v27.s[1]
dup v20.4s, v28.s[1]
dup v21.4s, v27.s[2]
dup v22.4s, v28.s[2]
dup v23.4s, v27.s[3]
dup v24.4s, v28.s[3]
ldr q27, [x1, #16]
ldr q28, [x1, #48]
dup v25.4s, v27.s[0]
dup v26.4s, v28.s[0]
trn2 v29.4s, v27.4s, v28.4s
movz w9, #16382, lsl #0
movk w9, #0, lsl #16
dup v30.4s, w9
movz w9, #3587, lsl #0
movk w9, #64, lsl #16
mov v30.s[1], w9
movz w9, #24764, lsl #0
movk w9, #123, lsl #16
mov v30.s[2], w9
movz w9, #39663, lsl #0
movk w9, #31615, lsl #16
mov v30.s[3], w9
21:
ldr q1, [x2, #128]
ldr q4, [x2, #512]
ldr q3, [x2, #384]
ldr q5, [x2, #640]
ldr q0, [x2, #0]
sub v16.4s, v0.4s, v1.4s
add v0.4s, v0.4s, v1.4s
sqdmulh v1.4s, v16.4s, v18.4s
mul v16.4s, v16.4s, v17.4s
ldr q6, [x2, #768]
mls v16.4s, v1.4s, v31.4s
ldr q2, [x2, #256]
sub v1.4s, v2.4s, v3.4s
add v2.4s, v2.4s, v3.4s
sqdmulh v3.4s, v1.4s, v20.4s
mul v1.4s, v1.4s, v19.4s
mls v1.4s, v3.4s, v31.4s
sub v3.4s, v4.4s, v5.4s
add v4.4s, v4.4s, v5.4s
ldr q7, [x2, #896]
sqdmulh v5.4s, v3.4s, v22.4s
mul v3.4s, v3.4s, v21.4s
mls v3.4s, v5.4s, v31.4s
sub v5.4s, v6.4s, v7.4s
add v6.4s, v6.4s, v7.4s
sqdmulh v7.4s, v5.4s, v24.4s
mul v5.4s, v5.4s, v23.4s
mls v5.4s, v7.4s, v31.4s
sub v7.4s, v0.4s, v2.4s
add v0.4s, v0.4s, v2.4s
sqdmulh v2.4s, v7.4s, v26.4s
mul v7.4s, v7.4s, v25.4s
mls v7.4s, v2.4s, v31.4s
sub v2.4s, v16.4s, v1.4s
add v16.4s, v16.4s, v1.4s
sqdmulh v1.4s, v2.4s, v26.4s
mul v2.4s, v2.4s, v25.4s
mls v2.4s, v1.4s, v31.4s
sub v1.4s, v4.4s, v6.4s
add v4.4s, v4.4s, v6.4s
sqdmulh v6.4s, v1.4s, v29.s[1]
mul v1.4s, v1.4s, v29.s[0]
mls v1.4s, v6.4s, v31.4s
sub v6.4s, v3.4s, v5.4s
add v3.4s, v3.4s, v5.4s
sqdmulh v5.4s, v6.4s, v29.s[1]
mul v6.4s, v6.4s, v29.s[0]
mls v6.4s, v5.4s, v31.4s
sub v5.4s, v0.4s, v4.4s
add v0.4s, v0.4s, v4.4s
sqdmulh v4.4s, v5.4s, v30.s[3]
mul v5.4s, v5.4s, v30.s[2]
mls v5.4s, v4.4s, v31.4s
sub v4.4s, v16.4s, v3.4s
add v16.4s, v16.4s, v3.4s
sqdmulh v3.4s, v4.4s, v30.s[3]
mul v4.4s, v4.4s, v30.s[2]
mls v4.4s, v3.4s, v31.4s
sub v3.4s, v7.4s, v1.4s
add v7.4s, v7.4s, v1.4s
sqdmulh v1.4s, v3.4s, v30.s[3]
mul v3.4s, v3.4s, v30.s[2]
mls v3.4s, v1.4s, v31.4s
sub v1.4s, v2.4s, v6.4s
add v2.4s, v2.4s, v6.4s
sqdmulh v6.4s, v1.4s, v30.s[3]
mul v1.4s, v1.4s, v30.s[2]
mls v1.4s, v6.4s, v31.4s
sqdmulh v6.4s, v0.4s, v30.s[1]
mul v0.4s, v0.4s, v30.s[0]
mls v0.4s, v6.4s, v31.4s
sqdmulh v6.4s, v16.4s, v30.s[1]
mul v16.4s, v16.4s, v30.s[0]
mls v16.4s, v6.4s, v31.4s
sqdmulh v6.4s, v7.4s, v30.s[1]
mul v7.4s, v7.4s, v30.s[0]
mls v7.4s, v6.4s, v31.4s
sqdmulh v6.4s, v2.4s, v30.s[1]
mul v2.4s, v2.4s, v30.s[0]
mls v2.4s, v6.4s, v31.4s
add v6.4s, v0.4s, v31.4s
umin v0.4s, v0.4s, v6.4s
sub v6.4s, v0.4s, v31.4s
umin v0.4s, v0.4s, v6.4s
add v6.4s, v16.4s, v31.4s
umin v16.4s, v16.4s, v6.4s
sub v6.4s, v16.4s, v31.4s
umin v16.4s, v16.4s, v6.4s
add v6.4s, v7.4s, v31.4s
umin v7.4s, v7.4s, v6.4s
sub v6.4s, v7.4s, v31.4s
str q0, [x2, #0]
str q16, [x2, #128]
umin v7.4s, v7.4s, v6.4s
add v6.4s, v2.4s, v31.4s
umin v2.4s, v2.4s, v6.4s
sub v6.4s, v2.4s, v31.4s
umin v2.4s, v2.4s, v6.4s
add v6.4s, v5.4s, v31.4s
umin v5.4s, v5.4s, v6.4s
sub v6.4s, v5.4s, v31.4s
umin v5.4s, v5.4s, v6.4s
add v6.4s, v4.4s, v31.4s
umin v4.4s, v4.4s, v6.4s
str q2, [x2, #384]
sub v6.4s, v4.4s, v31.4s
umin v4.4s, v4.4s, v6.4s
str q7, [x2, #256]
add v6.4s, v3.4s, v31.4s
str q4, [x2, #640]
umin v3.4s, v3.4s, v6.4s
sub v6.4s, v3.4s, v31.4s
umin v3.4s, v3.4s, v6.4s
add v6.4s, v1.4s, v31.4s
umin v1.4s, v1.4s, v6.4s
str q3, [x2, #768]
sub v6.4s, v1.4s, v31.4s
umin v1.4s, v1.4s, v6.4s
str q1, [x2, #896]
str q5, [x2, #512]
add x2, x2, #16
sub x12, x12, #1
cbnz x12, 21b
ret
.p2align 6",
        VG_MLDSA_INV_FOLDED = sym crate::consts::VG_MLDSA_INV_FOLDED,
    )
}
