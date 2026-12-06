// bench/ prototype: hand-edited, never merged.
//! The internal function `vg_mlkem_sample_ntt` for `powerpc64le`, whose text is in
//! `assembly/internal/vg_mlkem_sample_ntt.s`.
#![allow(dead_code)]

/// An internal function of the verified functions of this crate (`VG.Rust.Internal`): code that they call, which is not itself an artifact. It has no contract of its own: the proof of each function that calls it covers its code, which the model runs for the call (`Code.call`), and the emitter checks that every call of it is of this code.
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_mlkem_sample_ntt() {
    core::arch::naked_asm!(
        r#".base64 "pgIIfJAGpfuYBsX7oAbl+6gGBfgAAKM7AADEOwAA5TsAAAA4AAAf+AgAH/gQAB/4GAAf+CAAH/goAB/4MAAf+DgAH/hAAB/4SAAf+FAAH/hYAB/4YAAf+GgAH/hwAB/4eAAf+IAAH/iIAB/4kAAf+JgAH/igAB/4qAAf+LAAH/i4AB/4wAAf+AAAfzioAIA4AACgOAAA3TgiAOA4yAAfOQ=="
bl {vg_keccak_absorb_scratch}
.base64 "AACjOAAAfzioAIA4HwDAOMgA/zg="
bl {vg_keccak_pad_scratch}
.base64 "AAB/OKgAgDgAAKA4SAPfOPgB4DjIAB85"
bl {vg_keccak_squeeze_scratch}
.base64 "SAN/OAAAnjgAAKA4qADAOA=="
20:
cmpldi %cr0, %r6, 0
beq %cr0, 33f
cmpldi %cr0, %r5, 254
bgt %cr0, 30f
lwz %r7, 0(%r3)
rldicl %r10, %r7, 0, 52
rldicl %r11, %r7, 52, 52
addi %r12, %r10, -3329
rldicl %r12, %r12, 1, 63
stw %r10, 0(%r4)
rldicr %r9, %r12, 2, 61
add %r4, %r4, %r9
add %r5, %r5, %r12
addi %r12, %r11, -3329
rldicl %r12, %r12, 1, 63
stw %r11, 0(%r4)
rldicr %r9, %r12, 2, 61
add %r4, %r4, %r9
add %r5, %r5, %r12
addi %r3, %r3, 3
addi %r6, %r6, -1
b 20b
30:
.base64 "AADjiAEAA4kCACOJxuAKeSBlSnkUUkd9AuELeeQmLHkUYmt9//KKOeAPjHkA/+U44A/neDg4jH0AACwo"
beq %cr0, 31f
.base64 "AABEkQQAhDgBAKU4"
31:
.base64 "//KLOeAPjHkA/+U44A/neDg4jH0AACwo"
beq %cr0, 32f
.base64 "AABkkQQAhDgBAKU4"
32:
.base64 "AwBjOP//xjgAACYo"
bne %cr0, 30b
33:
.base64 "AsKgeAAAICg="
beq %cr0, 23f
b 24f
23:
.base64 "AAAAOAAAH/gIAB/4EAAf+BgAH/ggAB/4KAAf+DAAH/g4AB/4QAAf+EgAH/hQAB/4WAAf+GAAH/hoAB/4cAAf+HgAH/iAAB/4iAAf+JAAH/iYAB/4oAAf+KgAH/iwAB/4uAAf+MAAH/gAAH84qACAOAAAoDgAAN04IgDgOMgAHzk="
bl {vg_keccak_absorb_scratch}
.base64 "AACjOAAAfzioAIA4HwDAOMgA/zg="
bl {vg_keccak_pad_scratch}
.base64 "AAB/OKgAgDgAAKA4SAPfOEgD4DjIAB85"
bl {vg_keccak_squeeze_scratch}
.base64 "SAN/OAAAnjgAAKA4GAHAOA=="
25:
cmpldi %cr0, %r6, 0
beq %cr0, 38f
cmpldi %cr0, %r5, 254
bgt %cr0, 35f
lwz %r7, 0(%r3)
rldicl %r10, %r7, 0, 52
rldicl %r11, %r7, 52, 52
addi %r12, %r10, -3329
rldicl %r12, %r12, 1, 63
stw %r10, 0(%r4)
rldicr %r9, %r12, 2, 61
add %r4, %r4, %r9
add %r5, %r5, %r12
addi %r12, %r11, -3329
rldicl %r12, %r12, 1, 63
stw %r11, 0(%r4)
rldicr %r9, %r12, 2, 61
add %r4, %r4, %r9
add %r5, %r5, %r12
addi %r3, %r3, 3
addi %r6, %r6, -1
b 25b
35:
.base64 "AADjiAEAA4kCACOJxuAKeSBlSnkUUkd9AuELeeQmLHkUYmt9//KKOeAPjHkA/+U44A/neDg4jH0AACwo"
beq %cr0, 36f
.base64 "AABEkQQAhDgBAKU4"
36:
.base64 "//KLOeAPjHkA/+U44A/neDg4jH0AACwo"
beq %cr0, 37f
.base64 "AABkkQQAhDgBAKU4"
37:
.base64 "AwBjOP//xjgAACYo"
bne %cr0, 35b
38:
24:
.base64 "AsKjeKgGH+imAwh8kAa/65gG3+ugBv/rIACATg==""#,
        vg_keccak_absorb_scratch = sym crate::ed448::vg_keccak_absorb_scratch::vg_keccak_absorb_scratch,
        vg_keccak_pad_scratch = sym crate::ed448::vg_keccak_pad_scratch::vg_keccak_pad_scratch,
        vg_keccak_squeeze_scratch = sym crate::ed448::vg_keccak_squeeze_scratch::vg_keccak_squeeze_scratch,
    )
}
