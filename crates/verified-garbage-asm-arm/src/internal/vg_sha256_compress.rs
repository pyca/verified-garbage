// UNPROVEN bench prototype (bench/ branch only): written by hand, not
// generated from Lean. Never merge.
//! The internal function `vg_sha256_compress` for `arm`: a speed prototype
//! using the Armv8 AArch32 SHA-256 instructions.
#![allow(dead_code)]

/// Bench-only prototype (see the module docs).
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_sha256_compress() {
    core::arch::naked_asm!(
        r".arch armv8-a
.fpu crypto-neon-fp-armv8
cmp r2, #0
beq 20f
str r4, [r3, #68]
31:
adr r4, 31b
ldr r12, 32f
add r4, r4, r12
vld1.32 {{d0-d3}}, [r0]
21:
vld1.8 {{d16-d19}}, [r1]!
vld1.8 {{d20-d23}}, [r1]!
vmov q12, q0
vmov q13, q1
vrev32.8 q8, q8
vrev32.8 q9, q9
vrev32.8 q10, q10
vrev32.8 q11, q11
mov r12, r4
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q8
vmov q3, q0
sha256su0.32 q8, q9
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q8, q10, q11
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q9
vmov q3, q0
sha256su0.32 q9, q10
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q9, q11, q8
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q10
vmov q3, q0
sha256su0.32 q10, q11
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q10, q8, q9
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q11
vmov q3, q0
sha256su0.32 q11, q8
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q11, q9, q10
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q8
vmov q3, q0
sha256su0.32 q8, q9
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q8, q10, q11
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q9
vmov q3, q0
sha256su0.32 q9, q10
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q9, q11, q8
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q10
vmov q3, q0
sha256su0.32 q10, q11
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q10, q8, q9
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q11
vmov q3, q0
sha256su0.32 q11, q8
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q11, q9, q10
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q8
vmov q3, q0
sha256su0.32 q8, q9
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q8, q10, q11
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q9
vmov q3, q0
sha256su0.32 q9, q10
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q9, q11, q8
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q10
vmov q3, q0
sha256su0.32 q10, q11
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q10, q8, q9
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q11
vmov q3, q0
sha256su0.32 q11, q8
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
sha256su1.32 q11, q9, q10
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q8
vmov q3, q0
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q9
vmov q3, q0
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q10
vmov q3, q0
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q2, q2, q11
vmov q3, q0
sha256h.32 q0, q1, q2
sha256h2.32 q1, q3, q2
vadd.i32 q0, q0, q12
vadd.i32 q1, q1, q13
subs r2, r2, #1
bne 21b
vst1.32 {{d0-d3}}, [r0]
vmov.i32 q0, #0
vmov.i32 q1, #0
vmov.i32 q2, #0
vmov.i32 q3, #0
vmov.i32 q8, #0
vmov.i32 q9, #0
vmov.i32 q10, #0
vmov.i32 q11, #0
vmov.i32 q12, #0
vmov.i32 q13, #0
ldr r4, [r3, #68]
20:
bx lr
.p2align 2
32:
.word 30f - 31b
.p2align 4
30:
.word 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5
.word 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
.word 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3
.word 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
.word 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc
.word 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
.word 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7
.word 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
.word 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13
.word 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
.word 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3
.word 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
.word 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5
.word 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
.word 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208
.word 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
.p2align 6",
    )
}
