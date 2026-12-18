// UNPROVEN bench prototype (bench/ branch only): written by hand by
// /tmp/.../gen_thash4.py, not generated from Lean. Never merge.
//! The internal function `vg_slhdsa_sha2_thash4_n16` for `arm`: a speed
//! prototype using the Armv8 AArch32 SHA-256 instructions, two lanes
//! interleaved.
#![allow(dead_code)]

/// Bench-only prototype (see the module docs).
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_slhdsa_sha2_thash4_n16() {
    core::arch::naked_asm!(
        r".arch armv8-a
.fpu crypto-neon-fp-armv8
str r5, [r4, #880]
str r6, [r4, #884]
str r7, [r4, #888]
str r8, [r4, #892]
str r9, [r4, #896]
str lr, [r4, #900]
vpush {{d8-d15}}
sub sp, sp, #640
mov r5, r0
mov r6, r1
mov r7, r2
add r8, r2, #46
lsr r8, r8, #6
mov r9, r3
31:
adr r3, 31b
ldr r12, 32f
add r3, r3, r12
ldr r12, [r5, #0]
str r12, [r4, #640]
ldr r12, [r5, #4]
str r12, [r4, #644]
ldr r12, [r5, #8]
str r12, [r4, #648]
ldr r12, [r5, #12]
str r12, [r4, #652]
mov r12, #0
str r12, [r4, #656]
str r12, [r4, #660]
str r12, [r4, #664]
str r12, [r4, #668]
str r12, [r4, #672]
str r12, [r4, #676]
str r12, [r4, #680]
str r12, [r4, #684]
str r12, [r4, #688]
str r12, [r4, #692]
str r12, [r4, #696]
str r12, [r4, #700]
add r12, r3, #256
vld1.32 {{d0-d3}}, [r12]
vmov q4, q0
vmov q5, q1
add r0, r4, #640
mov r1, r0
mov r2, #1
bl 40f
add r12, r4, #736
vst1.32 {{d0-d3}}, [r12]
mov r12, #0
mov r0, r4
lsl r1, r8, #4
20:
str r12, [r0, #0]
add r0, r0, #4
subs r1, r1, #1
bne 20b
add r0, r4, r7
sub r0, r0, #26
mov r12, #128
strb r12, [r0, #0]
add r0, r4, r8, lsl #6
sub r0, r0, #4
add r12, r7, #38
lsl r12, r12, #3
rev r12, r12
str r12, [r0, #0]
mov r0, r4
mov r1, sp
mov r2, r8
23:
vld1.8 {{d16-d19}}, [r0]!
vld1.8 {{d20-d23}}, [r0]!
vst1.8 {{d16-d19}}, [r1]!
vst1.8 {{d20-d23}}, [r1]!
subs r2, r2, #1
bne 23b
21:
ldrb r12, [r5, #19]
strb r12, [r4, #0]
ldrb r12, [r5, #24]
strb r12, [r4, #1]
ldrb r12, [r5, #25]
strb r12, [r4, #2]
ldrb r12, [r5, #26]
strb r12, [r4, #3]
ldrb r12, [r5, #27]
strb r12, [r4, #4]
ldrb r12, [r5, #28]
strb r12, [r4, #5]
ldrb r12, [r5, #29]
strb r12, [r4, #6]
ldrb r12, [r5, #30]
strb r12, [r4, #7]
ldrb r12, [r5, #31]
strb r12, [r4, #8]
ldrb r12, [r5, #35]
strb r12, [r4, #9]
ldrb r12, [r5, #36]
strb r12, [r4, #10]
ldrb r12, [r5, #37]
strb r12, [r4, #11]
ldrb r12, [r5, #38]
strb r12, [r4, #12]
ldrb r12, [r5, #39]
strb r12, [r4, #13]
ldrb r12, [r5, #40]
strb r12, [r4, #14]
ldrb r12, [r5, #41]
strb r12, [r4, #15]
ldrb r12, [r5, #42]
strb r12, [r4, #16]
ldrb r12, [r5, #43]
strb r12, [r4, #17]
ldrb r12, [r5, #44]
strb r12, [r4, #18]
ldrb r12, [r5, #45]
strb r12, [r4, #19]
ldrb r12, [r5, #46]
strb r12, [r4, #20]
ldrb r12, [r5, #47]
strb r12, [r4, #21]
mov r0, r5
cmp r9, #1
beq 2f
add r0, r5, r6
2:
ldrb r12, [r0, #19]
strb r12, [sp, #0]
ldrb r12, [r0, #24]
strb r12, [sp, #1]
ldrb r12, [r0, #25]
strb r12, [sp, #2]
ldrb r12, [r0, #26]
strb r12, [sp, #3]
ldrb r12, [r0, #27]
strb r12, [sp, #4]
ldrb r12, [r0, #28]
strb r12, [sp, #5]
ldrb r12, [r0, #29]
strb r12, [sp, #6]
ldrb r12, [r0, #30]
strb r12, [sp, #7]
ldrb r12, [r0, #31]
strb r12, [sp, #8]
ldrb r12, [r0, #35]
strb r12, [sp, #9]
ldrb r12, [r0, #36]
strb r12, [sp, #10]
ldrb r12, [r0, #37]
strb r12, [sp, #11]
ldrb r12, [r0, #38]
strb r12, [sp, #12]
ldrb r12, [r0, #39]
strb r12, [sp, #13]
ldrb r12, [r0, #40]
strb r12, [sp, #14]
ldrb r12, [r0, #41]
strb r12, [sp, #15]
ldrb r12, [r0, #42]
strb r12, [sp, #16]
ldrb r12, [r0, #43]
strb r12, [sp, #17]
ldrb r12, [r0, #44]
strb r12, [sp, #18]
ldrb r12, [r0, #45]
strb r12, [sp, #19]
ldrb r12, [r0, #46]
strb r12, [sp, #20]
ldrb r12, [r0, #47]
strb r12, [sp, #21]
sub r1, r7, #48
lsr r1, r1, #2
add r2, r5, #48
add r3, r4, #22
24:
ldr r12, [r2], #4
str r12, [r3], #4
subs r1, r1, #1
bne 24b
mov r0, r5
cmp r9, #1
beq 2f
add r0, r5, r6
2:
sub r1, r7, #48
lsr r1, r1, #2
add r2, r0, #48
add r3, sp, #22
25:
ldr r12, [r2], #4
str r12, [r3], #4
subs r1, r1, #1
bne 25b
26:
adr r3, 26b
ldr r12, 33f
add r3, r3, r12
add r12, r4, #736
vld1.32 {{d0-d3}}, [r12]
vmov q4, q0
vmov q5, q1
mov r0, r4
mov r1, sp
mov r2, r8
bl 40f
vrev32.8 q0, q0
vrev32.8 q4, q4
add r0, r5, #48
vst1.8 {{d0-d1}}, [r0]
mov r0, r5
cmp r9, #1
beq 2f
add r0, r5, r6
2:
add r0, r0, #48
vst1.8 {{d8-d9}}, [r0]
add r5, r5, r6, lsl #1
subs r9, r9, #2
bgt 21b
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
vmov.i32 q14, #0
vmov.i32 q15, #0
add sp, sp, #640
vpop {{d8-d15}}
ldr r5, [r4, #880]
ldr r6, [r4, #884]
ldr r7, [r4, #888]
ldr r8, [r4, #892]
ldr r9, [r4, #896]
ldr lr, [r4, #900]
bx lr
40:
add r12, r4, #704
vst1.32 {{d0-d3}}, [r12]
add r12, r4, #768
vst1.32 {{d8-d11}}, [r12]
vld1.8 {{d16-d19}}, [r0]!
vld1.8 {{d20-d23}}, [r0]!
vld1.8 {{d24-d27}}, [r1]!
vld1.8 {{d28-d31}}, [r1]!
vrev32.8 q8, q8
vrev32.8 q9, q9
vrev32.8 q10, q10
vrev32.8 q11, q11
vrev32.8 q12, q12
vrev32.8 q13, q13
vrev32.8 q14, q14
vrev32.8 q15, q15
mov r12, r3
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q12
vadd.i32 q2, q2, q8
vmov q3, q0
vmov q7, q4
sha256su0.32 q8, q9
sha256su0.32 q12, q13
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q8, q10, q11
sha256su1.32 q12, q14, q15
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q13
vadd.i32 q2, q2, q9
vmov q3, q0
vmov q7, q4
sha256su0.32 q9, q10
sha256su0.32 q13, q14
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q9, q11, q8
sha256su1.32 q13, q15, q12
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q14
vadd.i32 q2, q2, q10
vmov q3, q0
vmov q7, q4
sha256su0.32 q10, q11
sha256su0.32 q14, q15
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q10, q8, q9
sha256su1.32 q14, q12, q13
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q15
vadd.i32 q2, q2, q11
vmov q3, q0
vmov q7, q4
sha256su0.32 q11, q8
sha256su0.32 q15, q12
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q11, q9, q10
sha256su1.32 q15, q13, q14
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q12
vadd.i32 q2, q2, q8
vmov q3, q0
vmov q7, q4
sha256su0.32 q8, q9
sha256su0.32 q12, q13
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q8, q10, q11
sha256su1.32 q12, q14, q15
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q13
vadd.i32 q2, q2, q9
vmov q3, q0
vmov q7, q4
sha256su0.32 q9, q10
sha256su0.32 q13, q14
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q9, q11, q8
sha256su1.32 q13, q15, q12
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q14
vadd.i32 q2, q2, q10
vmov q3, q0
vmov q7, q4
sha256su0.32 q10, q11
sha256su0.32 q14, q15
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q10, q8, q9
sha256su1.32 q14, q12, q13
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q15
vadd.i32 q2, q2, q11
vmov q3, q0
vmov q7, q4
sha256su0.32 q11, q8
sha256su0.32 q15, q12
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q11, q9, q10
sha256su1.32 q15, q13, q14
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q12
vadd.i32 q2, q2, q8
vmov q3, q0
vmov q7, q4
sha256su0.32 q8, q9
sha256su0.32 q12, q13
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q8, q10, q11
sha256su1.32 q12, q14, q15
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q13
vadd.i32 q2, q2, q9
vmov q3, q0
vmov q7, q4
sha256su0.32 q9, q10
sha256su0.32 q13, q14
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q9, q11, q8
sha256su1.32 q13, q15, q12
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q14
vadd.i32 q2, q2, q10
vmov q3, q0
vmov q7, q4
sha256su0.32 q10, q11
sha256su0.32 q14, q15
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q10, q8, q9
sha256su1.32 q14, q12, q13
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q15
vadd.i32 q2, q2, q11
vmov q3, q0
vmov q7, q4
sha256su0.32 q11, q8
sha256su0.32 q15, q12
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
sha256su1.32 q11, q9, q10
sha256su1.32 q15, q13, q14
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q12
vadd.i32 q2, q2, q8
vmov q3, q0
vmov q7, q4
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q13
vadd.i32 q2, q2, q9
vmov q3, q0
vmov q7, q4
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q14
vadd.i32 q2, q2, q10
vmov q3, q0
vmov q7, q4
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
vld1.32 {{d4-d5}}, [r12]!
vadd.i32 q6, q2, q15
vadd.i32 q2, q2, q11
vmov q3, q0
vmov q7, q4
sha256h.32 q0, q1, q2
sha256h.32 q4, q5, q6
sha256h2.32 q1, q3, q2
sha256h2.32 q5, q7, q6
add r12, r4, #704
vld1.32 {{d4-d7}}, [r12]
add r12, r4, #768
vld1.32 {{d12-d15}}, [r12]
vadd.i32 q0, q0, q2
vadd.i32 q1, q1, q3
vadd.i32 q4, q4, q6
vadd.i32 q5, q5, q7
subs r2, r2, #1
bne 40b
bx lr
.p2align 2
32:
.word 30f - 31b
33:
.word 30f - 26b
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
.word 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a
.word 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
.p2align 6",
    )
}
