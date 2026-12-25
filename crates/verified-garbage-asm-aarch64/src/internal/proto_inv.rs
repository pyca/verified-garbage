//! BENCH ONLY, unverified (`bench/` branch, never a PR): crypto-notes' AArch64 NEON inversion (note 000002,
//! go/invert_arm64.s, MIT/CC0) in place of `vg_inv6` and `vg_inv9`. `proto_vg6` and `proto_vg9` read the
//! arguments those functions read and write the result where they write it: R²/x mod m, R = 2^(64·words).
#![allow(dead_code, clippy::all, unsafe_op_in_unsafe_fn)]

/// (m, 64·R² mod m), R = 2^(64·words): the start of e (a real implementation's seed constant).
pub(crate) static STARTS: [(&str, usize, [u64; 9], [u64; 9]); 6] = [
    ("P-384 p", 6, [0xffffffff, 0xffffffff00000000, 0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0], [0xffffff8000000040, 0x800000003f, 0xffffff8000000000, 0x800000003f, 0x40, 0x0, 0x0, 0x0, 0x0]),
    ("P-384 n", 6, [0xecec196accc52973, 0x581a0db248b0a77a, 0xc7634d81f4372ddf, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0, 0x0, 0x0], [0x85a27cc606b2ede7, 0xc7125060ec970fda, 0xb96826395164c861, 0x35245d2aac7316f, 0xec16de8a099a2575, 0x213b804ace6fc84f, 0x0, 0x0, 0x0]),
    ("brainpoolP384r1 p", 6, [0x874700133107ec53, 0xacd3a729901d1a71, 0x12b1da197fb71123, 0x152f7109ed5456b4, 0xf5d6f7e50e641df, 0x8cb91e82a3386d28, 0x0, 0x0, 0x0], [0x7093fe0394d4cfb8, 0xa0c92129dd3bde9d, 0xc991f4ce6bd88afc, 0x888dcb78064d4b01, 0xf95b11c9eb1e2e, 0x7e7f44869633d4f4, 0x0, 0x0, 0x0]),
    ("brainpoolP384r1 n", 6, [0x3b883202e9046565, 0xcf3ab6af6b7fc310, 0x1f166e6cac0425a7, 0x152f7109ed5456b3, 0xf5d6f7e50e641df, 0x8cb91e82a3386d28, 0x0, 0x0, 0x0], [0xea0beea910b12887, 0xbd6df69eb15c0c59, 0x92f66c6a4856646, 0x68affda3132c8e4b, 0x954844e1b118ad7a, 0x7a876e0b238bcedb, 0x0, 0x0, 0x0]),
    ("P-521 p", 9, [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1ff], [0x0, 0x10000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]),
    ("P-521 n", 9, [0xbb6fb71e91386409, 0x3bb5c9b8899c47ae, 0x7fcc0148f709a5d0, 0x51868783bf2f966b, 0xfffffffffffffffa, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1ff], [0xbf26119dccec84c1, 0x1ff6332d91d9b2fd, 0x2b4f451f9019774c, 0xa1da08bbc38a6494, 0x5b88f60b9271f71c, 0xfcf450addd5b8fb7, 0xf31b586a3959ef33, 0x6380f4524b435156, 0x14b]),
];

const VEIL: u64 = 0x5555_5555_5555_5555;
const W: usize = 10;

#[unsafe(naked)]
unsafe extern "C" fn divide_neon(_l: *mut [[u64; 2]; 19], _m: *const u32, _inv: u64, _count: i64, _public: i64) {
    core::arch::naked_asm!(
        r#"
.macro STEP
	eor   x7, x5, x4, asr #63
	tst   x6, #1
	asr   x8, x6, #1
	csel  x7, x7, xzr, ne
	ccmp  x4, #0, #0, ne
	sub   x12, x4, #1
	sub   x13, x20, x4
	sub   x6, x8, x7
	csel  x4, x12, x13, pl
	csinv x5, x5, x8, pl
.endm
.macro PUT
	orr   v31.16b, v31.16b, v0.16b
	eor   v0.16b, v0.16b, v25.16b
	str   q0, [x16], #16
.endm
.macro LIMB i, fg, de, lastfg, lastde
	ldr   q0, [x16, #16]
	eor   v0.16b, v0.16b, v25.16b
	smull v\fg\().2d, v26.2s, v0.s[0]
	smull v\de\().2d, v26.2s, v0.s[2]
	smlal v\fg\().2d, v27.2s, v0.s[1]
	smlal v\de\().2d, v27.2s, v0.s[3]
	smlal v\de\().2d, v28.2s, v1.s[\i]
	ssra  v\fg\().2d, v\lastfg\().2d, #30
	ssra  v\de\().2d, v\lastde\().2d, #30
	uzp1  v0.4s, v\fg\().4s, v\de\().4s
	and   v0.16b, v0.16b, v29.16b
	PUT
.endm
.macro NEXT a, b, to
	mul   \to, \a, x5
	madd  \to, \b, x6, \to
	ubfx  \to, \to, #30, #30
.endm
.macro NEWTON
	msub  x7, x10, x9, x8
	mul   x9, x9, x7
.endm

	stp   x19, x20, [sp, #-16]!
	fmov  d30, x2
	mov   x2, x3
	mov   x3, x4
	movi  v25.16b, #0x55
	mov   w7, #0x3fffffff
	dup   v29.4s, w7
	mov   x20, #-2
	mov   x4, #-1
	mov   x12, #(1 << 30)
	mov   x13, xzr
	mov   x14, xzr
	mov   x15, x12
1:	
	ldr   x5, [x0, #16]
	ldr   x7, [x0, #32]
	eor   x5, x5, #0x5555555555555555
	eor   x7, x7, #0x5555555555555555
	lsr   x6, x5, #32
	lsr   x8, x7, #32
	mov   w5, w5
	mov   w7, w7
	orr   x5, x5, x7, lsl #30
	orr   x6, x6, x8, lsl #30
	NEXT  x12, x13, x10
	NEXT  x14, x15, x11
	ldr   q0, [x0, #16]
	eor   v0.16b, v0.16b, v25.16b
	dup   v26.2s, w12
	mov   v26.s[1], w14
	dup   v27.2s, w13
	mov   v27.s[1], w15
	mul   v28.2s, v26.2s, v0.s[2]
	mla   v28.2s, v27.2s, v0.s[3]
	mul   v28.2s, v28.2s, v30.s[0]
	and   v28.8b, v28.8b, v29.8b
	movi  v6.16b, #0
	movi  v7.16b, #0
	movi  v31.16b, #0
	mov   x16, x0
	mov   x17, x1
	lsr   x5, x10, #1
	orr   x6, x11, #(1 << 61)
	add   x9, x10, x10, lsl #1
	eor   x9, x9, #2
	mov   x8, #2
	NEWTON
	NEWTON
	NEWTON
	mov   x19, #6
2:	
	ldr   q1, [x17]
	add   x17, x17, #12
	STEP
	LIMB  0, 2, 3, 6, 7
	STEP
	LIMB  1, 4, 5, 2, 3
	STEP
	LIMB  2, 6, 7, 4, 5
	STEP
	STEP
	sub   x19, x19, #1
	cbnz  x19, 2b
	ushr  v6.2d, v6.2d, #30
	ushr  v7.2d, v7.2d, #30
	uzp1  v0.4s, v6.4s, v7.4s
	PUT
	
	mov   x7, #(1 << 30)
	add   x13, x7, x5, lsl #1
	add   x15, x7, x6
	orr   x5, x13, #1
	asr   x13, x13, #31
	asr   x15, x15, #31
	lsl   x12, x5, #30
	lsl   x14, x6, #30
	msub  x12, x11, x13, x12
	msub  x14, x11, x15, x14
	mul   w12, w12, w9
	mul   w14, w14, w9
	sxtw  x12, w12
	sxtw  x14, w14
	sub   x2, x2, #1
	cbz   x2, 3f
	cbz   x3, 1b
	umov  w7, v31.s[1]
	cbnz  x7, 1b
3:	ldp   x19, x20, [sp], #16
	ret
.purgem STEP
.purgem PUT
.purgem LIMB
.purgem NEXT
.purgem NEWTON
"#
    )
}


#[unsafe(naked)]
unsafe extern "C" fn divide3_15(_l: *mut [u64; 2], _m: *const u32, _inv: u64, _count: i64) {
    core::arch::naked_asm!(
        r#"
	stp x19, x20, [sp, #-32]!
	stp x21, x22, [sp, #16]
	fmov d30, x2
	mov x2, x3
	movi v25.16b, #0x55
	mov w7, #0x3fffffff
	dup v29.4s, w7
	mov x4, #0
	mov x12, #(1 << 30)
	mov x13, xzr
	mov x14, xzr
	mov x15, x12
1:
	ldr x5, [x0, #16]
	ldr x7, [x0, #32]
	eor x5, x5, #0x5555555555555555
	eor x7, x7, #0x5555555555555555
	lsr x6, x5, #32
	lsr x8, x7, #32
	mov w5, w5
	mov w7, w7
	orr x5, x5, x7, lsl #30
	orr x6, x6, x8, lsl #30
	mul x10, x12, x5
	madd x10, x13, x6, x10
	ubfx x10, x10, #30, #30
	mul x11, x14, x5
	madd x11, x15, x6, x11
	ubfx x11, x11, #30, #30
	ldr q0, [x0, #16]
	eor v0.16b, v0.16b, v25.16b
	dup v26.2s, w12
	mov v26.s[1], w14
	dup v27.2s, w13
	mov v27.s[1], w15
	mul v28.2s, v26.2s, v0.s[2]
	mla v28.2s, v27.2s, v0.s[3]
	mul v28.2s, v28.2s, v30.s[0]
	and v28.8b, v28.8b, v29.8b
	movi v6.16b, #0
	movi v7.16b, #0
	mov x16, x0
	mov x17, x1
	mov x5, x10
	lsl x6, x11, #2
	orr x8, x11, #(1 << 61)
	add x9, x10, x10, lsl #1
	eor x9, x9, #2
	mov x21, #2
	msub x7, x10, x9, x21
	mul x9, x9, x7
	msub x7, x10, x9, x21
	mul x9, x9, x7
	msub x7, x10, x9, x21
	mul x9, x9, x7
	tst x6, #4
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q1, [x17, #0]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[0]
	ssra v2.2d, v6.2d, #30
	ssra v3.2d, v7.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v1.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[3]
	ssra v2.2d, v6.2d, #30
	ssra v3.2d, v7.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q31, [x17, #16]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v31.s[0]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v31.s[1]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v31.s[2]
	ssra v2.2d, v6.2d, #30
	ssra v3.2d, v7.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v31.s[3]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	ldr q1, [x17, #32]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[0]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[1]
	ssra v2.2d, v6.2d, #30
	ssra v3.2d, v7.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v1.s[2]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[3]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q31, [x17, #48]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v31.s[0]
	ssra v2.2d, v6.2d, #30
	ssra v3.2d, v7.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v31.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v31.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ushr v6.2d, v6.2d, #30
	ushr v7.2d, v7.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16]
	mov x7, #(1 << 30)
	add x13, x7, x5
	add x15, x6, x7, lsl #2
	lsl x12, x5, #30
	lsl x14, x6, #28
	asr x13, x13, #31
	asr x15, x15, #33
	msub x12, x13, x11, x12
	msub x14, x15, x11, x14
	mul w12, w12, w9
	mul w14, w14, w9
	sxtw x12, w12
	sxtw x14, w14
	subs x2, x2, #1
	b.ne 1b
	ldp x21, x22, [sp, #16]
	ldp x19, x20, [sp], #32
	ret
"#
    )
}

#[unsafe(naked)]
unsafe extern "C" fn divide3_20(_l: *mut [u64; 2], _m: *const u32, _inv: u64, _count: i64) {
    core::arch::naked_asm!(
        r#"
	stp x19, x20, [sp, #-32]!
	stp x21, x22, [sp, #16]
	fmov d30, x2
	mov x2, x3
	movi v25.16b, #0x55
	mov w7, #0x3fffffff
	dup v29.4s, w7
	mov x4, #0
	mov x12, #(1 << 30)
	mov x13, xzr
	mov x14, xzr
	mov x15, x12
1:
	ldr x5, [x0, #16]
	ldr x7, [x0, #32]
	eor x5, x5, #0x5555555555555555
	eor x7, x7, #0x5555555555555555
	lsr x6, x5, #32
	lsr x8, x7, #32
	mov w5, w5
	mov w7, w7
	orr x5, x5, x7, lsl #30
	orr x6, x6, x8, lsl #30
	mul x10, x12, x5
	madd x10, x13, x6, x10
	ubfx x10, x10, #30, #30
	mul x11, x14, x5
	madd x11, x15, x6, x11
	ubfx x11, x11, #30, #30
	ldr q0, [x0, #16]
	eor v0.16b, v0.16b, v25.16b
	dup v26.2s, w12
	mov v26.s[1], w14
	dup v27.2s, w13
	mov v27.s[1], w15
	mul v28.2s, v26.2s, v0.s[2]
	mla v28.2s, v27.2s, v0.s[3]
	mul v28.2s, v28.2s, v30.s[0]
	and v28.8b, v28.8b, v29.8b
	movi v16.16b, #0
	movi v17.16b, #0
	mov x16, x0
	mov x17, x1
	mov x5, x10
	lsl x6, x11, #2
	orr x8, x11, #(1 << 61)
	add x9, x10, x10, lsl #1
	eor x9, x9, #2
	mov x21, #2
	msub x7, x10, x9, x21
	mul x9, x9, x7
	msub x7, x10, x9, x21
	mul x9, x9, x7
	msub x7, x10, x9, x21
	mul x9, x9, x7
	tst x6, #4
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q1, [x17, #0]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v1.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v1.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q31, [x17, #16]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v31.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v31.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v31.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v31.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q1, [x17, #32]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v1.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v1.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q31, [x17, #48]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v31.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v31.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v31.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v31.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q1, [x17, #64]
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v2.2d, v26.2s, v0.s[0]
	smull v3.2d, v26.2s, v0.s[2]
	smlal v2.2d, v27.2s, v0.s[1]
	smlal v3.2d, v27.2s, v0.s[3]
	smlal v3.2d, v28.2s, v1.s[0]
	ssra v2.2d, v16.2d, #30
	ssra v3.2d, v17.2d, #30
	uzp1 v0.4s, v2.4s, v3.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v4.2d, v26.2s, v0.s[0]
	smull v5.2d, v26.2s, v0.s[2]
	smlal v4.2d, v27.2s, v0.s[1]
	smlal v5.2d, v27.2s, v0.s[3]
	smlal v5.2d, v28.2s, v1.s[1]
	ssra v4.2d, v2.2d, #30
	ssra v5.2d, v3.2d, #30
	uzp1 v0.4s, v4.4s, v5.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x20, x4, x4, le
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v6.2d, v26.2s, v0.s[0]
	smull v7.2d, v26.2s, v0.s[2]
	smlal v6.2d, v27.2s, v0.s[1]
	smlal v7.2d, v27.2s, v0.s[3]
	smlal v7.2d, v28.2s, v1.s[2]
	ssra v6.2d, v4.2d, #30
	ssra v7.2d, v5.2d, #30
	uzp1 v0.4s, v6.4s, v7.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	tst x6, #4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x20, x4, x20, ge
	tst x6, #2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x20, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x20, x20, ge
	ldr q0, [x16, #16]
	eor v0.16b, v0.16b, v25.16b
	smull v16.2d, v26.2s, v0.s[0]
	smull v17.2d, v26.2s, v0.s[2]
	smlal v16.2d, v27.2s, v0.s[1]
	smlal v17.2d, v27.2s, v0.s[3]
	smlal v17.2d, v28.2s, v1.s[3]
	ssra v16.2d, v6.2d, #30
	ssra v17.2d, v7.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	and v0.16b, v0.16b, v29.16b
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16], #16
	ushr v16.2d, v16.2d, #30
	ushr v17.2d, v17.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16]
	mov x7, #(1 << 30)
	add x13, x7, x5
	add x15, x6, x7, lsl #2
	lsl x12, x5, #30
	lsl x14, x6, #28
	asr x13, x13, #31
	asr x15, x15, #33
	msub x12, x13, x11, x12
	msub x14, x15, x11, x14
	mul w12, w12, w9
	mul w14, w14, w9
	sxtw x12, w12
	sxtw x14, w14
	subs x2, x2, #1
	b.ne 1b
	ldp x21, x22, [sp, #16]
	ldp x19, x20, [sp], #32
	ret
"#
    )
}

fn limb30(v: &[u64; W], k: usize) -> i64 {
    let (b, w) = (30 * k, 30 * k / 64);
    let o = b % 64;
    let t = v[w] as u128 | if w + 1 < W { (v[w + 1] as u128) << 64 } else { 0 };
    if k < 17 { ((t >> o) as u64 & 0x3fff_ffff) as i64 } else { (t >> o) as u32 as i32 as i64 }
}
fn limb30n(v: &[u64; W], k: usize, nl: usize) -> i64 {
    let (b, w) = (30 * k, 30 * k / 64);
    let o = b % 64;
    let t = v[w] as u128 | if w + 1 < W { (v[w + 1] as u128) << 64 } else { 0 };
    if k < nl - 1 { ((t >> o) as u64 & 0x3fff_ffff) as i64 } else { (t >> o) as u32 as i32 as i64 }
}
fn neg(x: &[u64; W]) -> [u64; W] {
    let mut z = [0; W];
    let mut c: u128 = 1;
    for i in 0..W { c += !x[i] as u128; z[i] = c as u64; c >>= 64; }
    z
}
fn sub(x: &[u64; W], m: &[u64; W]) -> ([u64; W], u64) {
    let mut t = [0; W];
    let mut br = 0u64;
    for i in 0..W { let d = (x[i] as u128).wrapping_sub(m[i] as u128).wrapping_sub(br as u128); t[i] = d as u64; br = (d >> 64) as u64 & 1; }
    (t, br)
}

/// out = 64-scaled start / x: with start = 64·R² mod m, R²/x mod m (0 for x ≡ 0).
unsafe fn proto_inv(out: *mut u64, x: *const u64, m: *const u64, nw: usize, minv: u64) {
    let (mut mm, mut g) = ([0u64; W], [0u64; W]);
    for i in 0..nw { mm[i] = *m.add(i); g[i] = *x.add(i); }
    let entry = STARTS.iter().find(|e| e.1 == nw && e.2[..nw] == mm[..nw]).unwrap_or_else(|| panic!("bench prototype: unknown modulus {:x?}", &mm[..nw]));
    let mut e = [0u64; W];
    e[..9].copy_from_slice(&entry.3);
    let (t, br) = sub(&g, &mm);
    let keep = br.wrapping_sub(1);
    for i in 0..W { g[i] ^= (g[i] ^ t[i]) & keep; }
    let mut c = 0u64;
    for i in 0..W { let n = e[i] >> 63; e[i] = e[i] << 1 | c; c = n; }
    let f = neg(&mm);
    let mut l = [[VEIL; 2]; 19];
    let mut ml = [0u32; 19];
    for k in 0..18 {
        l[k + 1][0] = (limb30(&f, k) as u32 as u64 | (limb30(&g, k) as u32 as u64) << 32) ^ VEIL;
        l[k + 1][1] = ((limb30(&e, k) as u32 as u64) << 32) ^ VEIL;
        ml[k] = limb30(&mm, k) as u32;
    }
    let mut b = 64 * nw;
    while b > 0 && (mm[(b - 1) / 64] >> ((b - 1) % 64)) & 1 == 0 { b -= 1; }
    let passes = ((129 * b - 110 + 55) / 56 + 59) / 60;
    divide_neon(&mut l, ml.as_ptr(), minv, 2 * passes as i64 + 1, 0);
    let mut d = [0u64; W];
    for k in 0..18 {
        let dk: i64 = if k < 17 { ((l[k + 1][1] ^ VEIL) & 0xffff_ffff) as i64 } else { (l[k + 1][1] ^ VEIL) as u32 as i32 as i64 };
        let (w, o) = (30 * k / 64, 30 * k % 64);
        let add = (dk as i128) << o;
        let ext = if add < 0 { !0u64 } else { 0 };
        let parts = [add as u64, ((add as u128) >> 64) as u64, ext];
        let mut c: u128 = 0;
        for (j, i) in (w..W).enumerate() { c += d[i] as u128 + if j < 3 { parts[j] } else { ext } as u128; d[i] = c as u64; c >>= 64; }
    }
    if (l[1][0] ^ VEIL) & 2 != 0 { d = neg(&d); }
    let mut c: u128 = 0;
    for i in 0..W { let m64 = if i < W - 1 { mm[i] << 6 | if i > 0 { mm[i - 1] >> 58 } else { 0 } } else { 0 }; c += d[i] as u128 + m64 as u128; d[i] = c as u64; c >>= 64; }
    let j = d[0].wrapping_mul(minv) & 127;
    let mut c: u128 = 0;
    for i in 0..W { c += d[i] as u128 + mm[i] as u128 * j as u128; d[i] = c as u64; c >>= 64; }
    for i in 0..W - 1 { d[i] = d[i] >> 7 | d[i + 1] << 57; }
    d[W - 1] >>= 7;
    let (t, br) = sub(&d, &mm);
    let keep = br.wrapping_sub(1);
    for i in 0..nw { *out.add(i) = d[i] ^ ((d[i] ^ t[i]) & keep); }
}

/// out = 64-scaled start / x: with start = 64·R² mod m, R²/x mod m (0 for x ≡ 0).
unsafe fn proto_inv3(out: *mut u64, x: *const u64, m: *const u64, nw: usize, minv: u64) {
    let (mut mm, mut g) = ([0u64; W], [0u64; W]);
    for i in 0..nw { mm[i] = *m.add(i); g[i] = *x.add(i); }
    let entry = STARTS.iter().find(|e| e.1 == nw && e.2[..nw] == mm[..nw]).unwrap_or_else(|| panic!("bench prototype: unknown modulus {:x?}", &mm[..nw]));
    let mut e = [0u64; W];
    e[..9].copy_from_slice(&entry.3);
    let (t, br) = sub(&g, &mm);
    let keep = br.wrapping_sub(1);
    for i in 0..W { g[i] ^= (g[i] ^ t[i]) & keep; }
    let mut c = 0u64;
    for i in 0..W { let n = e[i] >> 63; e[i] = e[i] << 1 | c; c = n; }
    let f = mm;
    let mut b = 64 * nw;
    while b > 0 && (mm[(b - 1) / 64] >> ((b - 1) % 64)) & 1 == 0 { b -= 1; }
    let (nl, groups) = if b <= 384 { (15usize, 34i64) } else { (20, 46) };
    let mut l = [[VEIL; 2]; 21];
    let mut ml = [0u32; 24];
    for k in 0..nl {
        l[k + 1][0] = (limb30n(&f, k, nl) as u32 as u64 | (limb30n(&g, k, nl) as u32 as u64) << 32) ^ VEIL;
        l[k + 1][1] = ((limb30n(&e, k, nl) as u32 as u64) << 32) ^ VEIL;
        ml[k] = limb30n(&mm, k, nl) as u32;
    }
    if nl == 15 { divide3_15(l.as_mut_ptr(), ml.as_ptr(), minv, groups + 1) } else { divide3_20(l.as_mut_ptr(), ml.as_ptr(), minv, groups + 1) }
    let mut d = [0u64; W];
    for k in 0..nl {
        let dk: i64 = if k < nl - 1 { ((l[k + 1][1] ^ VEIL) & 0xffff_ffff) as i64 } else { (l[k + 1][1] ^ VEIL) as u32 as i32 as i64 };
        let (w, o) = (30 * k / 64, 30 * k % 64);
        let add = (dk as i128) << o;
        let ext = if add < 0 { !0u64 } else { 0 };
        let parts = [add as u64, ((add as u128) >> 64) as u64, ext];
        let mut c: u128 = 0;
        for (j, i) in (w..W).enumerate() { c += d[i] as u128 + if j < 3 { parts[j] } else { ext } as u128; d[i] = c as u64; c >>= 64; }
    }
    if (l[1][0] ^ VEIL) & 2 != 0 { d = neg(&d); }
    let mut c: u128 = 0;
    for i in 0..W { let m64 = if i < W - 1 { mm[i] << 6 | if i > 0 { mm[i - 1] >> 58 } else { 0 } } else { 0 }; c += d[i] as u128 + m64 as u128; d[i] = c as u64; c >>= 64; }
    let j = d[0].wrapping_mul(minv) & 127;
    let mut c: u128 = 0;
    for i in 0..W { c += d[i] as u128 + mm[i] as u128 * j as u128; d[i] = c as u64; c >>= 64; }
    for i in 0..W - 1 { d[i] = d[i] >> 7 | d[i + 1] << 57; }
    d[W - 1] >>= 7;
    let (t, br) = sub(&d, &mm);
    let keep = br.wrapping_sub(1);
    for i in 0..nw { *out.add(i) = d[i] ^ ((d[i] ^ t[i]) & keep); }
}

/// `vg_inv6`'s arguments: m at 3816, x at 3864, −1/m mod 2^64 at 3960; the result at 1456.
pub(crate) unsafe extern "C" fn proto_vg6(s: *mut u8) {
    proto_inv3(s.add(1456).cast(), s.add(3864).cast(), s.add(3816).cast(), 6, *s.add(3960).cast::<u64>());
}
/// `vg_inv9`'s: m at 5728, x at 5800, −1/m at 5944; the result at 2152.
pub(crate) unsafe extern "C" fn proto_vg9(s: *mut u8) {
    proto_inv3(s.add(2152).cast(), s.add(5800).cast(), s.add(5728).cast(), 9, *s.add(5944).cast::<u64>());
}
