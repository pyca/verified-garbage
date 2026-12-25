// Port to GNU syntax of divideNEON, crypto-notes notes/000002-fast-p521-p384/go/invert_arm64.s (MIT/CC0), unchanged in
// substance: 30 half-delta divsteps per group in general registers, beside the NEON update of f, g, d, e (18 limbs of 30 bits)
// by the matrix of the group before.
// void divide_neon(uint64_t l[19][2], const uint32_t m[19], uint64_t inverse, long count, long public)
#ifdef __APPLE__
#define FN(r_x) _##r_x
#else
#define FN(r_x) r_x
#endif
#define limbs x0
#define r_m x1
#define groups x2
#define early x3
#define r_t x4
#define r_x x5
#define r_y x6
#define r_s x7
#define r_half x8
#define r_inv x9
#define r_f0 x10
#define r_g0 x11
#define r_u x12
#define r_v x13
#define r_q x14
#define r_r x15
#define r_at x16
#define r_atm x17
#define r_n x19
#define minus2 x20

.macro STEP
	eor   r_s, r_x, r_t, asr #63
	tst   r_y, #1
	asr   r_half, r_y, #1
	csel  r_s, r_s, xzr, ne
	ccmp  r_t, #0, #0, ne
	sub   r_u, r_t, #1
	sub   r_v, minus2, r_t
	sub   r_y, r_half, r_s
	csel  r_t, r_u, r_v, pl
	csinv r_x, r_x, r_half, pl
.endm
.macro PUT
	orr   v31.16b, v31.16b, v0.16b
	eor   v0.16b, v0.16b, v25.16b
	str   q0, [r_at], #16
.endm
.macro LIMB i, fg, de, lastfg, lastde
	ldr   q0, [r_at, #16]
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
	mul   \to, \a, r_x
	madd  \to, \b, r_y, \to
	ubfx  \to, \to, #30, #30
.endm
.macro NEWTON
	msub  r_s, r_f0, r_inv, r_half
	mul   r_inv, r_inv, r_s
.endm

	.text
	.p2align 6
	.globl FN(divide_neon)
FN(divide_neon):
	stp   x19, x20, [sp, #-16]!
	fmov  d30, x2
	mov   groups, x3
	mov   early, x4
	movi  v25.16b, #0x55
	mov   w7, #0x3fffffff
	dup   v29.4s, w7
	mov   minus2, #-2
	mov   r_t, #-1
	mov   r_u, #(1 << 30)
	mov   r_v, xzr
	mov   r_q, xzr
	mov   r_r, r_u
1:	// group
	ldr   r_x, [limbs, #16]
	ldr   r_s, [limbs, #32]
	eor   r_x, r_x, #0x5555555555555555
	eor   r_s, r_s, #0x5555555555555555
	lsr   r_y, r_x, #32
	lsr   r_half, r_s, #32
	mov   w5, w5
	mov   w7, w7
	orr   r_x, r_x, r_s, lsl #30
	orr   r_y, r_y, r_half, lsl #30
	NEXT  r_u, r_v, r_f0
	NEXT  r_q, r_r, r_g0
	ldr   q0, [limbs, #16]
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
	mov   r_at, limbs
	mov   r_atm, r_m
	lsr   r_x, r_f0, #1
	orr   r_y, r_g0, #(1 << 61)
	add   r_inv, r_f0, r_f0, lsl #1
	eor   r_inv, r_inv, #2
	mov   r_half, #2
	NEWTON
	NEWTON
	NEWTON
	mov   r_n, #6
2:	// five steps and three limbs, six times
	ldr   q1, [r_atm]
	add   r_atm, r_atm, #12
	STEP
	LIMB  0, 2, 3, 6, 7
	STEP
	LIMB  1, 4, 5, 2, 3
	STEP
	LIMB  2, 6, 7, 4, 5
	STEP
	STEP
	sub   r_n, r_n, #1
	cbnz  r_n, 2b
	ushr  v6.2d, v6.2d, #30
	ushr  v7.2d, v7.2d, #30
	uzp1  v0.4s, v6.4s, v7.4s
	PUT
	// the matrix
	mov   r_s, #(1 << 30)
	add   r_v, r_s, r_x, lsl #1
	add   r_r, r_s, r_y
	orr   r_x, r_v, #1
	asr   r_v, r_v, #31
	asr   r_r, r_r, #31
	lsl   r_u, r_x, #30
	lsl   r_q, r_y, #30
	msub  r_u, r_g0, r_v, r_u
	msub  r_q, r_g0, r_r, r_q
	mul   w12, w12, w9
	mul   w14, w14, w9
	sxtw  r_u, w12
	sxtw  r_q, w14
	sub   groups, groups, #1
	cbz   groups, 3f
	cbz   early, 1b
	umov  w7, v31.s[1]
	cbnz  x7, 1b
3:	ldp   x19, x20, [sp], #16
	ret
