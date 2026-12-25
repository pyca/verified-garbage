// The functions of `src/internal/vg_inv5.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv5:
	str x19, [x0, #3184]
	ldr x3, [x0, #3192]
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3232]
	ubfx x2, x2, #0, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2848]
	ldr x3, [x0, #3272]
	ubfx x3, x3, #0, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2856]
	ldr x3, [x0, #3192]
	ubfx x3, x3, #30, #30
	ldr x2, [x0, #3232]
	ubfx x2, x2, #30, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2864]
	ldr x3, [x0, #3272]
	ubfx x3, x3, #30, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2872]
	ldr x3, [x0, #3192]
	ldr x4, [x0, #3200]
	extr x3, x4, x3, #60
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3232]
	ldr x4, [x0, #3240]
	extr x2, x4, x2, #60
	ubfx x2, x2, #0, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2880]
	ldr x3, [x0, #3272]
	ldr x4, [x0, #3280]
	extr x3, x4, x3, #60
	ubfx x3, x3, #0, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2888]
	ldr x3, [x0, #3200]
	ubfx x3, x3, #26, #30
	ldr x2, [x0, #3240]
	ubfx x2, x2, #26, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2896]
	ldr x3, [x0, #3280]
	ubfx x3, x3, #26, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2904]
	ldr x3, [x0, #3200]
	ldr x4, [x0, #3208]
	extr x3, x4, x3, #56
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3240]
	ldr x4, [x0, #3248]
	extr x2, x4, x2, #56
	ubfx x2, x2, #0, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2912]
	ldr x3, [x0, #3280]
	ldr x4, [x0, #3288]
	extr x3, x4, x3, #56
	ubfx x3, x3, #0, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2920]
	ldr x3, [x0, #3208]
	ubfx x3, x3, #22, #30
	ldr x2, [x0, #3248]
	ubfx x2, x2, #22, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2928]
	ldr x3, [x0, #3288]
	ubfx x3, x3, #22, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2936]
	ldr x3, [x0, #3208]
	ldr x4, [x0, #3216]
	extr x3, x4, x3, #52
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3248]
	ldr x4, [x0, #3256]
	extr x2, x4, x2, #52
	ubfx x2, x2, #0, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2944]
	ldr x3, [x0, #3288]
	ldr x4, [x0, #3296]
	extr x3, x4, x3, #52
	ubfx x3, x3, #0, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2952]
	ldr x3, [x0, #3216]
	ubfx x3, x3, #18, #30
	ldr x2, [x0, #3256]
	ubfx x2, x2, #18, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2960]
	ldr x3, [x0, #3296]
	ubfx x3, x3, #18, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2968]
	ldr x3, [x0, #3216]
	ldr x4, [x0, #3224]
	extr x3, x4, x3, #48
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3256]
	ldr x4, [x0, #3264]
	extr x2, x4, x2, #48
	ubfx x2, x2, #0, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2976]
	ldr x3, [x0, #3296]
	ldr x4, [x0, #3304]
	extr x3, x4, x3, #48
	ubfx x3, x3, #0, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2984]
	ldr x3, [x0, #3224]
	ubfx x3, x3, #14, #30
	ldr x2, [x0, #3264]
	ubfx x2, x2, #14, #30
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #2992]
	ldr x3, [x0, #3304]
	ubfx x3, x3, #14, #30
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #3000]
	ldr x3, [x0, #3224]
	ubfx x3, x3, #44, #20
	ldr x2, [x0, #3264]
	ubfx x2, x2, #44, #20
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #3008]
	ldr x3, [x0, #3304]
	ubfx x3, x3, #44, #20
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #3016]
	mov x3, xzr
	mov x2, xzr
	orr x3, x3, x2, lsl #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #3024]
	mov x3, xzr
	lsl x3, x3, #32
	eor x3, x3, #0x5555555555555555
	str x3, [x0, #3032]
	ldr x3, [x0, #3192]
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3192]
	ubfx x2, x2, #30, #30
	orr x3, x3, x2, lsl #32
	str x3, [x0, #3040]
	ldr x3, [x0, #3192]
	ldr x4, [x0, #3200]
	extr x3, x4, x3, #60
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3200]
	ubfx x2, x2, #26, #30
	orr x3, x3, x2, lsl #32
	str x3, [x0, #3048]
	ldr x3, [x0, #3200]
	ldr x4, [x0, #3208]
	extr x3, x4, x3, #56
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3208]
	ubfx x2, x2, #22, #30
	orr x3, x3, x2, lsl #32
	str x3, [x0, #3056]
	ldr x3, [x0, #3208]
	ldr x4, [x0, #3216]
	extr x3, x4, x3, #52
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3216]
	ubfx x2, x2, #18, #30
	orr x3, x3, x2, lsl #32
	str x3, [x0, #3064]
	ldr x3, [x0, #3216]
	ldr x4, [x0, #3224]
	extr x3, x4, x3, #48
	ubfx x3, x3, #0, #30
	ldr x2, [x0, #3224]
	ubfx x2, x2, #14, #30
	orr x3, x3, x2, lsl #32
	str x3, [x0, #3072]
	ldr x3, [x0, #3224]
	ubfx x3, x3, #44, #20
	mov x2, xzr
	orr x3, x3, x2, lsl #32
	str x3, [x0, #3080]
	ldr x7, [x0, #3312]
	mov v30.d[0], x7
	movz x2, #30, lsl #0
	movi v25.16b, #85
	movz w7, #65535, lsl #0
	movk w7, #16383, lsl #16
	dup v31.4s, w7
	mov x4, xzr
	movz x12, #16384, lsl #16
	mov x13, xzr
	mov x14, xzr
	mov x15, x12
20:
	ldr x5, [x0, #2848]
	ldr x7, [x0, #2864]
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
	ldr q0, [x0, #2848]
	eor v0.16b, v0.16b, v25.16b
	dup v26.4s, w12
	mov v26.s[1], w14
	dup v27.4s, w13
	mov v27.s[1], w15
	dup v24.4s, v0.s[2]
	mul v28.4s, v26.4s, v24.4s
	dup v24.4s, v0.s[3]
	mla v28.4s, v27.4s, v24.4s
	dup v24.4s, v30.s[0]
	mul v28.4s, v28.4s, v24.4s
	and v28.16b, v28.16b, v31.16b
	movi v16.2d, #0
	movi v17.2d, #0
	mov x5, x10
	lsl x6, x11, #2
	orr x8, x11, #0x2000000000000000
	add x9, x10, x10, lsl #1
	eor x9, x9, #0x2
	mul x7, x10, x9
	neg x7, x7
	add x7, x7, #2
	mul x9, x9, x7
	mul x7, x10, x9
	neg x7, x7
	add x7, x7, #2
	mul x9, x9, x7
	mul x7, x10, x9
	neg x7, x7
	add x7, x7, #2
	mul x9, x9, x7
	movz x16, #2832, lsl #0
	add x16, x0, x16
	movz x17, #3040, lsl #0
	add x17, x0, x17
	tst x6, #0x4
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x1, x4, x4, le
	movz x3, #2, lsl #0
21:
	tst x6, #0x2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x1, x4, x1, ge
	ld1 {v1.16b}, [x17], #16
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
	and v0.16b, v0.16b, v31.16b
	eor v0.16b, v0.16b, v25.16b
	st1 {v0.16b}, [x16], #16
	tst x6, #0x4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x1, x1, ge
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
	and v0.16b, v0.16b, v31.16b
	eor v0.16b, v0.16b, v25.16b
	st1 {v0.16b}, [x16], #16
	tst x6, #0x2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x1, x4, x4, le
	tst x6, #0x4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x1, x4, x1, ge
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
	and v0.16b, v0.16b, v31.16b
	eor v0.16b, v0.16b, v25.16b
	st1 {v0.16b}, [x16], #16
	tst x6, #0x2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x1, x1, ge
	tst x6, #0x4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x1, x4, x4, le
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
	and v0.16b, v0.16b, v31.16b
	eor v0.16b, v0.16b, v25.16b
	st1 {v0.16b}, [x16], #16
	sub x3, x3, #1
	cbnz x3, 21b
	movz x3, #2, lsl #0
22:
	tst x6, #0x2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x1, x4, x1, ge
	tst x6, #0x4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x1, x1, ge
	tst x6, #0x2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x1, x4, x4, le
	tst x6, #0x4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x1, x4, x1, ge
	tst x6, #0x2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x1, x1, ge
	tst x6, #0x4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x1, x4, x4, le
	sub x3, x3, #1
	cbnz x3, 22b
	tst x6, #0x2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x1, x4, x1, ge
	ld1 {v1.16b}, [x17], #16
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
	and v0.16b, v0.16b, v31.16b
	eor v0.16b, v0.16b, v25.16b
	st1 {v0.16b}, [x16], #16
	tst x6, #0x4
	asr x8, x6, #2
	add x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x1, x1, ge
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
	and v0.16b, v0.16b, v31.16b
	eor v0.16b, v0.16b, v25.16b
	st1 {v0.16b}, [x16], #16
	tst x6, #0x2
	sub x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x4, #0, #0, ne
	csel x5, x8, x5, le
	csneg x1, x4, x4, le
	tst x6, #0x4
	asr x8, x6, #2
	sub x7, x8, x5
	csel x6, x7, x8, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinc x1, x4, x1, ge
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
	and v0.16b, v0.16b, v31.16b
	eor v0.16b, v0.16b, v25.16b
	st1 {v0.16b}, [x16], #16
	tst x6, #0x2
	add x7, x6, x5, lsl #1
	asr x8, x6, #1
	csel x6, x7, x6, ne
	ccmp x1, #0, #8, ne
	csel x5, x8, x5, ge
	csinv x4, x1, x1, ge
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
	and v0.16b, v0.16b, v31.16b
	eor v0.16b, v0.16b, v25.16b
	st1 {v0.16b}, [x16], #16
	ushr v16.2d, v16.2d, #30
	ushr v17.2d, v17.2d, #30
	uzp1 v0.4s, v16.4s, v17.4s
	eor v0.16b, v0.16b, v25.16b
	str q0, [x16, #0]
	movz x7, #16384, lsl #16
	add x13, x7, x5
	add x15, x6, x7, lsl #2
	lsl x12, x5, #30
	lsl x14, x6, #28
	asr x13, x13, #31
	asr x15, x15, #33
	mul x7, x13, x11
	sub x12, x12, x7
	mul x7, x15, x11
	sub x14, x14, x7
	mul w12, w12, w9
	mul w14, w14, w9
	lsl x12, x12, #32
	asr x12, x12, #32
	lsl x14, x14, #32
	asr x14, x14, #32
	sub x2, x2, #1
	cbnz x2, 20b
	mov x8, xzr
	ldr x2, [x0, #2856]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #0
	orr x8, x8, x2
	ldr x2, [x0, #2872]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #30
	orr x8, x8, x2
	ldr x2, [x0, #2888]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #60
	orr x8, x8, x2
	mov x9, xzr
	ldr x2, [x0, #2888]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsr x2, x2, #4
	orr x9, x9, x2
	ldr x2, [x0, #2904]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #26
	orr x9, x9, x2
	ldr x2, [x0, #2920]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #56
	orr x9, x9, x2
	mov x10, xzr
	ldr x2, [x0, #2920]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsr x2, x2, #8
	orr x10, x10, x2
	ldr x2, [x0, #2936]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #22
	orr x10, x10, x2
	ldr x2, [x0, #2952]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #52
	orr x10, x10, x2
	mov x11, xzr
	ldr x2, [x0, #2952]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsr x2, x2, #12
	orr x11, x11, x2
	ldr x2, [x0, #2968]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #18
	orr x11, x11, x2
	ldr x2, [x0, #2984]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #48
	orr x11, x11, x2
	mov x12, xzr
	ldr x2, [x0, #2984]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsr x2, x2, #16
	orr x12, x12, x2
	ldr x2, [x0, #3000]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #14
	orr x12, x12, x2
	ldr x2, [x0, #3016]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #44
	orr x12, x12, x2
	mov x13, xzr
	ldr x2, [x0, #3016]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsr x2, x2, #20
	orr x13, x13, x2
	ldr x2, [x0, #3032]
	eor x2, x2, #0x5555555555555555
	mov w2, w2
	lsl x2, x2, #32
	asr x2, x2, #32
	lsl x2, x2, #10
	orr x13, x13, x2
	ldr x3, [x0, #2848]
	eor x3, x3, #0x5555555555555555
	ubfx x3, x3, #1, #1
	neg x3, x3
	str x3, [x0, #2832]
	str x3, [x0, #2840]
	str x3, [x0, #2848]
	str x3, [x0, #2856]
	str x3, [x0, #2864]
	str x3, [x0, #2872]
	mov x14, xzr
	movz x7, #0, lsl #0
	movz x16, #32, lsl #0
	ldr x3, [x0, #3192]
	mul x2, x16, x3
	adds x8, x8, x2
	ldr x3, [x0, #3200]
	mul x2, x16, x3
	adcs x9, x9, x2
	ldr x3, [x0, #3208]
	mul x2, x16, x3
	adcs x10, x10, x2
	ldr x3, [x0, #3216]
	mul x2, x16, x3
	adcs x11, x11, x2
	ldr x3, [x0, #3224]
	mul x2, x16, x3
	adcs x12, x12, x2
	ldr x3, [x0, #3224]
	umulh x2, x16, x3
	adcs x13, x13, x2
	adcs x14, x14, x7
	ldr x3, [x0, #3192]
	umulh x2, x16, x3
	adds x9, x9, x2
	ldr x3, [x0, #3200]
	umulh x2, x16, x3
	adcs x10, x10, x2
	ldr x3, [x0, #3208]
	umulh x2, x16, x3
	adcs x11, x11, x2
	ldr x3, [x0, #3216]
	umulh x2, x16, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	adcs x14, x14, x7
	ldr x16, [x0, #3312]
	mul x16, x16, x8
	ubfx x16, x16, #0, #33
	ldr x3, [x0, #3192]
	mul x2, x16, x3
	adds x8, x8, x2
	ldr x3, [x0, #3200]
	mul x2, x16, x3
	adcs x9, x9, x2
	ldr x3, [x0, #3208]
	mul x2, x16, x3
	adcs x10, x10, x2
	ldr x3, [x0, #3216]
	mul x2, x16, x3
	adcs x11, x11, x2
	ldr x3, [x0, #3224]
	mul x2, x16, x3
	adcs x12, x12, x2
	ldr x3, [x0, #3224]
	umulh x2, x16, x3
	adcs x13, x13, x2
	ldr x3, [x0, #3192]
	umulh x2, x16, x3
	adds x9, x9, x2
	ldr x3, [x0, #3200]
	umulh x2, x16, x3
	adcs x10, x10, x2
	ldr x3, [x0, #3208]
	umulh x2, x16, x3
	adcs x11, x11, x2
	ldr x3, [x0, #3216]
	umulh x2, x16, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	extr x8, x9, x8, #33
	extr x9, x10, x9, #33
	extr x10, x11, x10, #33
	extr x11, x12, x11, #33
	extr x12, x13, x12, #33
	lsr x13, x13, #33
	ldr x16, [x0, #3312]
	mul x16, x16, x8
	ubfx x16, x16, #0, #32
	ldr x3, [x0, #3192]
	mul x2, x16, x3
	adds x8, x8, x2
	ldr x3, [x0, #3200]
	mul x2, x16, x3
	adcs x9, x9, x2
	ldr x3, [x0, #3208]
	mul x2, x16, x3
	adcs x10, x10, x2
	ldr x3, [x0, #3216]
	mul x2, x16, x3
	adcs x11, x11, x2
	ldr x3, [x0, #3224]
	mul x2, x16, x3
	adcs x12, x12, x2
	ldr x3, [x0, #3224]
	umulh x2, x16, x3
	adcs x13, x13, x2
	ldr x3, [x0, #3192]
	umulh x2, x16, x3
	adds x9, x9, x2
	ldr x3, [x0, #3200]
	umulh x2, x16, x3
	adcs x10, x10, x2
	ldr x3, [x0, #3208]
	umulh x2, x16, x3
	adcs x11, x11, x2
	ldr x3, [x0, #3216]
	umulh x2, x16, x3
	adcs x12, x12, x2
	adcs x13, x13, x7
	extr x8, x9, x8, #32
	extr x9, x10, x9, #32
	extr x10, x11, x10, #32
	extr x11, x12, x11, #32
	extr x12, x13, x12, #32
	lsr x13, x13, #32
	ldr x2, [x0, #3192]
	subs x1, x8, x2
	ldr x2, [x0, #3200]
	sbcs x3, x9, x2
	ldr x2, [x0, #3208]
	sbcs x4, x10, x2
	ldr x2, [x0, #3216]
	sbcs x5, x11, x2
	ldr x2, [x0, #3224]
	sbcs x6, x12, x2
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	str x8, [x0, #2944]
	str x9, [x0, #2952]
	str x10, [x0, #2960]
	str x11, [x0, #2968]
	str x12, [x0, #2976]
	movz x12, #0, lsl #0
	str x12, [x0, #2888]
	str x12, [x0, #2896]
	str x12, [x0, #2904]
	str x12, [x0, #2912]
	str x12, [x0, #2920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2888]
	ldr x9, [x0, #2896]
	ldr x10, [x0, #2904]
	ldr x11, [x0, #2912]
	ldr x12, [x0, #2920]
	ldr x2, [x0, #2944]
	subs x8, x8, x2
	ldr x2, [x0, #2952]
	sbcs x9, x9, x2
	ldr x2, [x0, #2960]
	sbcs x10, x10, x2
	ldr x2, [x0, #2968]
	sbcs x11, x11, x2
	ldr x2, [x0, #2976]
	sbcs x12, x12, x2
	sbc x17, x7, x7
	ldr x2, [x0, #3192]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #3200]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #3208]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #3216]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #3224]
	and x2, x2, x17
	adcs x12, x12, x2
	str x8, [x0, #1224]
	str x9, [x0, #1232]
	str x10, [x0, #1240]
	str x11, [x0, #1248]
	str x12, [x0, #1256]
	movz x12, #0, lsl #0
	ldr x3, [x0, #2872]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #2944]
	ldr x2, [x0, #1224]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1224]
	ldr x1, [x0, #2952]
	ldr x2, [x0, #1232]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1232]
	ldr x1, [x0, #2960]
	ldr x2, [x0, #1240]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1240]
	ldr x1, [x0, #2968]
	ldr x2, [x0, #1248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1248]
	ldr x1, [x0, #2976]
	ldr x2, [x0, #1256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1256]
	ldr x19, [x0, #3184]
	ret
	.p2align 6
