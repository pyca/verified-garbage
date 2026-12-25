// bench/ only: vg_inv6 replaced by the hand-written, UNVERIFIED prototype of proto/aarch64 (bench/p384-inv-aarch64).
//! The internal function `vg_inv6` for `aarch64`, whose text is in
//! `assembly/internal/vg_inv6.s`.
#![allow(dead_code)]

/// An internal function of the verified functions of this crate (`VG.Rust.Internal`): code that they call, which is not itself an artifact. It has no contract of its own: the proof of each function that calls it covers its code, which the model runs for the call (`Code.call`), and the emitter checks that every call of it is of this code.
///
/// # Safety
///
/// * Only the verified functions of this crate may call it, as their code does: it is not visible outside the crate.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_inv6() {
    core::arch::naked_asm!(
        r"	stp x29, x30, [sp, #-16]!
	str x0, [sp, #-16]!
	bl 6f
	ldr x0, [sp], #16
	ldp x29, x30, [sp], #16
	ret
6:
	stp	x29, x30, [sp, #-80]!
	sub	x9, sp, #560
	stp	x28, x25, [sp, #16]
	mov	x29, sp
	stp	x24, x23, [sp, #32]
	stp	x22, x21, [sp, #48]
	stp	x20, x19, [sp, #64]
	and	sp, x9, #0xffffffffffffffc0
	ldr	x8, [x0, #3832]
	ldr	x9, [x0, #3840]
	mov	x1, sp
	ldr	x10, [x0, #3848]
	ldr	x20, [x0, #3960]
	mov	x19, x0
	stp	x8, x9, [sp, #16]
	ldr	x8, [x0, #3856]
	ldr	x9, [x0, #3816]
	str	xzr, [sp, #128]
	stp	x10, x8, [sp, #32]
	ldr	x8, [x0, #3824]
	ldr	x10, [x0, #3888]
	stp	xzr, xzr, [sp, #136]
	stp	x9, x8, [sp]
	ldr	x8, [x0, #3896]
	ldr	x9, [x0, #3880]
	stp	xzr, xzr, [sp, #152]
	stp	x10, x8, [sp, #88]
	ldr	x8, [x0, #3872]
	stp	xzr, xzr, [sp, #168]
	stp	x8, x9, [sp, #72]
	ldr	x8, [x0, #3920]
	ldr	x9, [x0, #3928]
	str	xzr, [sp, #48]
	stp	x8, x9, [sp, #200]
	ldr	x8, [x0, #3936]
	ldr	x9, [x0, #3944]
	stp	x8, x9, [sp, #216]
	ldr	x8, [x0, #3952]
	ldr	x9, [x0, #3912]
	stp	x8, xzr, [sp, #232]
	ldr	x8, [x0, #3904]
	str	x9, [sp, #192]
	ldr	x9, [x0, #3864]
	stp	x8, xzr, [sp, #104]
	str	x9, [sp, #64]
	bl	5f
	ldr	x9, [x0]
	ldp	x10, x11, [x0, #128]
	ldr	x8, [x19, #3816]
	sbfx	x3, x9, #1, #1
	lsl	x9, x9, #62
	eor	x10, x10, x3
	adds	x13, x10, x9, lsr #63
	ldp	x12, x10, [x0, #144]
	eor	x9, x11, x3
	adcs	x11, x9, xzr
	eor	x9, x12, x3
	ldp	x12, x14, [x0, #160]
	adcs	x15, x9, xzr
	eor	x9, x10, x3
	ldr	x10, [x19, #3824]
	adcs	x16, x9, xzr
	eor	x9, x12, x3
	extr	x12, x10, x8, #58
	adcs	x4, x9, xzr
	eor	x9, x14, x3
	adcs	x5, x9, xzr
	mrs	x6, NZCV
	ldr	x9, [x19, #3832]
	ldr	x17, [x19, #3840]
	adds	x14, x13, x8, lsl #6
	ldr	x1, [x19, #3848]
	ldr	x0, [x0, #176]
	adcs	x12, x12, xzr
	extr	x13, x9, x10, #58
	cset	w2, hs
	adds	x11, x12, x11
	eor	x0, x0, x3
	adcs	x12, x13, x2
	extr	x13, x17, x9, #58
	ldr	x2, [x19, #3856]
	cset	w7, hs
	adds	x12, x12, x15
	extr	x15, x1, x17, #58
	adcs	x13, x13, x7
	mov	w3, #6
	cset	w7, hs
	adds	x13, x13, x16
	extr	x16, x2, x1, #58
	adcs	x15, x15, x7
	cset	w7, hs
	adds	x15, x15, x4
	lsr	x4, x2, #58
	adcs	x16, x16, x7
	cset	w7, hs
	adds	x16, x16, x5
	adc	x4, x4, x7
	msr	NZCV, x6
	adc	x0, x4, x0
	mov	w4, #58
3:
	lsl	x5, x9, x3
	lsr	x6, x10, x4
	lsl	x7, x17, x3
	lsr	x21, x9, x4
	lsl	x23, x2, x3
	lsr	x24, x1, x4
	orr	x5, x6, x5
	lsl	x22, x10, x3
	lsr	x25, x8, x4
	orr	x6, x21, x7
	lsl	x7, x1, x3
	lsr	x21, x17, x4
	orr	x23, x24, x23
	lsl	x24, x8, x3
	cmp	x4, #64
	orr	x7, x21, x7
	lsr	x21, x2, x4
	orr	x25, x25, x22
	csel	x23, x2, x23, eq
	csel	x6, x17, x6, eq
	csel	x22, x22, x25, eq
	csel	x5, x9, x5, eq
	csel	x7, x1, x7, eq
	csel	x21, xzr, x21, eq
	subs	x24, x14, x24
	add	x4, x4, #1
	sub	x3, x3, #1
	ngc	x25, xzr
	and	x25, x25, #0x1
	adds	x22, x25, x22
	cset	w25, hs
	subs	x22, x11, x22
	ngc	x25, x25
	and	x25, x25, #0x1
	adds	x5, x25, x5
	cset	w25, hs
	subs	x5, x12, x5
	ngc	x25, x25
	and	x25, x25, #0x1
	adds	x6, x25, x6
	cset	w25, hs
	subs	x6, x13, x6
	ngc	x25, x25
	and	x25, x25, #0x1
	adds	x7, x25, x7
	cset	w25, hs
	subs	x7, x15, x7
	ngc	x25, x25
	and	x25, x25, #0x1
	adds	x23, x25, x23
	cset	w25, hs
	subs	x23, x16, x23
	ngc	x25, x25
	and	x25, x25, #0x1
	adds	x21, x25, x21
	cset	w25, hs
	subs	x21, x0, x21
	ngc	x25, x25
	tst	x25, #0x1
	csel	x14, x24, x14, eq
	csel	x11, x22, x11, eq
	csel	x12, x5, x12, eq
	csel	x13, x6, x13, eq
	csel	x15, x7, x15, eq
	csel	x16, x23, x16, eq
	csel	x0, x21, x0, eq
	cmp	x4, #65
	b.ne	3b
	subs	x3, x14, x8
	ngc	x4, xzr
	and	x4, x4, #0x1
	adds	x4, x4, x10
	cset	w5, hs
	subs	x4, x11, x4
	ngc	x5, x5
	and	x5, x5, #0x1
	adds	x5, x5, x9
	cset	w6, hs
	subs	x5, x12, x5
	ngc	x6, x6
	and	x6, x6, #0x1
	adds	x17, x6, x17
	cset	w6, hs
	subs	x7, x13, x17
	ngc	x17, x6
	and	x17, x17, #0x1
	adds	x17, x17, x1
	cset	w1, hs
	subs	x6, x15, x17
	ngc	x17, x1
	and	x17, x17, #0x1
	adds	x17, x17, x2
	cset	w1, hs
	subs	x2, x16, x17
	ngc	x17, x1
	asr	x1, x17, #63
	cmn	x17, x0
	cinc	x17, x1, hs
	tst	x17, #0x1
	csel	x14, x3, x14, eq
	csel	x11, x4, x11, eq
	csel	x12, x5, x12, eq
	mul	x17, x14, x20
	csel	x13, x7, x13, eq
	csel	x5, x6, x15, eq
	csel	x16, x2, x16, eq
	mul	x1, x8, x17
	umulh	x0, x8, x17
	ldr	x8, [x19, #3840]
	umulh	x3, x10, x17
	cmn	x1, x14
	mul	x10, x10, x17
	cinc	x14, x0, hs
	mul	x4, x9, x17
	adds	x11, x14, x11
	cset	w15, hs
	umulh	x20, x9, x17
	ldr	x9, [x19, #3848]
	adds	x14, x11, x10
	mul	x0, x8, x17
	adc	x10, x15, x3
	adds	x10, x10, x12
	umulh	x1, x8, x17
	cset	w12, hs
	adds	x15, x10, x4
	adc	x12, x12, x20
	ldr	x10, [x19, #3856]
	mul	x2, x9, x17
	adds	x12, x12, x13
	cset	w3, hs
	adds	x0, x12, x0
	umulh	x11, x9, x17
	adc	x12, x3, x1
	mul	x13, x10, x17
	adds	x12, x12, x5
	cset	w1, hs
	adds	x3, x12, x2
	umulh	x17, x10, x17
	adc	x12, x1, x11
	ldr	x11, [x19, #3816]
	adds	x12, x12, x16
	cset	w16, hs
	adds	x4, x12, x13
	ldr	x12, [x19, #3824]
	adc	x5, x16, x17
	subs	x16, x14, x11
	ngc	x13, xzr
	and	x13, x13, #0x1
	adds	x13, x13, x12
	cset	w17, hs
	subs	x2, x15, x13
	ldr	x13, [x19, #3832]
	ngc	x17, x17
	and	x17, x17, #0x1
	adds	x17, x17, x13
	cset	w1, hs
	subs	x17, x0, x17
	ngc	x1, x1
	and	x1, x1, #0x1
	adds	x1, x1, x8
	cset	w6, hs
	subs	x7, x3, x1
	ngc	x1, x6
	and	x1, x1, #0x1
	adds	x1, x1, x9
	cset	w6, hs
	subs	x20, x4, x1
	ngc	x1, x6
	and	x1, x1, #0x1
	adds	x1, x1, x10
	cset	w6, hs
	subs	x21, x5, x1
	ngc	x1, x6
	tst	x1, #0x1
	csel	x1, x16, x14, eq
	csel	x2, x2, x15, eq
	csel	x0, x17, x0, eq
	csel	x17, x7, x3, eq
	csel	x16, x20, x4, eq
	csel	x15, x21, x5, eq
	mov	w14, #11
4:
	sbfx	x3, x1, #0, #1
	and	x4, x3, x11
	adds	x1, x1, x4
	and	x4, x3, x12
	adcs	x2, x2, xzr
	cset	w5, hs
	adds	x2, x2, x4
	and	x4, x3, x13
	adcs	x0, x0, x5
	extr	x1, x2, x1, #1
	cset	w5, hs
	adds	x0, x0, x4
	and	x4, x3, x8
	adcs	x17, x17, x5
	extr	x2, x0, x2, #1
	cset	w5, hs
	adds	x17, x17, x4
	and	x4, x3, x9
	adcs	x16, x16, x5
	and	x3, x3, x10
	extr	x0, x17, x0, #1
	cset	w5, hs
	adds	x16, x16, x4
	adcs	x15, x15, x5
	extr	x17, x16, x17, #1
	cset	w4, hs
	adds	x15, x15, x3
	cinc	x3, x4, hs
	extr	x16, x15, x16, #1
	subs	w14, w14, #1
	extr	x15, x3, x15, #1
	b.ne	4b
	str	x1, [x19, #1456]
	str	x2, [x19, #1464]
	str	x0, [x19, #1472]
	str	x17, [x19, #1480]
	str	x16, [x19, #1488]
	str	x15, [x19, #1496]
	mov	sp, x29
	ldp	x20, x19, [sp, #64]
	ldp	x22, x21, [sp, #48]
	ldp	x24, x23, [sp, #32]
	ldp	x28, x25, [sp, #16]
	ldp	x29, x30, [sp], #80
	ret
5:
	sub sp, sp, #480
	stp x19, x20, [sp, #0]
	stp x21, x22, [sp, #16]
	stp x23, x24, [sp, #32]
	stp x25, x26, [sp, #48]
	stp x27, x28, [sp, #64]
	stp x29, x30, [sp, #80]
	mov x9, x1
	add x10, x1, #256
	mov x3, #0
	mov x13, #0x10000000000000
	mov x14, #0x8000000000000
	mov x15, x14
	mov x16, x13
	mov x11, #18
	str x11, [sp, #472]
1:
	ldp x20, x21, [x9, #0]
	ldp x22, x23, [x9, #64]
	mul x11, x13, x20
	mul x12, x14, x22
	umulh x17, x13, x20
	umulh x19, x14, x22
	madd x17, x13, x21, x17
	madd x19, x14, x23, x19
	adds x11, x11, x12
	adc x17, x17, x19
	extr x24, x17, x11, #51
	sub x24, x24, x20
	sub x24, x24, x22
	mul x26, x15, x20
	mul x27, x16, x22
	umulh x28, x15, x20
	umulh x30, x16, x22
	madd x28, x15, x21, x28
	madd x30, x16, x23, x30
	adds x26, x26, x27
	adc x28, x28, x30
	extr x25, x28, x26, #51
	sub x25, x25, x20
	sub x25, x25, x22
	and x26, x24, #0x3ffffff
	and x27, x25, #0x3ffffff
	lsl x1, x26, #6
	lsl x2, x27, #7
	orr x2, x2, #0x1000000000000000
	add x28, x26, x26, lsl #1
	eor x28, x28, #2
	mov x11, #2
	msub x30, x26, x28, x11
	mul x28, x28, x30
	msub x30, x26, x28, x11
	mul x28, x28, x30
	msub x30, x26, x28, x11
	mul x28, x28, x30
	lsr x24, x24, #26
	lsr x25, x25, #26
	mul x12, x27, x28
	msub x12, x12, x24, x25
	and x12, x12, #0x1ffffff
	str x27, [sp, #448]
	str x28, [sp, #456]
	str x12, [sp, #464]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x17, [x9, #0]
	ldr x19, [x9, #64]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x11, x21, x23
	str x20, [sp, #96]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	adds x24, x24, x26
	adc x12, x25, x27
	str x24, [sp, #152]
	ldr x17, [x9, #8]
	ldr x19, [x9, #72]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	str x20, [sp, #104]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #160]
	ldr x17, [x9, #16]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x19, [x9, #80]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	str x20, [sp, #112]
	mul x24, x15, x17
	umulh x25, x15, x17
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #168]
	ldr x17, [x9, #24]
	ldr x19, [x9, #88]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	str x20, [sp, #120]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #176]
	ldr x17, [x9, #32]
	ldr x19, [x9, #96]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	str x20, [sp, #128]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #184]
	ldr x17, [x9, #40]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x19, [x9, #104]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	str x20, [sp, #136]
	mul x24, x15, x17
	umulh x25, x15, x17
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #192]
	ldr x17, [x9, #48]
	ldr x19, [x9, #112]
	and x20, x13, x17
	and x22, x14, x19
	sub x20, x11, x20
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	sub x20, x20, x22
	str x20, [sp, #144]
	and x24, x15, x17
	and x26, x16, x19
	sub x24, x12, x24
	sub x24, x24, x26
	str x24, [sp, #200]
	ldr x17, [x9, #128]
	ldr x19, [x9, #192]
	ldr x20, [x0, #3816]
	ldr x27, [x0, #3960]
	mul x21, x13, x17
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	mul x23, x14, x19
	add x28, x21, x23
	mul x28, x28, x27
	and x28, x28, #0x7ffffffffffff
	umulh x22, x13, x17
	umulh x24, x14, x19
	adds x21, x21, x23
	adc x22, x22, x24
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x25
	adc x11, x22, x26
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	str x21, [sp, #208]
	mul x21, x15, x17
	mul x23, x16, x19
	add x30, x21, x23
	mul x30, x30, x27
	and x30, x30, #0x7ffffffffffff
	umulh x22, x15, x17
	umulh x24, x16, x19
	adds x21, x21, x23
	adc x22, x22, x24
	mul x25, x30, x20
	umulh x26, x30, x20
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	adds x21, x21, x25
	adc x12, x22, x26
	str x21, [sp, #264]
	ldr x17, [x9, #136]
	ldr x19, [x9, #200]
	ldr x20, [x0, #3824]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #216]
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #272]
	ldr x17, [x9, #144]
	ldr x19, [x9, #208]
	ldr x20, [x0, #3832]
	mul x21, x13, x17
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #224]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	str x21, [sp, #280]
	ldr x17, [x9, #152]
	ldr x19, [x9, #216]
	ldr x20, [x0, #3840]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #232]
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #288]
	ldr x17, [x9, #160]
	ldr x19, [x9, #224]
	ldr x20, [x0, #3848]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #240]
	mul x21, x15, x17
	umulh x22, x15, x17
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #296]
	ldr x17, [x9, #168]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x19, [x9, #232]
	ldr x20, [x0, #3856]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #248]
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #304]
	ldr x17, [x9, #176]
	ldr x19, [x9, #240]
	madd x21, x13, x17, x11
	madd x21, x14, x19, x21
	str x21, [sp, #256]
	madd x21, x15, x17, x12
	madd x21, x16, x19, x21
	str x21, [sp, #312]
	ldr x20, [sp, #448]
	ldr x21, [sp, #456]
	ldr x22, [sp, #464]
	asr x23, x1, #6
	asr x24, x2, #7
	mov x27, #0x4000000
	add x14, x23, x27
	add x16, x24, x27
	asr x14, x14, #27
	asr x16, x16, #27
	sub x25, x23, x14, lsl #27
	sub x26, x24, x16, lsl #27
	madd x27, x14, x22, x25
	madd x28, x16, x22, x26
	and x27, x27, #0x1ffffff
	and x17, x28, #0x1ffffff
	lsl x1, x27, #6
	lsl x2, x17, #7
	orr x2, x2, #0x1000000000000000
	lsl x23, x25, #26
	msub x23, x14, x20, x23
	mul x23, x23, x21
	sxtw x13, w23
	lsl x24, x26, #26
	msub x24, x16, x20, x24
	mul x24, x24, x21
	sxtw x15, w24
	add x19, x27, x27, lsl #1
	eor x19, x19, #2
	mov x26, #2
	msub x25, x27, x19, x26
	mul x19, x19, x25
	msub x25, x27, x19, x26
	mul x19, x19, x25
	msub x25, x27, x19, x26
	mul x19, x19, x25
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x20, [x9, #0]
	ldr x21, [x9, #64]
	adds x20, x20, x21
	str x20, [sp, #320]
	ldr x22, [x9, #8]
	ldr x23, [x9, #72]
	adcs x22, x22, x23
	str x22, [sp, #328]
	ldr x20, [x9, #16]
	ldr x21, [x9, #80]
	adcs x20, x20, x21
	str x20, [sp, #336]
	ldr x22, [x9, #24]
	ldr x23, [x9, #88]
	adcs x22, x22, x23
	str x22, [sp, #344]
	ldr x20, [x9, #32]
	ldr x21, [x9, #96]
	adcs x20, x20, x21
	str x20, [sp, #352]
	ldr x22, [x9, #40]
	ldr x23, [x9, #104]
	adcs x22, x22, x23
	str x22, [sp, #360]
	ldr x20, [x9, #48]
	ldr x21, [x9, #112]
	adcs x20, x20, x21
	str x20, [sp, #368]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x20, [x9, #128]
	ldr x21, [x9, #192]
	adds x20, x20, x21
	str x20, [sp, #384]
	ldr x22, [x9, #136]
	ldr x23, [x9, #200]
	adcs x22, x22, x23
	str x22, [sp, #392]
	ldr x20, [x9, #144]
	ldr x21, [x9, #208]
	adcs x20, x20, x21
	str x20, [sp, #400]
	ldr x22, [x9, #152]
	ldr x23, [x9, #216]
	adcs x22, x22, x23
	str x22, [sp, #408]
	ldr x20, [x9, #160]
	ldr x21, [x9, #224]
	adcs x20, x20, x21
	str x20, [sp, #416]
	ldr x22, [x9, #168]
	ldr x23, [x9, #232]
	adcs x22, x22, x23
	str x22, [sp, #424]
	ldr x20, [x9, #176]
	ldr x21, [x9, #240]
	adcs x20, x20, x21
	str x20, [sp, #432]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x24, [sp, #96]
	ldr x25, [sp, #104]
	extr x26, x25, x24, #51
	ldr x27, [sp, #320]
	subs x26, x26, x27
	str x26, [x10, #0]
	ldr x24, [sp, #112]
	extr x28, x24, x25, #51
	ldr x30, [sp, #328]
	sbcs x28, x28, x30
	str x28, [x10, #8]
	ldr x25, [sp, #120]
	extr x26, x25, x24, #51
	ldr x27, [sp, #336]
	sbcs x26, x26, x27
	str x26, [x10, #16]
	ldr x24, [sp, #128]
	extr x28, x24, x25, #51
	ldr x30, [sp, #344]
	sbcs x28, x28, x30
	str x28, [x10, #24]
	ldr x25, [sp, #136]
	extr x26, x25, x24, #51
	ldr x27, [sp, #352]
	sbcs x26, x26, x27
	str x26, [x10, #32]
	ldr x24, [sp, #144]
	extr x28, x24, x25, #51
	ldr x30, [sp, #360]
	sbcs x28, x28, x30
	str x28, [x10, #40]
	asr x26, x24, #51
	ldr x27, [sp, #368]
	sbcs x26, x26, x27
	str x26, [x10, #48]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x24, [sp, #152]
	ldr x25, [sp, #160]
	extr x26, x25, x24, #51
	ldr x27, [sp, #320]
	subs x26, x26, x27
	str x26, [x10, #64]
	ldr x24, [sp, #168]
	extr x28, x24, x25, #51
	ldr x30, [sp, #328]
	sbcs x28, x28, x30
	str x28, [x10, #72]
	ldr x25, [sp, #176]
	extr x26, x25, x24, #51
	ldr x27, [sp, #336]
	sbcs x26, x26, x27
	str x26, [x10, #80]
	ldr x24, [sp, #184]
	extr x28, x24, x25, #51
	ldr x30, [sp, #344]
	sbcs x28, x28, x30
	str x28, [x10, #88]
	ldr x25, [sp, #192]
	extr x26, x25, x24, #51
	ldr x27, [sp, #352]
	sbcs x26, x26, x27
	str x26, [x10, #96]
	ldr x24, [sp, #200]
	extr x28, x24, x25, #51
	ldr x30, [sp, #360]
	sbcs x28, x28, x30
	str x28, [x10, #104]
	asr x26, x24, #51
	ldr x27, [sp, #368]
	sbcs x26, x26, x27
	str x26, [x10, #112]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x24, [sp, #208]
	ldr x25, [sp, #216]
	extr x26, x25, x24, #51
	ldr x27, [sp, #384]
	subs x26, x26, x27
	str x26, [x10, #128]
	ldr x24, [sp, #224]
	extr x28, x24, x25, #51
	ldr x30, [sp, #392]
	sbcs x28, x28, x30
	str x28, [x10, #136]
	ldr x25, [sp, #232]
	extr x26, x25, x24, #51
	ldr x27, [sp, #400]
	sbcs x26, x26, x27
	str x26, [x10, #144]
	ldr x24, [sp, #240]
	extr x28, x24, x25, #51
	ldr x30, [sp, #408]
	sbcs x28, x28, x30
	str x28, [x10, #152]
	ldr x25, [sp, #248]
	extr x26, x25, x24, #51
	ldr x27, [sp, #416]
	sbcs x26, x26, x27
	str x26, [x10, #160]
	ldr x24, [sp, #256]
	extr x28, x24, x25, #51
	ldr x30, [sp, #424]
	sbcs x28, x28, x30
	str x28, [x10, #168]
	asr x26, x24, #51
	ldr x27, [sp, #432]
	sbcs x26, x26, x27
	str x26, [x10, #176]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	ldr x24, [sp, #264]
	ldr x25, [sp, #272]
	extr x26, x25, x24, #51
	ldr x27, [sp, #384]
	subs x26, x26, x27
	str x26, [x10, #192]
	ldr x24, [sp, #280]
	extr x28, x24, x25, #51
	ldr x30, [sp, #392]
	sbcs x28, x28, x30
	str x28, [x10, #200]
	ldr x25, [sp, #288]
	extr x26, x25, x24, #51
	ldr x27, [sp, #400]
	sbcs x26, x26, x27
	str x26, [x10, #208]
	ldr x24, [sp, #296]
	extr x28, x24, x25, #51
	ldr x30, [sp, #408]
	sbcs x28, x28, x30
	str x28, [x10, #216]
	ldr x25, [sp, #304]
	extr x26, x25, x24, #51
	ldr x27, [sp, #416]
	sbcs x26, x26, x27
	str x26, [x10, #224]
	ldr x24, [sp, #312]
	extr x28, x24, x25, #51
	ldr x30, [sp, #424]
	sbcs x28, x28, x30
	str x28, [x10, #232]
	asr x26, x24, #51
	ldr x27, [sp, #432]
	sbcs x26, x26, x27
	str x26, [x10, #240]
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	tst x2, #128
	asr x4, x2, #1
	eor x5, x1, x3, asr #63
	asr x6, x3, #63
	csel x7, x5, x6, ne
	ccmp x3, #0, #8, ne
	sub x2, x4, x7
	csel x1, x4, x1, ge
	add x8, x3, #1
	csneg x3, x8, x3, lt
	asr x20, x1, #6
	asr x21, x2, #7
	mov x26, #0x8000000
	add x24, x20, x26
	add x25, x21, x26
	asr x24, x24, #28
	asr x25, x25, #28
	sub x22, x20, x24, lsl #28
	sub x23, x21, x25, lsl #28
	lsl x11, x22, #25
	msub x11, x24, x17, x11
	mul x11, x11, x19
	sxtw x26, w11
	lsl x12, x23, #25
	msub x12, x25, x17, x12
	mul x12, x12, x19
	sxtw x27, w12
	mov x28, #0x8000000000000
	madd x20, x26, x13, x28
	madd x20, x24, x15, x20
	madd x21, x26, x14, x28
	madd x21, x24, x16, x21
	madd x22, x27, x13, x28
	madd x22, x25, x15, x22
	madd x23, x27, x14, x28
	madd x23, x25, x16, x23
	mov x13, x20
	mov x14, x21
	mov x15, x22
	mov x16, x23
	mov x11, x9
	mov x9, x10
	mov x10, x11
	ldr x11, [sp, #472]
	subs x11, x11, #1
	str x11, [sp, #472]
	b.ne 1b
	ldr x17, [x9, #0]
	ldr x19, [x9, #64]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x11, x21, x23
	str x20, [sp, #96]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x12, x25, x27
	str x24, [sp, #152]
	ldr x17, [x9, #8]
	ldr x19, [x9, #72]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	str x20, [sp, #104]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #160]
	ldr x17, [x9, #16]
	ldr x19, [x9, #80]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	str x20, [sp, #112]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #168]
	ldr x17, [x9, #24]
	ldr x19, [x9, #88]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	str x20, [sp, #120]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #176]
	ldr x17, [x9, #32]
	ldr x19, [x9, #96]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	str x20, [sp, #128]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #184]
	ldr x17, [x9, #40]
	ldr x19, [x9, #104]
	mul x20, x13, x17
	umulh x21, x13, x17
	mul x22, x14, x19
	umulh x23, x14, x19
	adds x20, x20, x22
	adc x21, x21, x23
	adds x20, x20, x11
	adc x11, x21, xzr
	str x20, [sp, #136]
	mul x24, x15, x17
	umulh x25, x15, x17
	mul x26, x16, x19
	umulh x27, x16, x19
	adds x24, x24, x26
	adc x25, x25, x27
	adds x24, x24, x12
	adc x12, x25, xzr
	str x24, [sp, #192]
	ldr x17, [x9, #48]
	ldr x19, [x9, #112]
	and x20, x13, x17
	and x22, x14, x19
	sub x20, x11, x20
	sub x20, x20, x22
	str x20, [sp, #144]
	and x24, x15, x17
	and x26, x16, x19
	sub x24, x12, x24
	sub x24, x24, x26
	str x24, [sp, #200]
	ldr x17, [x9, #128]
	ldr x19, [x9, #192]
	ldr x20, [x0, #3816]
	ldr x27, [x0, #3960]
	mul x21, x13, x17
	mul x23, x14, x19
	add x28, x21, x23
	mul x28, x28, x27
	and x28, x28, #0x7ffffffffffff
	umulh x22, x13, x17
	umulh x24, x14, x19
	adds x21, x21, x23
	adc x22, x22, x24
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x25
	adc x11, x22, x26
	str x21, [sp, #208]
	mul x21, x15, x17
	mul x23, x16, x19
	add x30, x21, x23
	mul x30, x30, x27
	and x30, x30, #0x7ffffffffffff
	umulh x22, x15, x17
	umulh x24, x16, x19
	adds x21, x21, x23
	adc x22, x22, x24
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x25
	adc x12, x22, x26
	str x21, [sp, #264]
	ldr x17, [x9, #136]
	ldr x19, [x9, #200]
	ldr x20, [x0, #3824]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #216]
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #272]
	ldr x17, [x9, #144]
	ldr x19, [x9, #208]
	ldr x20, [x0, #3832]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #224]
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #280]
	ldr x17, [x9, #152]
	ldr x19, [x9, #216]
	ldr x20, [x0, #3840]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #232]
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #288]
	ldr x17, [x9, #160]
	ldr x19, [x9, #224]
	ldr x20, [x0, #3848]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #240]
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #296]
	ldr x17, [x9, #168]
	ldr x19, [x9, #232]
	ldr x20, [x0, #3856]
	mul x21, x13, x17
	umulh x22, x13, x17
	mul x23, x14, x19
	umulh x24, x14, x19
	mul x25, x28, x20
	umulh x26, x28, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x11
	adc x11, x22, xzr
	str x21, [sp, #248]
	mul x21, x15, x17
	umulh x22, x15, x17
	mul x23, x16, x19
	umulh x24, x16, x19
	mul x25, x30, x20
	umulh x26, x30, x20
	adds x21, x21, x23
	adc x22, x22, x24
	adds x21, x21, x25
	adc x22, x22, x26
	adds x21, x21, x12
	adc x12, x22, xzr
	str x21, [sp, #304]
	ldr x17, [x9, #176]
	ldr x19, [x9, #240]
	madd x21, x13, x17, x11
	madd x21, x14, x19, x21
	str x21, [sp, #256]
	madd x21, x15, x17, x12
	madd x21, x16, x19, x21
	str x21, [sp, #312]
	ldr x20, [x9, #0]
	ldr x21, [x9, #64]
	adds x20, x20, x21
	str x20, [sp, #320]
	ldr x22, [x9, #8]
	ldr x23, [x9, #72]
	adcs x22, x22, x23
	str x22, [sp, #328]
	ldr x20, [x9, #16]
	ldr x21, [x9, #80]
	adcs x20, x20, x21
	str x20, [sp, #336]
	ldr x22, [x9, #24]
	ldr x23, [x9, #88]
	adcs x22, x22, x23
	str x22, [sp, #344]
	ldr x20, [x9, #32]
	ldr x21, [x9, #96]
	adcs x20, x20, x21
	str x20, [sp, #352]
	ldr x22, [x9, #40]
	ldr x23, [x9, #104]
	adcs x22, x22, x23
	str x22, [sp, #360]
	ldr x20, [x9, #48]
	ldr x21, [x9, #112]
	adcs x20, x20, x21
	str x20, [sp, #368]
	ldr x20, [x9, #128]
	ldr x21, [x9, #192]
	adds x20, x20, x21
	str x20, [sp, #384]
	ldr x22, [x9, #136]
	ldr x23, [x9, #200]
	adcs x22, x22, x23
	str x22, [sp, #392]
	ldr x20, [x9, #144]
	ldr x21, [x9, #208]
	adcs x20, x20, x21
	str x20, [sp, #400]
	ldr x22, [x9, #152]
	ldr x23, [x9, #216]
	adcs x22, x22, x23
	str x22, [sp, #408]
	ldr x20, [x9, #160]
	ldr x21, [x9, #224]
	adcs x20, x20, x21
	str x20, [sp, #416]
	ldr x22, [x9, #168]
	ldr x23, [x9, #232]
	adcs x22, x22, x23
	str x22, [sp, #424]
	ldr x20, [x9, #176]
	ldr x21, [x9, #240]
	adcs x20, x20, x21
	str x20, [sp, #432]
	ldr x24, [sp, #96]
	ldr x25, [sp, #104]
	extr x26, x25, x24, #51
	ldr x27, [sp, #320]
	subs x26, x26, x27
	str x26, [x10, #0]
	ldr x24, [sp, #112]
	extr x28, x24, x25, #51
	ldr x30, [sp, #328]
	sbcs x28, x28, x30
	str x28, [x10, #8]
	ldr x25, [sp, #120]
	extr x26, x25, x24, #51
	ldr x27, [sp, #336]
	sbcs x26, x26, x27
	str x26, [x10, #16]
	ldr x24, [sp, #128]
	extr x28, x24, x25, #51
	ldr x30, [sp, #344]
	sbcs x28, x28, x30
	str x28, [x10, #24]
	ldr x25, [sp, #136]
	extr x26, x25, x24, #51
	ldr x27, [sp, #352]
	sbcs x26, x26, x27
	str x26, [x10, #32]
	ldr x24, [sp, #144]
	extr x28, x24, x25, #51
	ldr x30, [sp, #360]
	sbcs x28, x28, x30
	str x28, [x10, #40]
	asr x26, x24, #51
	ldr x27, [sp, #368]
	sbcs x26, x26, x27
	str x26, [x10, #48]
	ldr x24, [sp, #152]
	ldr x25, [sp, #160]
	extr x26, x25, x24, #51
	ldr x27, [sp, #320]
	subs x26, x26, x27
	str x26, [x10, #64]
	ldr x24, [sp, #168]
	extr x28, x24, x25, #51
	ldr x30, [sp, #328]
	sbcs x28, x28, x30
	str x28, [x10, #72]
	ldr x25, [sp, #176]
	extr x26, x25, x24, #51
	ldr x27, [sp, #336]
	sbcs x26, x26, x27
	str x26, [x10, #80]
	ldr x24, [sp, #184]
	extr x28, x24, x25, #51
	ldr x30, [sp, #344]
	sbcs x28, x28, x30
	str x28, [x10, #88]
	ldr x25, [sp, #192]
	extr x26, x25, x24, #51
	ldr x27, [sp, #352]
	sbcs x26, x26, x27
	str x26, [x10, #96]
	ldr x24, [sp, #200]
	extr x28, x24, x25, #51
	ldr x30, [sp, #360]
	sbcs x28, x28, x30
	str x28, [x10, #104]
	asr x26, x24, #51
	ldr x27, [sp, #368]
	sbcs x26, x26, x27
	str x26, [x10, #112]
	ldr x24, [sp, #208]
	ldr x25, [sp, #216]
	extr x26, x25, x24, #51
	ldr x27, [sp, #384]
	subs x26, x26, x27
	str x26, [x10, #128]
	ldr x24, [sp, #224]
	extr x28, x24, x25, #51
	ldr x30, [sp, #392]
	sbcs x28, x28, x30
	str x28, [x10, #136]
	ldr x25, [sp, #232]
	extr x26, x25, x24, #51
	ldr x27, [sp, #400]
	sbcs x26, x26, x27
	str x26, [x10, #144]
	ldr x24, [sp, #240]
	extr x28, x24, x25, #51
	ldr x30, [sp, #408]
	sbcs x28, x28, x30
	str x28, [x10, #152]
	ldr x25, [sp, #248]
	extr x26, x25, x24, #51
	ldr x27, [sp, #416]
	sbcs x26, x26, x27
	str x26, [x10, #160]
	ldr x24, [sp, #256]
	extr x28, x24, x25, #51
	ldr x30, [sp, #424]
	sbcs x28, x28, x30
	str x28, [x10, #168]
	asr x26, x24, #51
	ldr x27, [sp, #432]
	sbcs x26, x26, x27
	str x26, [x10, #176]
	ldr x24, [sp, #264]
	ldr x25, [sp, #272]
	extr x26, x25, x24, #51
	ldr x27, [sp, #384]
	subs x26, x26, x27
	str x26, [x10, #192]
	ldr x24, [sp, #280]
	extr x28, x24, x25, #51
	ldr x30, [sp, #392]
	sbcs x28, x28, x30
	str x28, [x10, #200]
	ldr x25, [sp, #288]
	extr x26, x25, x24, #51
	ldr x27, [sp, #400]
	sbcs x26, x26, x27
	str x26, [x10, #208]
	ldr x24, [sp, #296]
	extr x28, x24, x25, #51
	ldr x30, [sp, #408]
	sbcs x28, x28, x30
	str x28, [x10, #216]
	ldr x25, [sp, #304]
	extr x26, x25, x24, #51
	ldr x27, [sp, #416]
	sbcs x26, x26, x27
	str x26, [x10, #224]
	ldr x24, [sp, #312]
	extr x28, x24, x25, #51
	ldr x30, [sp, #424]
	sbcs x28, x28, x30
	str x28, [x10, #232]
	asr x26, x24, #51
	ldr x27, [sp, #432]
	sbcs x26, x26, x27
	str x26, [x10, #240]
	mov x0, x10
	ldp x19, x20, [sp, #0]
	ldp x21, x22, [sp, #16]
	ldp x23, x24, [sp, #32]
	ldp x25, x26, [sp, #48]
	ldp x27, x28, [sp, #64]
	ldp x29, x30, [sp, #80]
	add sp, sp, #480
	ret
.p2align 6",
    )
}
