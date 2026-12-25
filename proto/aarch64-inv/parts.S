#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif
.text
.p2align 6
.globl SYM(vg_divsteps59_new)
SYM(vg_divsteps59_new):
	movz x13, #0x4000, lsl #16
	movk x13, #0x2000, lsl #32
	movk x13, #0x2000, lsl #48
	movz x17, #0x4000
	sub x1, x1, #1
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	ubfx x8, x8, #31, #16
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	ubfx x10, x10, #31, #16
	sub x10, x10, x17
	mul x12, x2, x8
	madd x12, x3, x11, x12
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x12, #15
	lsr x3, x16, #15
	mov x4, x8
	mov x5, x11
	mov x6, x10
	mov x7, x9
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	ubfx x8, x8, #31, #16
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	ubfx x10, x10, #31, #16
	sub x10, x10, x17
	mul x12, x2, x8
	madd x12, x3, x11, x12
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x12, #15
	lsr x3, x16, #15
	mul x12, x8, x4
	madd x12, x11, x6, x12
	mul x16, x10, x4
	madd x6, x9, x6, x16
	mov x4, x12
	mul x12, x8, x5
	madd x12, x11, x7, x12
	mul x16, x10, x5
	madd x7, x9, x7, x16
	mov x5, x12
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	ubfx x8, x8, #31, #16
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	ubfx x10, x10, #31, #16
	sub x10, x10, x17
	mul x12, x2, x8
	madd x12, x3, x11, x12
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x12, #15
	lsr x3, x16, #15
	mul x12, x8, x4
	madd x12, x11, x6, x12
	mul x16, x10, x4
	madd x6, x9, x6, x16
	mov x4, x12
	mul x12, x8, x5
	madd x12, x11, x7, x12
	mul x16, x10, x5
	madd x7, x9, x7, x16
	mov x5, x12
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #0, #8, ne
	csel x10, x11, x10, ge
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #0, #8, ne
	csel x9, x11, x9, ge
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, ge
	add x12, x1, #2
	csneg x1, x12, x1, lt
	add x8, x8, x13
	add x9, x9, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	ubfx x8, x8, #31, #16
	sub x8, x8, x17
	lsr x10, x9, #47
	sub x10, x10, x17
	ubfx x9, x9, #31, #16
	sub x9, x9, x17
	mul x12, x8, x4
	madd x12, x11, x6, x12
	mul x16, x9, x4
	madd x6, x10, x6, x16
	mov x4, x12
	mul x12, x8, x5
	madd x12, x11, x7, x12
	mul x16, x9, x5
	madd x7, x10, x7, x16
	mov x5, x12
	add x1, x1, #1
	ret
.p2align 6
.globl SYM(vg_inv6_new)
SYM(vg_inv6_new):
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	str x19, [x0, #3656]
	str x20, [x0, #3664]
	str x21, [x0, #3672]
	str x22, [x0, #3680]
	str x23, [x0, #3688]
	str x24, [x0, #3696]
	str x25, [x0, #3704]
	str x26, [x0, #3712]
	str x27, [x0, #3720]
	str x28, [x0, #3728]
	mov x25, x0
	movz x28, #6
30:
	ldr x2, [x25, #3816]
	str x2, [x25, #3384]
	ldr x2, [x25, #3864]
	str x2, [x25, #3448]
	str xzr, [x25, #3512]
	ldr x2, [x25, #3912]
	str x2, [x25, #3576]
	add x25, x25, #8
	sub x28, x28, #1
	cbnz x28, 30b
	str xzr, [x25, #3384]
	str xzr, [x25, #3448]
	str xzr, [x25, #3512]
	str xzr, [x25, #3576]
	movz x1, #1
	str x1, [x0, #3640]
	movz x1, #15
	str x1, [x0, #3648]
31:
	ldr x1, [x0, #3640]
	ldr x2, [x0, #3384]
	ldr x3, [x0, #3448]
	bl SYM(vg_divsteps59_new)
	str x1, [x0, #3640]
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	ldr x2, [x0, #3512]
	ldr x3, [x0, #3576]
	ldr x13, [x0, #3960]
	mul x1, x4, x2
	madd x1, x5, x3, x1
	mul x27, x6, x2
	madd x27, x7, x3, x27
	mul x14, x27, x13
	mul x13, x1, x13
	movz x15, #0
	movz x16, #0
	movz x19, #0
	movz x20, #0
	movz x21, #0
	movz x22, #0
	mov x25, x0
	movz x30, #6
32:
	ldr x2, [x25, #3384]
	ldr x3, [x25, #3448]
	mul x1, x4, x2
	umulh x17, x4, x2
	and x28, x2, x9
	sub x17, x17, x28
	mul x26, x5, x3
	umulh x27, x5, x3
	and x28, x3, x10
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	asr x28, x19, #63
	adds x1, x1, x19
	adc x19, x17, x28
	extr x28, x1, x23, #59
	str x28, [x25, #3376]
	mov x23, x1
	mul x1, x6, x2
	umulh x17, x6, x2
	and x28, x2, x11
	sub x17, x17, x28
	mul x26, x7, x3
	umulh x27, x7, x3
	and x28, x3, x12
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	asr x28, x20, #63
	adds x1, x1, x20
	adc x20, x17, x28
	extr x28, x1, x24, #59
	str x28, [x25, #3440]
	mov x24, x1
	ldr x2, [x25, #3512]
	ldr x3, [x25, #3576]
	ldr x8, [x25, #3816]
	mul x1, x4, x2
	umulh x17, x4, x2
	and x28, x2, x9
	sub x17, x17, x28
	mul x26, x5, x3
	umulh x27, x5, x3
	and x28, x3, x10
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	mul x26, x13, x8
	umulh x27, x13, x8
	adds x26, x26, x15
	adc x15, x27, xzr
	adds x1, x1, x26
	adc x17, x17, xzr
	asr x28, x21, #63
	adds x1, x1, x21
	adc x21, x17, x28
	str x1, [x25, #3504]
	mul x1, x6, x2
	umulh x17, x6, x2
	and x28, x2, x11
	sub x17, x17, x28
	mul x26, x7, x3
	umulh x27, x7, x3
	and x28, x3, x12
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	mul x26, x14, x8
	umulh x27, x14, x8
	adds x26, x26, x16
	adc x16, x27, xzr
	adds x1, x1, x26
	adc x17, x17, xzr
	asr x28, x22, #63
	adds x1, x1, x22
	adc x22, x17, x28
	str x1, [x25, #3568]
	add x25, x25, #8
	sub x30, x30, #1
	cbnz x30, 32b
	ldr x2, [x25, #3384]
	ldr x3, [x25, #3448]
	and x28, x4, x2
	sub x19, x19, x28
	and x28, x5, x3
	sub x19, x19, x28
	extr x28, x19, x23, #59
	str x28, [x25, #3376]
	asr x28, x19, #59
	str x28, [x25, #3384]
	and x28, x6, x2
	sub x20, x20, x28
	and x28, x7, x3
	sub x20, x20, x28
	extr x28, x20, x24, #59
	str x28, [x25, #3440]
	asr x28, x20, #59
	str x28, [x25, #3448]
	ldr x2, [x25, #3512]
	ldr x3, [x25, #3576]
	asr x17, x21, #63
	adds x1, x21, x15
	adc x17, x17, xzr
	mul x26, x4, x2
	madd x26, x5, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #3504]
	str x17, [x25, #3512]
	asr x17, x22, #63
	adds x1, x22, x16
	adc x17, x17, xzr
	mul x26, x6, x2
	madd x26, x7, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #3568]
	str x17, [x25, #3576]
	ldr x28, [x0, #3648]
	sub x28, x28, #1
	str x28, [x0, #3648]
	cbnz x28, 31b
	ldr x9, [x0, #3432]
	ldr x2, [x0, #3512]
	eor x2, x2, x9
	ldr x3, [x0, #3520]
	eor x3, x3, x9
	ldr x4, [x0, #3528]
	eor x4, x4, x9
	ldr x5, [x0, #3536]
	eor x5, x5, x9
	ldr x6, [x0, #3544]
	eor x6, x6, x9
	ldr x7, [x0, #3552]
	eor x7, x7, x9
	ldr x8, [x0, #3560]
	eor x8, x8, x9
	subs x2, x2, x9
	sbcs x3, x3, x9
	sbcs x4, x4, x9
	sbcs x5, x5, x9
	sbcs x6, x6, x9
	sbcs x7, x7, x9
	sbcs x8, x8, x9
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	asr x9, x8, #63
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	ldr x10, [x0, #3816]
	subs x2, x2, x10
	ldr x10, [x0, #3824]
	sbcs x3, x3, x10
	ldr x10, [x0, #3832]
	sbcs x4, x4, x10
	ldr x10, [x0, #3840]
	sbcs x5, x5, x10
	ldr x10, [x0, #3848]
	sbcs x6, x6, x10
	ldr x10, [x0, #3856]
	sbcs x7, x7, x10
	sbc x8, x8, xzr
	asr x9, x8, #63
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	str x2, [x0, #1456]
	str x3, [x0, #1464]
	str x4, [x0, #1472]
	str x5, [x0, #1480]
	str x6, [x0, #1488]
	str x7, [x0, #1496]
	ldr x19, [x0, #3656]
	ldr x20, [x0, #3664]
	ldr x21, [x0, #3672]
	ldr x22, [x0, #3680]
	ldr x23, [x0, #3688]
	ldr x24, [x0, #3696]
	ldr x25, [x0, #3704]
	ldr x26, [x0, #3712]
	ldr x27, [x0, #3720]
	ldr x28, [x0, #3728]
	ldp x29, x30, [sp], #16
	ret
.p2align 6
.globl SYM(vg_inv6_pipe)
SYM(vg_inv6_pipe):
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	str x19, [x0, #3656]
	str x20, [x0, #3664]
	str x21, [x0, #3672]
	str x22, [x0, #3680]
	str x23, [x0, #3688]
	str x24, [x0, #3696]
	str x25, [x0, #3704]
	str x26, [x0, #3712]
	str x27, [x0, #3720]
	str x28, [x0, #3728]
	mov x25, x0
	movz x28, #6
30:
	ldr x2, [x25, #3816]
	str x2, [x25, #3384]
	ldr x2, [x25, #3864]
	str x2, [x25, #3448]
	str xzr, [x25, #3512]
	ldr x2, [x25, #3912]
	str x2, [x25, #3576]
	add x25, x25, #8
	sub x28, x28, #1
	cbnz x28, 30b
	str xzr, [x25, #3384]
	str xzr, [x25, #3448]
	str xzr, [x25, #3512]
	str xzr, [x25, #3576]
	movz x1, #1
	str x1, [x0, #3640]
	movz x1, #16
	str x1, [x0, #3648]
	movz x1, #0x800, lsl #48
	str x1, [x0, #3768]
	str xzr, [x0, #3776]
	str xzr, [x0, #3784]
	str x1, [x0, #3792]
31:
	ldr x4, [x0, #3768]
	str x4, [x0, #3736]
	ldr x5, [x0, #3776]
	str x5, [x0, #3744]
	ldr x6, [x0, #3784]
	str x6, [x0, #3752]
	ldr x7, [x0, #3792]
	str x7, [x0, #3760]
	ldr x28, [x0, #3648]
	cmp x28, #1
	b.eq 33f
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x13, x7, #63
	ldr x2, [x0, #3384]
	ldr x3, [x0, #3392]
	ldr x8, [x0, #3448]
	ldr x12, [x0, #3456]
	mul x1, x4, x2
	umulh x17, x4, x2
	and x28, x2, x9
	sub x17, x17, x28
	madd x17, x4, x3, x17
	mul x26, x5, x8
	umulh x27, x5, x8
	and x28, x8, x10
	sub x27, x27, x28
	madd x27, x5, x12, x27
	adds x1, x1, x26
	adc x17, x17, x27
	extr x14, x17, x1, #59
	mul x1, x6, x2
	umulh x17, x6, x2
	and x28, x2, x11
	sub x17, x17, x28
	madd x17, x6, x3, x17
	mul x26, x7, x8
	umulh x27, x7, x8
	and x28, x8, x13
	sub x27, x27, x28
	madd x27, x7, x12, x27
	adds x1, x1, x26
	adc x17, x17, x27
	extr x3, x17, x1, #59
	mov x2, x14
	ldr x1, [x0, #3640]
	bl SYM(vg_divsteps59_new)
	str x1, [x0, #3640]
	str x4, [x0, #3768]
	str x5, [x0, #3776]
	str x6, [x0, #3784]
	str x7, [x0, #3792]
33:
	ldr x28, [x0, #3648]
	cmp x28, #16
	b.eq 34f
	ldr x4, [x0, #3736]
	ldr x5, [x0, #3744]
	ldr x6, [x0, #3752]
	ldr x7, [x0, #3760]
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	ldr x2, [x0, #3512]
	ldr x3, [x0, #3576]
	ldr x13, [x0, #3960]
	mul x1, x4, x2
	madd x1, x5, x3, x1
	mul x27, x6, x2
	madd x27, x7, x3, x27
	mul x14, x27, x13
	mul x13, x1, x13
	movz x15, #0
	movz x16, #0
	movz x19, #0
	movz x20, #0
	movz x21, #0
	movz x22, #0
	mov x25, x0
	movz x30, #6
32:
	ldr x2, [x25, #3384]
	ldr x3, [x25, #3448]
	mul x1, x4, x2
	umulh x17, x4, x2
	and x28, x2, x9
	sub x17, x17, x28
	mul x26, x5, x3
	umulh x27, x5, x3
	and x28, x3, x10
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	asr x28, x19, #63
	adds x1, x1, x19
	adc x19, x17, x28
	extr x28, x1, x23, #59
	str x28, [x25, #3376]
	mov x23, x1
	mul x1, x6, x2
	umulh x17, x6, x2
	and x28, x2, x11
	sub x17, x17, x28
	mul x26, x7, x3
	umulh x27, x7, x3
	and x28, x3, x12
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	asr x28, x20, #63
	adds x1, x1, x20
	adc x20, x17, x28
	extr x28, x1, x24, #59
	str x28, [x25, #3440]
	mov x24, x1
	ldr x2, [x25, #3512]
	ldr x3, [x25, #3576]
	ldr x8, [x25, #3816]
	mul x1, x4, x2
	umulh x17, x4, x2
	and x28, x2, x9
	sub x17, x17, x28
	mul x26, x5, x3
	umulh x27, x5, x3
	and x28, x3, x10
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	mul x26, x13, x8
	umulh x27, x13, x8
	adds x26, x26, x15
	adc x15, x27, xzr
	adds x1, x1, x26
	adc x17, x17, xzr
	asr x28, x21, #63
	adds x1, x1, x21
	adc x21, x17, x28
	str x1, [x25, #3504]
	mul x1, x6, x2
	umulh x17, x6, x2
	and x28, x2, x11
	sub x17, x17, x28
	mul x26, x7, x3
	umulh x27, x7, x3
	and x28, x3, x12
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	mul x26, x14, x8
	umulh x27, x14, x8
	adds x26, x26, x16
	adc x16, x27, xzr
	adds x1, x1, x26
	adc x17, x17, xzr
	asr x28, x22, #63
	adds x1, x1, x22
	adc x22, x17, x28
	str x1, [x25, #3568]
	add x25, x25, #8
	sub x30, x30, #1
	cbnz x30, 32b
	ldr x2, [x25, #3384]
	ldr x3, [x25, #3448]
	and x28, x4, x2
	sub x19, x19, x28
	and x28, x5, x3
	sub x19, x19, x28
	extr x28, x19, x23, #59
	str x28, [x25, #3376]
	asr x28, x19, #59
	str x28, [x25, #3384]
	and x28, x6, x2
	sub x20, x20, x28
	and x28, x7, x3
	sub x20, x20, x28
	extr x28, x20, x24, #59
	str x28, [x25, #3440]
	asr x28, x20, #59
	str x28, [x25, #3448]
	ldr x2, [x25, #3512]
	ldr x3, [x25, #3576]
	asr x17, x21, #63
	adds x1, x21, x15
	adc x17, x17, xzr
	mul x26, x4, x2
	madd x26, x5, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #3504]
	str x17, [x25, #3512]
	asr x17, x22, #63
	adds x1, x22, x16
	adc x17, x17, xzr
	mul x26, x6, x2
	madd x26, x7, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #3568]
	str x17, [x25, #3576]
34:
	ldr x28, [x0, #3648]
	sub x28, x28, #1
	str x28, [x0, #3648]
	cbnz x28, 31b
	ldr x9, [x0, #3432]
	ldr x2, [x0, #3512]
	eor x2, x2, x9
	ldr x3, [x0, #3520]
	eor x3, x3, x9
	ldr x4, [x0, #3528]
	eor x4, x4, x9
	ldr x5, [x0, #3536]
	eor x5, x5, x9
	ldr x6, [x0, #3544]
	eor x6, x6, x9
	ldr x7, [x0, #3552]
	eor x7, x7, x9
	ldr x8, [x0, #3560]
	eor x8, x8, x9
	subs x2, x2, x9
	sbcs x3, x3, x9
	sbcs x4, x4, x9
	sbcs x5, x5, x9
	sbcs x6, x6, x9
	sbcs x7, x7, x9
	sbcs x8, x8, x9
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	asr x9, x8, #63
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	ldr x10, [x0, #3816]
	subs x2, x2, x10
	ldr x10, [x0, #3824]
	sbcs x3, x3, x10
	ldr x10, [x0, #3832]
	sbcs x4, x4, x10
	ldr x10, [x0, #3840]
	sbcs x5, x5, x10
	ldr x10, [x0, #3848]
	sbcs x6, x6, x10
	ldr x10, [x0, #3856]
	sbcs x7, x7, x10
	sbc x8, x8, xzr
	asr x9, x8, #63
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	str x2, [x0, #1456]
	str x3, [x0, #1464]
	str x4, [x0, #1472]
	str x5, [x0, #1480]
	str x6, [x0, #1488]
	str x7, [x0, #1496]
	ldr x19, [x0, #3656]
	ldr x20, [x0, #3664]
	ldr x21, [x0, #3672]
	ldr x22, [x0, #3680]
	ldr x23, [x0, #3688]
	ldr x24, [x0, #3696]
	ldr x25, [x0, #3704]
	ldr x26, [x0, #3712]
	ldr x27, [x0, #3720]
	ldr x28, [x0, #3728]
	ldp x29, x30, [sp], #16
	ret

.p2align 6
.globl SYM(vg_inv6_stub)
SYM(vg_inv6_stub):
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	str x19, [x0, #3656]
	str x20, [x0, #3664]
	str x21, [x0, #3672]
	str x22, [x0, #3680]
	str x23, [x0, #3688]
	str x24, [x0, #3696]
	str x25, [x0, #3704]
	str x26, [x0, #3712]
	str x27, [x0, #3720]
	str x28, [x0, #3728]
	mov x25, x0
	movz x28, #6
40:
	ldr x2, [x25, #3816]
	str x2, [x25, #3384]
	ldr x2, [x25, #3864]
	str x2, [x25, #3448]
	str xzr, [x25, #3512]
	ldr x2, [x25, #3912]
	str x2, [x25, #3576]
	add x25, x25, #8
	sub x28, x28, #1
	cbnz x28, 40b
	str xzr, [x25, #3384]
	str xzr, [x25, #3448]
	str xzr, [x25, #3512]
	str xzr, [x25, #3576]
	movz x1, #1
	str x1, [x0, #3640]
	movz x1, #15
	str x1, [x0, #3648]
41:
	ldr x1, [x0, #3640]
	ldr x2, [x0, #3384]
	ldr x3, [x0, #3448]
	bl SYM(stub_ds)
	str x1, [x0, #3640]
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	ldr x2, [x0, #3512]
	ldr x3, [x0, #3576]
	ldr x13, [x0, #3960]
	mul x1, x4, x2
	madd x1, x5, x3, x1
	mul x27, x6, x2
	madd x27, x7, x3, x27
	mul x14, x27, x13
	mul x13, x1, x13
	movz x15, #0
	movz x16, #0
	movz x19, #0
	movz x20, #0
	movz x21, #0
	movz x22, #0
	mov x25, x0
	movz x30, #6
42:
	ldr x2, [x25, #3384]
	ldr x3, [x25, #3448]
	mul x1, x4, x2
	umulh x17, x4, x2
	and x28, x2, x9
	sub x17, x17, x28
	mul x26, x5, x3
	umulh x27, x5, x3
	and x28, x3, x10
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	asr x28, x19, #63
	adds x1, x1, x19
	adc x19, x17, x28
	extr x28, x1, x23, #59
	str x28, [x25, #3376]
	mov x23, x1
	mul x1, x6, x2
	umulh x17, x6, x2
	and x28, x2, x11
	sub x17, x17, x28
	mul x26, x7, x3
	umulh x27, x7, x3
	and x28, x3, x12
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	asr x28, x20, #63
	adds x1, x1, x20
	adc x20, x17, x28
	extr x28, x1, x24, #59
	str x28, [x25, #3440]
	mov x24, x1
	ldr x2, [x25, #3512]
	ldr x3, [x25, #3576]
	ldr x8, [x25, #3816]
	mul x1, x4, x2
	umulh x17, x4, x2
	and x28, x2, x9
	sub x17, x17, x28
	mul x26, x5, x3
	umulh x27, x5, x3
	and x28, x3, x10
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	mul x26, x13, x8
	umulh x27, x13, x8
	adds x26, x26, x15
	adc x15, x27, xzr
	adds x1, x1, x26
	adc x17, x17, xzr
	asr x28, x21, #63
	adds x1, x1, x21
	adc x21, x17, x28
	str x1, [x25, #3504]
	mul x1, x6, x2
	umulh x17, x6, x2
	and x28, x2, x11
	sub x17, x17, x28
	mul x26, x7, x3
	umulh x27, x7, x3
	and x28, x3, x12
	sub x27, x27, x28
	adds x1, x1, x26
	adc x17, x17, x27
	mul x26, x14, x8
	umulh x27, x14, x8
	adds x26, x26, x16
	adc x16, x27, xzr
	adds x1, x1, x26
	adc x17, x17, xzr
	asr x28, x22, #63
	adds x1, x1, x22
	adc x22, x17, x28
	str x1, [x25, #3568]
	add x25, x25, #8
	sub x30, x30, #1
	cbnz x30, 42b
	ldr x2, [x25, #3384]
	ldr x3, [x25, #3448]
	and x28, x4, x2
	sub x19, x19, x28
	and x28, x5, x3
	sub x19, x19, x28
	extr x28, x19, x23, #59
	str x28, [x25, #3376]
	asr x28, x19, #59
	str x28, [x25, #3384]
	and x28, x6, x2
	sub x20, x20, x28
	and x28, x7, x3
	sub x20, x20, x28
	extr x28, x20, x24, #59
	str x28, [x25, #3440]
	asr x28, x20, #59
	str x28, [x25, #3448]
	ldr x2, [x25, #3512]
	ldr x3, [x25, #3576]
	asr x17, x21, #63
	adds x1, x21, x15
	adc x17, x17, xzr
	mul x26, x4, x2
	madd x26, x5, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #3504]
	str x17, [x25, #3512]
	asr x17, x22, #63
	adds x1, x22, x16
	adc x17, x17, xzr
	mul x26, x6, x2
	madd x26, x7, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #3568]
	str x17, [x25, #3576]
	ldr x28, [x0, #3648]
	sub x28, x28, #1
	str x28, [x0, #3648]
	cbnz x28, 41b
	ldr x9, [x0, #3432]
	ldr x2, [x0, #3512]
	eor x2, x2, x9
	ldr x3, [x0, #3520]
	eor x3, x3, x9
	ldr x4, [x0, #3528]
	eor x4, x4, x9
	ldr x5, [x0, #3536]
	eor x5, x5, x9
	ldr x6, [x0, #3544]
	eor x6, x6, x9
	ldr x7, [x0, #3552]
	eor x7, x7, x9
	ldr x8, [x0, #3560]
	eor x8, x8, x9
	subs x2, x2, x9
	sbcs x3, x3, x9
	sbcs x4, x4, x9
	sbcs x5, x5, x9
	sbcs x6, x6, x9
	sbcs x7, x7, x9
	sbcs x8, x8, x9
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	asr x9, x8, #63
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	ldr x10, [x0, #3816]
	subs x2, x2, x10
	ldr x10, [x0, #3824]
	sbcs x3, x3, x10
	ldr x10, [x0, #3832]
	sbcs x4, x4, x10
	ldr x10, [x0, #3840]
	sbcs x5, x5, x10
	ldr x10, [x0, #3848]
	sbcs x6, x6, x10
	ldr x10, [x0, #3856]
	sbcs x7, x7, x10
	sbc x8, x8, xzr
	asr x9, x8, #63
	ldr x10, [x0, #3816]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3824]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3832]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3840]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3848]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #3856]
	and x10, x10, x9
	adcs x7, x7, x10
	adc x8, x8, xzr
	str x2, [x0, #1456]
	str x3, [x0, #1464]
	str x4, [x0, #1472]
	str x5, [x0, #1480]
	str x6, [x0, #1488]
	str x7, [x0, #1496]
	ldr x19, [x0, #3656]
	ldr x20, [x0, #3664]
	ldr x21, [x0, #3672]
	ldr x22, [x0, #3680]
	ldr x23, [x0, #3688]
	ldr x24, [x0, #3696]
	ldr x25, [x0, #3704]
	ldr x26, [x0, #3712]
	ldr x27, [x0, #3720]
	ldr x28, [x0, #3728]
	ldp x29, x30, [sp], #16
	ret

.p2align 6
SYM(stub_ds):
	movz x4, #3
	movz x5, #5
	movz x6, #7
	movz x7, #9
	ret
.p2align 6
.globl SYM(ds15)
SYM(ds15):
	stp x29, x30, [sp, #-16]!
	movz x15, #15
	movz x1, #1
50:
	ldr x2, [x0]
	ldr x3, [x0, #8]
	bl SYM(vg_divsteps59_new)
	str x4, [x0, #16]
	sub x15, x15, #1
	cbnz x15, 50b
	ldp x29, x30, [sp], #16
	ret
