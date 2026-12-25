#ifdef __APPLE__
#define SYM(n) _##n
#else
#define SYM(n) n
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
.globl SYM(vg_inv4_new)
SYM(vg_inv4_new):
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	str x19, [x0, #2480]
	str x20, [x0, #2488]
	str x21, [x0, #2496]
	str x22, [x0, #2504]
	str x23, [x0, #2512]
	str x24, [x0, #2520]
	str x25, [x0, #2528]
	str x26, [x0, #2536]
	str x27, [x0, #2544]
	str x28, [x0, #2552]
	mov x25, x0
	movz x28, #4
30:
	ldr x2, [x25, #2568]
	str x2, [x25, #2280]
	ldr x2, [x25, #2600]
	str x2, [x25, #2328]
	str xzr, [x25, #2376]
	ldr x2, [x25, #2632]
	str x2, [x25, #2424]
	add x25, x25, #8
	sub x28, x28, #1
	cbnz x28, 30b
	str xzr, [x25, #2280]
	str xzr, [x25, #2328]
	str xzr, [x25, #2376]
	str xzr, [x25, #2424]
	movz x1, #1
	str x1, [x0, #2464]
	movz x1, #10
	str x1, [x0, #2472]
31:
	ldr x1, [x0, #2464]
	ldr x2, [x0, #2280]
	ldr x3, [x0, #2328]
	bl SYM(vg_divsteps59_new)
	str x1, [x0, #2464]
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	ldr x2, [x0, #2376]
	ldr x3, [x0, #2424]
	ldr x13, [x0, #2664]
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
	movz x30, #4
32:
	ldr x2, [x25, #2280]
	ldr x3, [x25, #2328]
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
	str x28, [x25, #2272]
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
	str x28, [x25, #2320]
	mov x24, x1
	ldr x2, [x25, #2376]
	ldr x3, [x25, #2424]
	ldr x8, [x25, #2568]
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
	str x1, [x25, #2368]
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
	str x1, [x25, #2416]
	add x25, x25, #8
	sub x30, x30, #1
	cbnz x30, 32b
	ldr x2, [x25, #2280]
	ldr x3, [x25, #2328]
	and x28, x4, x2
	sub x19, x19, x28
	and x28, x5, x3
	sub x19, x19, x28
	extr x28, x19, x23, #59
	str x28, [x25, #2272]
	asr x28, x19, #59
	str x28, [x25, #2280]
	and x28, x6, x2
	sub x20, x20, x28
	and x28, x7, x3
	sub x20, x20, x28
	extr x28, x20, x24, #59
	str x28, [x25, #2320]
	asr x28, x20, #59
	str x28, [x25, #2328]
	ldr x2, [x25, #2376]
	ldr x3, [x25, #2424]
	asr x17, x21, #63
	adds x1, x21, x15
	adc x17, x17, xzr
	mul x26, x4, x2
	madd x26, x5, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #2368]
	str x17, [x25, #2376]
	asr x17, x22, #63
	adds x1, x22, x16
	adc x17, x17, xzr
	mul x26, x6, x2
	madd x26, x7, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #2416]
	str x17, [x25, #2424]
	ldr x28, [x0, #2472]
	sub x28, x28, #1
	str x28, [x0, #2472]
	cbnz x28, 31b
	ldr x9, [x0, #2312]
	ldr x2, [x0, #2376]
	eor x2, x2, x9
	ldr x3, [x0, #2384]
	eor x3, x3, x9
	ldr x4, [x0, #2392]
	eor x4, x4, x9
	ldr x5, [x0, #2400]
	eor x5, x5, x9
	ldr x6, [x0, #2408]
	eor x6, x6, x9
	subs x2, x2, x9
	sbcs x3, x3, x9
	sbcs x4, x4, x9
	sbcs x5, x5, x9
	sbcs x6, x6, x9
	ldr x10, [x0, #2568]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #2576]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #2584]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #2592]
	and x10, x10, x9
	adcs x5, x5, x10
	adc x6, x6, xzr
	asr x9, x6, #63
	ldr x10, [x0, #2568]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #2576]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #2584]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #2592]
	and x10, x10, x9
	adcs x5, x5, x10
	adc x6, x6, xzr
	ldr x10, [x0, #2568]
	subs x2, x2, x10
	ldr x10, [x0, #2576]
	sbcs x3, x3, x10
	ldr x10, [x0, #2584]
	sbcs x4, x4, x10
	ldr x10, [x0, #2592]
	sbcs x5, x5, x10
	sbc x6, x6, xzr
	asr x9, x6, #63
	ldr x10, [x0, #2568]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #2576]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #2584]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #2592]
	and x10, x10, x9
	adcs x5, x5, x10
	adc x6, x6, xzr
	str x2, [x0, #992]
	str x3, [x0, #1000]
	str x4, [x0, #1008]
	str x5, [x0, #1016]
	ldr x19, [x0, #2480]
	ldr x20, [x0, #2488]
	ldr x21, [x0, #2496]
	ldr x22, [x0, #2504]
	ldr x23, [x0, #2512]
	ldr x24, [x0, #2520]
	ldr x25, [x0, #2528]
	ldr x26, [x0, #2536]
	ldr x27, [x0, #2544]
	ldr x28, [x0, #2552]
	ldp x29, x30, [sp], #16
	ret
.p2align 6
.globl SYM(vg_inv5_new)
SYM(vg_inv5_new):
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	str x19, [x0, #3064]
	str x20, [x0, #3072]
	str x21, [x0, #3080]
	str x22, [x0, #3088]
	str x23, [x0, #3096]
	str x24, [x0, #3104]
	str x25, [x0, #3112]
	str x26, [x0, #3120]
	str x27, [x0, #3128]
	str x28, [x0, #3136]
	mov x25, x0
	movz x28, #5
30:
	ldr x2, [x25, #3192]
	str x2, [x25, #2832]
	ldr x2, [x25, #3232]
	str x2, [x25, #2888]
	str xzr, [x25, #2944]
	ldr x2, [x25, #3272]
	str x2, [x25, #3000]
	add x25, x25, #8
	sub x28, x28, #1
	cbnz x28, 30b
	str xzr, [x25, #2832]
	str xzr, [x25, #2888]
	str xzr, [x25, #2944]
	str xzr, [x25, #3000]
	movz x1, #1
	str x1, [x0, #3048]
	movz x1, #13
	str x1, [x0, #3056]
31:
	ldr x1, [x0, #3048]
	ldr x2, [x0, #2832]
	ldr x3, [x0, #2888]
	bl SYM(vg_divsteps59_new)
	str x1, [x0, #3048]
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	ldr x2, [x0, #2944]
	ldr x3, [x0, #3000]
	ldr x13, [x0, #3312]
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
	movz x30, #5
32:
	ldr x2, [x25, #2832]
	ldr x3, [x25, #2888]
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
	str x28, [x25, #2824]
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
	str x28, [x25, #2880]
	mov x24, x1
	ldr x2, [x25, #2944]
	ldr x3, [x25, #3000]
	ldr x8, [x25, #3192]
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
	str x1, [x25, #2936]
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
	str x1, [x25, #2992]
	add x25, x25, #8
	sub x30, x30, #1
	cbnz x30, 32b
	ldr x2, [x25, #2832]
	ldr x3, [x25, #2888]
	and x28, x4, x2
	sub x19, x19, x28
	and x28, x5, x3
	sub x19, x19, x28
	extr x28, x19, x23, #59
	str x28, [x25, #2824]
	asr x28, x19, #59
	str x28, [x25, #2832]
	and x28, x6, x2
	sub x20, x20, x28
	and x28, x7, x3
	sub x20, x20, x28
	extr x28, x20, x24, #59
	str x28, [x25, #2880]
	asr x28, x20, #59
	str x28, [x25, #2888]
	ldr x2, [x25, #2944]
	ldr x3, [x25, #3000]
	asr x17, x21, #63
	adds x1, x21, x15
	adc x17, x17, xzr
	mul x26, x4, x2
	madd x26, x5, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #2936]
	str x17, [x25, #2944]
	asr x17, x22, #63
	adds x1, x22, x16
	adc x17, x17, xzr
	mul x26, x6, x2
	madd x26, x7, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #2992]
	str x17, [x25, #3000]
	ldr x28, [x0, #3056]
	sub x28, x28, #1
	str x28, [x0, #3056]
	cbnz x28, 31b
	ldr x9, [x0, #2872]
	ldr x2, [x0, #2944]
	eor x2, x2, x9
	ldr x3, [x0, #2952]
	eor x3, x3, x9
	ldr x4, [x0, #2960]
	eor x4, x4, x9
	ldr x5, [x0, #2968]
	eor x5, x5, x9
	ldr x6, [x0, #2976]
	eor x6, x6, x9
	ldr x7, [x0, #2984]
	eor x7, x7, x9
	subs x2, x2, x9
	sbcs x3, x3, x9
	sbcs x4, x4, x9
	sbcs x5, x5, x9
	sbcs x6, x6, x9
	sbcs x7, x7, x9
	ldr x10, [x0, #3192]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3200]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3208]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3216]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3224]
	and x10, x10, x9
	adcs x6, x6, x10
	adc x7, x7, xzr
	asr x9, x7, #63
	ldr x10, [x0, #3192]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3200]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3208]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3216]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3224]
	and x10, x10, x9
	adcs x6, x6, x10
	adc x7, x7, xzr
	ldr x10, [x0, #3192]
	subs x2, x2, x10
	ldr x10, [x0, #3200]
	sbcs x3, x3, x10
	ldr x10, [x0, #3208]
	sbcs x4, x4, x10
	ldr x10, [x0, #3216]
	sbcs x5, x5, x10
	ldr x10, [x0, #3224]
	sbcs x6, x6, x10
	sbc x7, x7, xzr
	asr x9, x7, #63
	ldr x10, [x0, #3192]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #3200]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #3208]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #3216]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #3224]
	and x10, x10, x9
	adcs x6, x6, x10
	adc x7, x7, xzr
	str x2, [x0, #1224]
	str x3, [x0, #1232]
	str x4, [x0, #1240]
	str x5, [x0, #1248]
	str x6, [x0, #1256]
	ldr x19, [x0, #3064]
	ldr x20, [x0, #3072]
	ldr x21, [x0, #3080]
	ldr x22, [x0, #3088]
	ldr x23, [x0, #3096]
	ldr x24, [x0, #3104]
	ldr x25, [x0, #3112]
	ldr x26, [x0, #3120]
	ldr x27, [x0, #3128]
	ldr x28, [x0, #3136]
	ldp x29, x30, [sp], #16
	ret
.p2align 6
.globl SYM(vg_inv6_new)
SYM(vg_inv6_new):
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	str x19, [x0, #3648]
	str x20, [x0, #3656]
	str x21, [x0, #3664]
	str x22, [x0, #3672]
	str x23, [x0, #3680]
	str x24, [x0, #3688]
	str x25, [x0, #3696]
	str x26, [x0, #3704]
	str x27, [x0, #3712]
	str x28, [x0, #3720]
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
	str x1, [x0, #3632]
	movz x1, #15
	str x1, [x0, #3640]
31:
	ldr x1, [x0, #3632]
	ldr x2, [x0, #3384]
	ldr x3, [x0, #3448]
	bl SYM(vg_divsteps59_new)
	str x1, [x0, #3632]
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
	ldr x28, [x0, #3640]
	sub x28, x28, #1
	str x28, [x0, #3640]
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
	ldr x19, [x0, #3648]
	ldr x20, [x0, #3656]
	ldr x21, [x0, #3664]
	ldr x22, [x0, #3672]
	ldr x23, [x0, #3680]
	ldr x24, [x0, #3688]
	ldr x25, [x0, #3696]
	ldr x26, [x0, #3704]
	ldr x27, [x0, #3712]
	ldr x28, [x0, #3720]
	ldp x29, x30, [sp], #16
	ret
.p2align 6
.globl SYM(vg_inv8_new)
SYM(vg_inv8_new):
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	str x19, [x0, #4816]
	str x20, [x0, #4824]
	str x21, [x0, #4832]
	str x22, [x0, #4840]
	str x23, [x0, #4848]
	str x24, [x0, #4856]
	str x25, [x0, #4864]
	str x26, [x0, #4872]
	str x27, [x0, #4880]
	str x28, [x0, #4888]
	mov x25, x0
	movz x28, #8
30:
	ldr x2, [x25, #5104]
	str x2, [x25, #4488]
	ldr x2, [x25, #5168]
	str x2, [x25, #4568]
	str xzr, [x25, #4648]
	ldr x2, [x25, #5232]
	str x2, [x25, #4728]
	add x25, x25, #8
	sub x28, x28, #1
	cbnz x28, 30b
	str xzr, [x25, #4488]
	str xzr, [x25, #4568]
	str xzr, [x25, #4648]
	str xzr, [x25, #4728]
	movz x1, #1
	str x1, [x0, #4800]
	movz x1, #20
	str x1, [x0, #4808]
31:
	ldr x1, [x0, #4800]
	ldr x2, [x0, #4488]
	ldr x3, [x0, #4568]
	bl SYM(vg_divsteps59_new)
	str x1, [x0, #4800]
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	ldr x2, [x0, #4648]
	ldr x3, [x0, #4728]
	ldr x13, [x0, #5296]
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
	movz x30, #8
32:
	ldr x2, [x25, #4488]
	ldr x3, [x25, #4568]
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
	str x28, [x25, #4480]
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
	str x28, [x25, #4560]
	mov x24, x1
	ldr x2, [x25, #4648]
	ldr x3, [x25, #4728]
	ldr x8, [x25, #5104]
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
	str x1, [x25, #4640]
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
	str x1, [x25, #4720]
	add x25, x25, #8
	sub x30, x30, #1
	cbnz x30, 32b
	ldr x2, [x25, #4488]
	ldr x3, [x25, #4568]
	and x28, x4, x2
	sub x19, x19, x28
	and x28, x5, x3
	sub x19, x19, x28
	extr x28, x19, x23, #59
	str x28, [x25, #4480]
	asr x28, x19, #59
	str x28, [x25, #4488]
	and x28, x6, x2
	sub x20, x20, x28
	and x28, x7, x3
	sub x20, x20, x28
	extr x28, x20, x24, #59
	str x28, [x25, #4560]
	asr x28, x20, #59
	str x28, [x25, #4568]
	ldr x2, [x25, #4648]
	ldr x3, [x25, #4728]
	asr x17, x21, #63
	adds x1, x21, x15
	adc x17, x17, xzr
	mul x26, x4, x2
	madd x26, x5, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #4640]
	str x17, [x25, #4648]
	asr x17, x22, #63
	adds x1, x22, x16
	adc x17, x17, xzr
	mul x26, x6, x2
	madd x26, x7, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #4720]
	str x17, [x25, #4728]
	ldr x28, [x0, #4808]
	sub x28, x28, #1
	str x28, [x0, #4808]
	cbnz x28, 31b
	ldr x9, [x0, #4552]
	ldr x2, [x0, #4648]
	eor x2, x2, x9
	ldr x3, [x0, #4656]
	eor x3, x3, x9
	ldr x4, [x0, #4664]
	eor x4, x4, x9
	ldr x5, [x0, #4672]
	eor x5, x5, x9
	ldr x6, [x0, #4680]
	eor x6, x6, x9
	ldr x7, [x0, #4688]
	eor x7, x7, x9
	ldr x8, [x0, #4696]
	eor x8, x8, x9
	ldr x11, [x0, #4704]
	eor x11, x11, x9
	ldr x12, [x0, #4712]
	eor x12, x12, x9
	subs x2, x2, x9
	sbcs x3, x3, x9
	sbcs x4, x4, x9
	sbcs x5, x5, x9
	sbcs x6, x6, x9
	sbcs x7, x7, x9
	sbcs x8, x8, x9
	sbcs x11, x11, x9
	sbcs x12, x12, x9
	ldr x10, [x0, #5104]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #5112]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #5120]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #5128]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #5136]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #5144]
	and x10, x10, x9
	adcs x7, x7, x10
	ldr x10, [x0, #5152]
	and x10, x10, x9
	adcs x8, x8, x10
	ldr x10, [x0, #5160]
	and x10, x10, x9
	adcs x11, x11, x10
	adc x12, x12, xzr
	asr x9, x12, #63
	ldr x10, [x0, #5104]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #5112]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #5120]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #5128]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #5136]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #5144]
	and x10, x10, x9
	adcs x7, x7, x10
	ldr x10, [x0, #5152]
	and x10, x10, x9
	adcs x8, x8, x10
	ldr x10, [x0, #5160]
	and x10, x10, x9
	adcs x11, x11, x10
	adc x12, x12, xzr
	ldr x10, [x0, #5104]
	subs x2, x2, x10
	ldr x10, [x0, #5112]
	sbcs x3, x3, x10
	ldr x10, [x0, #5120]
	sbcs x4, x4, x10
	ldr x10, [x0, #5128]
	sbcs x5, x5, x10
	ldr x10, [x0, #5136]
	sbcs x6, x6, x10
	ldr x10, [x0, #5144]
	sbcs x7, x7, x10
	ldr x10, [x0, #5152]
	sbcs x8, x8, x10
	ldr x10, [x0, #5160]
	sbcs x11, x11, x10
	sbc x12, x12, xzr
	asr x9, x12, #63
	ldr x10, [x0, #5104]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #5112]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #5120]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #5128]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #5136]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #5144]
	and x10, x10, x9
	adcs x7, x7, x10
	ldr x10, [x0, #5152]
	and x10, x10, x9
	adcs x8, x8, x10
	ldr x10, [x0, #5160]
	and x10, x10, x9
	adcs x11, x11, x10
	adc x12, x12, xzr
	str x2, [x0, #1920]
	str x3, [x0, #1928]
	str x4, [x0, #1936]
	str x5, [x0, #1944]
	str x6, [x0, #1952]
	str x7, [x0, #1960]
	str x8, [x0, #1968]
	str x11, [x0, #1976]
	ldr x19, [x0, #4816]
	ldr x20, [x0, #4824]
	ldr x21, [x0, #4832]
	ldr x22, [x0, #4840]
	ldr x23, [x0, #4848]
	ldr x24, [x0, #4856]
	ldr x25, [x0, #4864]
	ldr x26, [x0, #4872]
	ldr x27, [x0, #4880]
	ldr x28, [x0, #4888]
	ldp x29, x30, [sp], #16
	ret
.p2align 6
.globl SYM(vg_inv9_new)
SYM(vg_inv9_new):
	stp x29, x30, [sp, #-16]!
	mov x29, sp
	str x19, [x0, #5400]
	str x20, [x0, #5408]
	str x21, [x0, #5416]
	str x22, [x0, #5424]
	str x23, [x0, #5432]
	str x24, [x0, #5440]
	str x25, [x0, #5448]
	str x26, [x0, #5456]
	str x27, [x0, #5464]
	str x28, [x0, #5472]
	mov x25, x0
	movz x28, #9
30:
	ldr x2, [x25, #5728]
	str x2, [x25, #5040]
	ldr x2, [x25, #5800]
	str x2, [x25, #5128]
	str xzr, [x25, #5216]
	ldr x2, [x25, #5872]
	str x2, [x25, #5304]
	add x25, x25, #8
	sub x28, x28, #1
	cbnz x28, 30b
	str xzr, [x25, #5040]
	str xzr, [x25, #5128]
	str xzr, [x25, #5216]
	str xzr, [x25, #5304]
	movz x1, #1
	str x1, [x0, #5384]
	movz x1, #21
	str x1, [x0, #5392]
31:
	ldr x1, [x0, #5384]
	ldr x2, [x0, #5040]
	ldr x3, [x0, #5128]
	bl SYM(vg_divsteps59_new)
	str x1, [x0, #5384]
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	ldr x2, [x0, #5216]
	ldr x3, [x0, #5304]
	ldr x13, [x0, #5944]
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
	movz x30, #9
32:
	ldr x2, [x25, #5040]
	ldr x3, [x25, #5128]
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
	str x28, [x25, #5032]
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
	str x28, [x25, #5120]
	mov x24, x1
	ldr x2, [x25, #5216]
	ldr x3, [x25, #5304]
	ldr x8, [x25, #5728]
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
	str x1, [x25, #5208]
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
	str x1, [x25, #5296]
	add x25, x25, #8
	sub x30, x30, #1
	cbnz x30, 32b
	ldr x2, [x25, #5040]
	ldr x3, [x25, #5128]
	and x28, x4, x2
	sub x19, x19, x28
	and x28, x5, x3
	sub x19, x19, x28
	extr x28, x19, x23, #59
	str x28, [x25, #5032]
	asr x28, x19, #59
	str x28, [x25, #5040]
	and x28, x6, x2
	sub x20, x20, x28
	and x28, x7, x3
	sub x20, x20, x28
	extr x28, x20, x24, #59
	str x28, [x25, #5120]
	asr x28, x20, #59
	str x28, [x25, #5128]
	ldr x2, [x25, #5216]
	ldr x3, [x25, #5304]
	asr x17, x21, #63
	adds x1, x21, x15
	adc x17, x17, xzr
	mul x26, x4, x2
	madd x26, x5, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #5208]
	str x17, [x25, #5216]
	asr x17, x22, #63
	adds x1, x22, x16
	adc x17, x17, xzr
	mul x26, x6, x2
	madd x26, x7, x3, x26
	asr x27, x26, #63
	adds x1, x1, x26
	adc x17, x17, x27
	str x1, [x25, #5296]
	str x17, [x25, #5304]
	ldr x28, [x0, #5392]
	sub x28, x28, #1
	str x28, [x0, #5392]
	cbnz x28, 31b
	ldr x9, [x0, #5112]
	ldr x2, [x0, #5216]
	eor x2, x2, x9
	ldr x3, [x0, #5224]
	eor x3, x3, x9
	ldr x4, [x0, #5232]
	eor x4, x4, x9
	ldr x5, [x0, #5240]
	eor x5, x5, x9
	ldr x6, [x0, #5248]
	eor x6, x6, x9
	ldr x7, [x0, #5256]
	eor x7, x7, x9
	ldr x8, [x0, #5264]
	eor x8, x8, x9
	ldr x11, [x0, #5272]
	eor x11, x11, x9
	ldr x12, [x0, #5280]
	eor x12, x12, x9
	ldr x13, [x0, #5288]
	eor x13, x13, x9
	subs x2, x2, x9
	sbcs x3, x3, x9
	sbcs x4, x4, x9
	sbcs x5, x5, x9
	sbcs x6, x6, x9
	sbcs x7, x7, x9
	sbcs x8, x8, x9
	sbcs x11, x11, x9
	sbcs x12, x12, x9
	sbcs x13, x13, x9
	ldr x10, [x0, #5728]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #5736]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #5744]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #5752]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #5760]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #5768]
	and x10, x10, x9
	adcs x7, x7, x10
	ldr x10, [x0, #5776]
	and x10, x10, x9
	adcs x8, x8, x10
	ldr x10, [x0, #5784]
	and x10, x10, x9
	adcs x11, x11, x10
	ldr x10, [x0, #5792]
	and x10, x10, x9
	adcs x12, x12, x10
	adc x13, x13, xzr
	asr x9, x13, #63
	ldr x10, [x0, #5728]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #5736]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #5744]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #5752]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #5760]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #5768]
	and x10, x10, x9
	adcs x7, x7, x10
	ldr x10, [x0, #5776]
	and x10, x10, x9
	adcs x8, x8, x10
	ldr x10, [x0, #5784]
	and x10, x10, x9
	adcs x11, x11, x10
	ldr x10, [x0, #5792]
	and x10, x10, x9
	adcs x12, x12, x10
	adc x13, x13, xzr
	ldr x10, [x0, #5728]
	subs x2, x2, x10
	ldr x10, [x0, #5736]
	sbcs x3, x3, x10
	ldr x10, [x0, #5744]
	sbcs x4, x4, x10
	ldr x10, [x0, #5752]
	sbcs x5, x5, x10
	ldr x10, [x0, #5760]
	sbcs x6, x6, x10
	ldr x10, [x0, #5768]
	sbcs x7, x7, x10
	ldr x10, [x0, #5776]
	sbcs x8, x8, x10
	ldr x10, [x0, #5784]
	sbcs x11, x11, x10
	ldr x10, [x0, #5792]
	sbcs x12, x12, x10
	sbc x13, x13, xzr
	asr x9, x13, #63
	ldr x10, [x0, #5728]
	and x10, x10, x9
	adds x2, x2, x10
	ldr x10, [x0, #5736]
	and x10, x10, x9
	adcs x3, x3, x10
	ldr x10, [x0, #5744]
	and x10, x10, x9
	adcs x4, x4, x10
	ldr x10, [x0, #5752]
	and x10, x10, x9
	adcs x5, x5, x10
	ldr x10, [x0, #5760]
	and x10, x10, x9
	adcs x6, x6, x10
	ldr x10, [x0, #5768]
	and x10, x10, x9
	adcs x7, x7, x10
	ldr x10, [x0, #5776]
	and x10, x10, x9
	adcs x8, x8, x10
	ldr x10, [x0, #5784]
	and x10, x10, x9
	adcs x11, x11, x10
	ldr x10, [x0, #5792]
	and x10, x10, x9
	adcs x12, x12, x10
	adc x13, x13, xzr
	str x2, [x0, #2152]
	str x3, [x0, #2160]
	str x4, [x0, #2168]
	str x5, [x0, #2176]
	str x6, [x0, #2184]
	str x7, [x0, #2192]
	str x8, [x0, #2200]
	str x11, [x0, #2208]
	str x12, [x0, #2216]
	ldr x19, [x0, #5400]
	ldr x20, [x0, #5408]
	ldr x21, [x0, #5416]
	ldr x22, [x0, #5424]
	ldr x23, [x0, #5432]
	ldr x24, [x0, #5440]
	ldr x25, [x0, #5448]
	ldr x26, [x0, #5456]
	ldr x27, [x0, #5464]
	ldr x28, [x0, #5472]
	ldp x29, x30, [sp], #16
	ret
