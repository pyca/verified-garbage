.text
.globl call_vg
.p2align 4
# call_vg(fn, ws): runs fn with r3 = ws, saving every nonvolatile register
call_vg:
	mflr 0
	std 0, 16(1)
	stdu 1, -256(1)
	std 14, 32(1)
	std 15, 40(1)
	std 16, 48(1)
	std 17, 56(1)
	std 18, 64(1)
	std 19, 72(1)
	std 20, 80(1)
	std 21, 88(1)
	std 22, 96(1)
	std 23, 104(1)
	std 24, 112(1)
	std 25, 120(1)
	std 26, 128(1)
	std 27, 136(1)
	std 28, 144(1)
	std 29, 152(1)
	std 30, 160(1)
	std 31, 168(1)
	std 2, 24(1)
	mtctr 3
	mr 3, 4
	mr 12, 3
	bctrl
	ld 2, 24(1)
	ld 14, 32(1)
	ld 15, 40(1)
	ld 16, 48(1)
	ld 17, 56(1)
	ld 18, 64(1)
	ld 19, 72(1)
	ld 20, 80(1)
	ld 21, 88(1)
	ld 22, 96(1)
	ld 23, 104(1)
	ld 24, 112(1)
	ld 25, 120(1)
	ld 26, 128(1)
	ld 27, 136(1)
	ld 28, 144(1)
	ld 29, 152(1)
	ld 30, 160(1)
	ld 31, 168(1)
	addi 1, 1, 256
	ld 0, 16(1)
	mtlr 0
	blr
