.text
.p2align 6
.globl vg_ecdh_p521_neon
.p2align 4
vg_ecdh_p521_neon:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v25.2d, x30
	bl vg_p521_ecdh_start
	umov x30, v25.d[0]
	bl vg_p521_ecdh_table58
	ldr x1, [x0, #2296]
	str x1, [x0, #5392]
	ldr x1, [x0, #2304]
	str x1, [x0, #5400]
	ldr x1, [x0, #2312]
	str x1, [x0, #5408]
	ldr x1, [x0, #2320]
	str x1, [x0, #5416]
	ldr x1, [x0, #2328]
	str x1, [x0, #5424]
	ldr x1, [x0, #2336]
	str x1, [x0, #5432]
	ldr x1, [x0, #2344]
	str x1, [x0, #5440]
	ldr x1, [x0, #2352]
	str x1, [x0, #5448]
	ldr x1, [x0, #2360]
	str x1, [x0, #5456]
	ldr x1, [x0, #136]
	str x1, [x0, #5464]
	ldr x1, [x0, #144]
	str x1, [x0, #5472]
	ldr x1, [x0, #152]
	str x1, [x0, #5480]
	ldr x1, [x0, #160]
	str x1, [x0, #5488]
	ldr x1, [x0, #168]
	str x1, [x0, #5496]
	ldr x1, [x0, #176]
	str x1, [x0, #5504]
	ldr x1, [x0, #184]
	str x1, [x0, #5512]
	ldr x1, [x0, #192]
	str x1, [x0, #5520]
	ldr x1, [x0, #200]
	str x1, [x0, #5528]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #5328]
	str x27, [x0, #5336]
	mov v30.d[1], x20
	movz x16, #16, lsl #0
	mov v26.d[0], x16
	bl vg_p521_tback58
	add x27, x0, #1296
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1368
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	subs x10, x10, x1
	sbcs x11, x11, x2
	sbcs x12, x12, x3
	sbcs x13, x13, x4
	sbcs x14, x14, x5
	sbcs x15, x15, x6
	sbcs x19, x19, x7
	sbcs x20, x20, x8
	sbcs x21, x21, x9
	movz x17, #1, lsl #0
	and x16, x1, x17
	subs x16, x16, x17
	csel x1, x1, x10, hs
	csel x2, x2, x11, hs
	csel x3, x3, x12, hs
	csel x4, x4, x13, hs
	csel x5, x5, x14, hs
	csel x6, x6, x15, hs
	csel x7, x7, x19, hs
	csel x8, x8, x20, hs
	csel x9, x9, x21, hs
	extr x9, x9, x8, #9
	extr x8, x8, x7, #9
	extr x7, x7, x6, #9
	extr x6, x6, x5, #9
	extr x5, x5, x4, #9
	extr x4, x4, x3, #9
	extr x3, x3, x2, #9
	extr x2, x2, x1, #9
	lsl x1, x1, #55
	add x27, x0, #1080
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1872
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1944
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	movz x16, #104, lsl #0
	mov v30.d[0], x16
20:
	bl vg_p521_ecdh_digit58
	bl vg_p521_dbl58_neon
	bl vg_p521_dbl58_neon_tail
	bl vg_p521_dbl58_neon
	bl vg_p521_dbl58_neon_tail
	bl vg_p521_dbl58_neon
	bl vg_p521_dbl58_neon_tail
	bl vg_p521_dbl58_neon
	bl vg_p521_dbl58_neon_tail
	bl vg_p521_dbl58_neon
	bl vg_p521_dbl58_neon_tail
	bl vg_p521_madd58_neon_head
	bl vg_p521_madd58_neon
	bl vg_p521_madd58_neon_tail
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 20b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_sqr58
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1296
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #5328]
	ldr x27, [x0, #5336]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5248]
	ldr x9, [x0, #5256]
	ldr x10, [x0, #5264]
	ldr x11, [x0, #5272]
	ldr x12, [x0, #5280]
	ldr x13, [x0, #5288]
	ldr x14, [x0, #5296]
	ldr x15, [x0, #5304]
	ldr x21, [x0, #5312]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5320]
	adds x8, x8, x2
	ldr x2, [x0, #5328]
	adcs x9, x9, x2
	ldr x2, [x0, #5336]
	adcs x10, x10, x2
	ldr x2, [x0, #5344]
	adcs x11, x11, x2
	ldr x2, [x0, #5352]
	adcs x12, x12, x2
	ldr x2, [x0, #5360]
	adcs x13, x13, x2
	ldr x2, [x0, #5368]
	adcs x14, x14, x2
	ldr x2, [x0, #5376]
	adcs x15, x15, x2
	ldr x2, [x0, #5384]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1072]
	str x9, [x0, #1080]
	str x10, [x0, #1088]
	str x11, [x0, #1096]
	str x12, [x0, #1104]
	str x13, [x0, #1112]
	str x14, [x0, #1120]
	str x15, [x0, #1128]
	str x21, [x0, #1136]
	ldr x8, [x0, #5392]
	ldr x9, [x0, #5400]
	ldr x10, [x0, #5408]
	ldr x11, [x0, #5416]
	ldr x12, [x0, #5424]
	ldr x13, [x0, #5432]
	ldr x14, [x0, #5440]
	ldr x15, [x0, #5448]
	ldr x21, [x0, #5456]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5464]
	adds x8, x8, x2
	ldr x2, [x0, #5472]
	adcs x9, x9, x2
	ldr x2, [x0, #5480]
	adcs x10, x10, x2
	ldr x2, [x0, #5488]
	adcs x11, x11, x2
	ldr x2, [x0, #5496]
	adcs x12, x12, x2
	ldr x2, [x0, #5504]
	adcs x13, x13, x2
	ldr x2, [x0, #5512]
	adcs x14, x14, x2
	ldr x2, [x0, #5520]
	adcs x15, x15, x2
	ldr x2, [x0, #5528]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	dup v25.2d, x30
	bl vg_p521_ecdh_finish
	umov x30, v25.d[0]
	add x9, x30, #0
	bl vg_clear_regs_hi
	add x30, x9, #0
	add w0, w0, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

.globl vg_clear_regs_hi
.p2align 4
vg_clear_regs_hi:
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	mov v8.d[1], v31.d[0]
	mov v9.d[1], v31.d[0]
	mov v10.d[1], v31.d[0]
	mov v11.d[1], v31.d[0]
	mov v12.d[1], v31.d[0]
	mov v13.d[1], v31.d[0]
	mov v14.d[1], v31.d[0]
	mov v15.d[1], v31.d[0]
	ret
	.p2align 6
.globl vg_p521_ecdh_finish
.p2align 4
vg_p521_ecdh_finish:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v21.2d, x30
	umov x30, v25.d[0]
	ldr x1, [x0, #64]
	str x1, [x0, #5728]
	ldr x1, [x0, #72]
	str x1, [x0, #5736]
	ldr x1, [x0, #80]
	str x1, [x0, #5744]
	ldr x1, [x0, #88]
	str x1, [x0, #5752]
	ldr x1, [x0, #96]
	str x1, [x0, #5760]
	ldr x1, [x0, #104]
	str x1, [x0, #5768]
	ldr x1, [x0, #112]
	str x1, [x0, #5776]
	ldr x1, [x0, #120]
	str x1, [x0, #5784]
	ldr x1, [x0, #128]
	str x1, [x0, #5792]
	ldr x1, [x0, #1216]
	str x1, [x0, #5800]
	ldr x1, [x0, #1224]
	str x1, [x0, #5808]
	ldr x1, [x0, #1232]
	str x1, [x0, #5816]
	ldr x1, [x0, #1240]
	str x1, [x0, #5824]
	ldr x1, [x0, #1248]
	str x1, [x0, #5832]
	ldr x1, [x0, #1256]
	str x1, [x0, #5840]
	ldr x1, [x0, #1264]
	str x1, [x0, #5848]
	ldr x1, [x0, #1272]
	str x1, [x0, #5856]
	ldr x1, [x0, #1280]
	str x1, [x0, #5864]
	str xzr, [x0, #5872]
	str xzr, [x0, #5880]
	str xzr, [x0, #5888]
	movz x1, #128, lsl #16
	str x1, [x0, #5896]
	str xzr, [x0, #5904]
	str xzr, [x0, #5912]
	str xzr, [x0, #5920]
	str xzr, [x0, #5928]
	str xzr, [x0, #5936]
	movz x1, #1, lsl #0
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl vg_inv9
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #2152, lsl #0
	bl vg_p521_mul_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #352, lsl #0
	bl vg_p521_mul_mod_p
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2368]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2376]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2384]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2392]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2400]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2408]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2416]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2424]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2432]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2376]
	orr x1, x1, x2
	ldr x2, [x0, #2384]
	orr x1, x1, x2
	ldr x2, [x0, #2392]
	orr x1, x1, x2
	ldr x2, [x0, #2400]
	orr x1, x1, x2
	ldr x2, [x0, #2408]
	orr x1, x1, x2
	ldr x2, [x0, #2416]
	orr x1, x1, x2
	ldr x2, [x0, #2424]
	orr x1, x1, x2
	ldr x2, [x0, #2432]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	ldr x2, [x0, #1248]
	orr x1, x1, x2
	ldr x2, [x0, #1256]
	orr x1, x1, x2
	ldr x2, [x0, #1264]
	orr x1, x1, x2
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	ldr x1, [x0, #2584]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #58
	str x1, [x17, #0]
	ldr x1, [x0, #2592]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #50
	str x1, [x17, #0]
	ldr x1, [x0, #2600]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #42
	str x1, [x17, #0]
	ldr x1, [x0, #2608]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #34
	str x1, [x17, #0]
	ldr x1, [x0, #2616]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #26
	str x1, [x17, #0]
	ldr x1, [x0, #2624]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #18
	str x1, [x17, #0]
	ldr x1, [x0, #2632]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #10
	str x1, [x17, #0]
	ldr x1, [x0, #2640]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #2
	str x1, [x17, #0]
	ldr x1, [x0, #2648]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x20, #0]
	strb w1, [x20, #1]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	dup v25.2d, x30
	umov x30, v21.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_mul_mod_p
.p2align 4
vg_p521_mul_mod_p:
	add w1, w1, #0
	add w2, w2, #0
	add w3, w3, #0
	mov v16.d[0], x21
	mov v16.d[1], x22
	mov v17.d[0], x23
	mov v17.d[1], x24
	mov v18.d[0], x25
	mov v18.d[1], x26
	mov v19.d[0], x27
	mov v19.d[1], x19
	mov v20.d[0], x30
	add x30, x0, x1
	add x19, x0, x2
	add x3, x0, x3
	ldr x4, [x3, #0]
	ldr x5, [x3, #8]
	ldr x16, [x3, #16]
	ldr x17, [x3, #24]
	ldr x6, [x3, #32]
	ldr x24, [x3, #40]
	ldr x25, [x3, #48]
	ldr x26, [x3, #56]
	ldr x27, [x3, #64]
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x21, #0, lsl #0
	movz x22, #0, lsl #0
	movz x23, #0, lsl #0
	ldr x1, [x19, #0]
	mul x2, x1, x4
	adds x8, x8, x2
	mul x2, x1, x5
	adcs x9, x9, x2
	mul x2, x1, x16
	adcs x10, x10, x2
	mul x2, x1, x17
	adcs x11, x11, x2
	mul x2, x1, x6
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	mul x2, x1, x26
	adcs x15, x15, x2
	mul x2, x1, x27
	adcs x21, x21, x2
	umulh x2, x1, x27
	adcs x22, x22, x2
	umulh x2, x1, x4
	adds x9, x9, x2
	umulh x2, x1, x5
	adcs x10, x10, x2
	umulh x2, x1, x16
	adcs x11, x11, x2
	umulh x2, x1, x17
	adcs x12, x12, x2
	umulh x2, x1, x6
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adcs x15, x15, x2
	umulh x2, x1, x26
	adcs x21, x21, x2
	adcs x22, x22, x7
	lsl x2, x8, #9
	adds x21, x21, x2
	lsr x2, x8, #55
	adcs x22, x22, x2
	adcs x23, x23, x7
	movz x8, #0, lsl #0
	ldr x1, [x19, #8]
	mul x2, x1, x4
	adds x9, x9, x2
	mul x2, x1, x5
	adcs x10, x10, x2
	mul x2, x1, x16
	adcs x11, x11, x2
	mul x2, x1, x17
	adcs x12, x12, x2
	mul x2, x1, x6
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	mul x2, x1, x26
	adcs x21, x21, x2
	mul x2, x1, x27
	adcs x22, x22, x2
	umulh x2, x1, x27
	adcs x23, x23, x2
	umulh x2, x1, x4
	adds x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x17
	adcs x13, x13, x2
	umulh x2, x1, x6
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adcs x21, x21, x2
	umulh x2, x1, x26
	adcs x22, x22, x2
	adcs x23, x23, x7
	lsl x2, x9, #9
	adds x22, x22, x2
	lsr x2, x9, #55
	adcs x23, x23, x2
	adcs x8, x8, x7
	movz x9, #0, lsl #0
	ldr x1, [x19, #16]
	mul x2, x1, x4
	adds x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x17
	adcs x13, x13, x2
	mul x2, x1, x6
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	mul x2, x1, x26
	adcs x22, x22, x2
	mul x2, x1, x27
	adcs x23, x23, x2
	umulh x2, x1, x27
	adcs x8, x8, x2
	umulh x2, x1, x4
	adds x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	umulh x2, x1, x6
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adcs x22, x22, x2
	umulh x2, x1, x26
	adcs x23, x23, x2
	adcs x8, x8, x7
	lsl x2, x10, #9
	adds x23, x23, x2
	lsr x2, x10, #55
	adcs x8, x8, x2
	adcs x9, x9, x7
	movz x10, #0, lsl #0
	ldr x1, [x19, #24]
	mul x2, x1, x4
	adds x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	mul x2, x1, x6
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x22, x22, x2
	mul x2, x1, x26
	adcs x23, x23, x2
	mul x2, x1, x27
	adcs x8, x8, x2
	umulh x2, x1, x27
	adcs x9, x9, x2
	umulh x2, x1, x4
	adds x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x15, x15, x2
	umulh x2, x1, x6
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x22, x22, x2
	umulh x2, x1, x25
	adcs x23, x23, x2
	umulh x2, x1, x26
	adcs x8, x8, x2
	adcs x9, x9, x7
	lsl x2, x11, #9
	adds x8, x8, x2
	lsr x2, x11, #55
	adcs x9, x9, x2
	adcs x10, x10, x7
	movz x11, #0, lsl #0
	ldr x1, [x19, #32]
	mul x2, x1, x4
	adds x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x15, x15, x2
	mul x2, x1, x6
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x22, x22, x2
	mul x2, x1, x25
	adcs x23, x23, x2
	mul x2, x1, x26
	adcs x8, x8, x2
	mul x2, x1, x27
	adcs x9, x9, x2
	umulh x2, x1, x27
	adcs x10, x10, x2
	umulh x2, x1, x4
	adds x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x17
	adcs x21, x21, x2
	umulh x2, x1, x6
	adcs x22, x22, x2
	umulh x2, x1, x24
	adcs x23, x23, x2
	umulh x2, x1, x25
	adcs x8, x8, x2
	umulh x2, x1, x26
	adcs x9, x9, x2
	adcs x10, x10, x7
	lsl x2, x12, #9
	adds x9, x9, x2
	lsr x2, x12, #55
	adcs x10, x10, x2
	adcs x11, x11, x7
	movz x12, #0, lsl #0
	ldr x1, [x19, #40]
	mul x2, x1, x4
	adds x13, x13, x2
	mul x2, x1, x5
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x17
	adcs x21, x21, x2
	mul x2, x1, x6
	adcs x22, x22, x2
	mul x2, x1, x24
	adcs x23, x23, x2
	mul x2, x1, x25
	adcs x8, x8, x2
	mul x2, x1, x26
	adcs x9, x9, x2
	mul x2, x1, x27
	adcs x10, x10, x2
	umulh x2, x1, x27
	adcs x11, x11, x2
	umulh x2, x1, x4
	adds x14, x14, x2
	umulh x2, x1, x5
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x17
	adcs x22, x22, x2
	umulh x2, x1, x6
	adcs x23, x23, x2
	umulh x2, x1, x24
	adcs x8, x8, x2
	umulh x2, x1, x25
	adcs x9, x9, x2
	umulh x2, x1, x26
	adcs x10, x10, x2
	adcs x11, x11, x7
	lsl x2, x13, #9
	adds x10, x10, x2
	lsr x2, x13, #55
	adcs x11, x11, x2
	adcs x12, x12, x7
	movz x13, #0, lsl #0
	ldr x1, [x19, #48]
	mul x2, x1, x4
	adds x14, x14, x2
	mul x2, x1, x5
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x17
	adcs x22, x22, x2
	mul x2, x1, x6
	adcs x23, x23, x2
	mul x2, x1, x24
	adcs x8, x8, x2
	mul x2, x1, x25
	adcs x9, x9, x2
	mul x2, x1, x26
	adcs x10, x10, x2
	mul x2, x1, x27
	adcs x11, x11, x2
	umulh x2, x1, x27
	adcs x12, x12, x2
	umulh x2, x1, x4
	adds x15, x15, x2
	umulh x2, x1, x5
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x22, x22, x2
	umulh x2, x1, x17
	adcs x23, x23, x2
	umulh x2, x1, x6
	adcs x8, x8, x2
	umulh x2, x1, x24
	adcs x9, x9, x2
	umulh x2, x1, x25
	adcs x10, x10, x2
	umulh x2, x1, x26
	adcs x11, x11, x2
	adcs x12, x12, x7
	lsl x2, x14, #9
	adds x11, x11, x2
	lsr x2, x14, #55
	adcs x12, x12, x2
	adcs x13, x13, x7
	movz x14, #0, lsl #0
	ldr x1, [x19, #56]
	mul x2, x1, x4
	adds x15, x15, x2
	mul x2, x1, x5
	adcs x21, x21, x2
	mul x2, x1, x16
	adcs x22, x22, x2
	mul x2, x1, x17
	adcs x23, x23, x2
	mul x2, x1, x6
	adcs x8, x8, x2
	mul x2, x1, x24
	adcs x9, x9, x2
	mul x2, x1, x25
	adcs x10, x10, x2
	mul x2, x1, x26
	adcs x11, x11, x2
	mul x2, x1, x27
	adcs x12, x12, x2
	umulh x2, x1, x27
	adcs x13, x13, x2
	umulh x2, x1, x4
	adds x21, x21, x2
	umulh x2, x1, x5
	adcs x22, x22, x2
	umulh x2, x1, x16
	adcs x23, x23, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x6
	adcs x9, x9, x2
	umulh x2, x1, x24
	adcs x10, x10, x2
	umulh x2, x1, x25
	adcs x11, x11, x2
	umulh x2, x1, x26
	adcs x12, x12, x2
	adcs x13, x13, x7
	lsl x2, x15, #9
	adds x12, x12, x2
	lsr x2, x15, #55
	adcs x13, x13, x2
	adcs x14, x14, x7
	movz x15, #0, lsl #0
	ldr x1, [x19, #64]
	mul x2, x1, x4
	adds x21, x21, x2
	mul x2, x1, x5
	adcs x22, x22, x2
	mul x2, x1, x16
	adcs x23, x23, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	mul x2, x1, x6
	adcs x9, x9, x2
	mul x2, x1, x24
	adcs x10, x10, x2
	mul x2, x1, x25
	adcs x11, x11, x2
	mul x2, x1, x26
	adcs x12, x12, x2
	mul x2, x1, x27
	adcs x13, x13, x2
	umulh x2, x1, x27
	adcs x14, x14, x2
	umulh x2, x1, x4
	adds x22, x22, x2
	umulh x2, x1, x5
	adcs x23, x23, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x6
	adcs x10, x10, x2
	umulh x2, x1, x24
	adcs x11, x11, x2
	umulh x2, x1, x25
	adcs x12, x12, x2
	umulh x2, x1, x26
	adcs x13, x13, x2
	adcs x14, x14, x7
	lsl x2, x21, #9
	adds x13, x13, x2
	lsr x2, x21, #55
	adcs x14, x14, x2
	adcs x15, x15, x7
	movz x21, #0, lsl #0
	movz x26, #65535, lsl #0
	movk x26, #65535, lsl #16
	movk x26, #65535, lsl #32
	movk x26, #65535, lsl #48
	movz x27, #511, lsl #0
	subs x1, x22, x26
	sbcs x3, x23, x26
	sbcs x4, x8, x26
	sbcs x5, x9, x26
	sbcs x6, x10, x26
	sbcs x16, x11, x26
	sbcs x17, x12, x26
	sbcs x24, x13, x26
	sbcs x25, x14, x27
	sbcs x2, x15, x7
	csel x22, x1, x22, hs
	csel x23, x3, x23, hs
	csel x8, x4, x8, hs
	csel x9, x5, x9, hs
	csel x10, x6, x10, hs
	csel x11, x16, x11, hs
	csel x12, x17, x12, hs
	csel x13, x24, x13, hs
	csel x14, x25, x14, hs
	str x22, [x30, #0]
	str x23, [x30, #8]
	str x8, [x30, #16]
	str x9, [x30, #24]
	str x10, [x30, #32]
	str x11, [x30, #40]
	str x12, [x30, #48]
	str x13, [x30, #56]
	str x14, [x30, #64]
	umov x21, v16.d[0]
	umov x22, v16.d[1]
	umov x23, v17.d[0]
	umov x24, v17.d[1]
	umov x25, v18.d[0]
	umov x26, v18.d[1]
	umov x27, v19.d[0]
	umov x19, v19.d[1]
	umov x30, v20.d[0]
	ret
	.p2align 6
.globl vg_inv9
.p2align 4
vg_inv9:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #5680]
	str x21, [x0, #5688]
	str x22, [x0, #5696]
	str x23, [x0, #5704]
	str x24, [x0, #5712]
	str x25, [x0, #5720]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #21, lsl #0
	ldr x2, [x0, #5728]
	str x2, [x0, #5040]
	ldr x2, [x0, #5736]
	str x2, [x0, #5048]
	ldr x2, [x0, #5744]
	str x2, [x0, #5056]
	ldr x2, [x0, #5752]
	str x2, [x0, #5064]
	ldr x2, [x0, #5760]
	str x2, [x0, #5072]
	ldr x2, [x0, #5768]
	str x2, [x0, #5080]
	ldr x2, [x0, #5776]
	str x2, [x0, #5088]
	ldr x2, [x0, #5784]
	str x2, [x0, #5096]
	ldr x2, [x0, #5792]
	str x2, [x0, #5104]
	str x12, [x0, #5112]
	ldr x2, [x0, #5800]
	str x2, [x0, #5128]
	ldr x2, [x0, #5808]
	str x2, [x0, #5136]
	ldr x2, [x0, #5816]
	str x2, [x0, #5144]
	ldr x2, [x0, #5824]
	str x2, [x0, #5152]
	ldr x2, [x0, #5832]
	str x2, [x0, #5160]
	ldr x2, [x0, #5840]
	str x2, [x0, #5168]
	ldr x2, [x0, #5848]
	str x2, [x0, #5176]
	ldr x2, [x0, #5856]
	str x2, [x0, #5184]
	ldr x2, [x0, #5864]
	str x2, [x0, #5192]
	str x12, [x0, #5200]
	str x12, [x0, #5216]
	str x12, [x0, #5224]
	str x12, [x0, #5232]
	str x12, [x0, #5240]
	str x12, [x0, #5248]
	str x12, [x0, #5256]
	str x12, [x0, #5264]
	str x12, [x0, #5272]
	str x12, [x0, #5280]
	str x12, [x0, #5288]
	ldr x2, [x0, #5872]
	str x2, [x0, #5304]
	ldr x2, [x0, #5880]
	str x2, [x0, #5312]
	ldr x2, [x0, #5888]
	str x2, [x0, #5320]
	ldr x2, [x0, #5896]
	str x2, [x0, #5328]
	ldr x2, [x0, #5904]
	str x2, [x0, #5336]
	ldr x2, [x0, #5912]
	str x2, [x0, #5344]
	ldr x2, [x0, #5920]
	str x2, [x0, #5352]
	ldr x2, [x0, #5928]
	str x2, [x0, #5360]
	ldr x2, [x0, #5936]
	str x2, [x0, #5368]
	str x12, [x0, #5376]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #5040]
	ldr x3, [x0, #5128]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl vg_divsteps59
	umov x30, v31.d[0]
	movz x24, #5032, lsl #0
	add x24, x24, x0
	movz x21, #5120, lsl #0
	add x21, x21, x0
	movz x22, #10, lsl #0
	mov v31.d[0], x30
	bl vg_inv_fg
	umov x30, v31.d[0]
	str x1, [x0, #5384]
	movz x21, #5296, lsl #0
	add x21, x21, x0
	movz x1, #5728, lsl #0
	add x1, x1, x0
	movz x22, #9, lsl #0
	ldr x8, [x0, #5944]
	movz x24, #5208, lsl #0
	add x0, x0, x24
	mov v31.d[0], x30
	bl vg_inv_ab
	umov x30, v31.d[0]
	movz x17, #5280, lsl #0
	sub x0, x0, x17
	ldr x1, [x0, #5384]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #5288]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5728]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5736]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5744]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5752]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5760]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5768]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	ldr x2, [x0, #5776]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5272]
	ldr x2, [x0, #5784]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5272]
	ldr x3, [x0, #5280]
	ldr x2, [x0, #5792]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5280]
	ldr x3, [x0, #5288]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #5288]
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5728]
	subs x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5736]
	sbcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5744]
	sbcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5752]
	sbcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5760]
	sbcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5768]
	sbcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	ldr x2, [x0, #5776]
	sbcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5272]
	ldr x2, [x0, #5784]
	sbcs x3, x3, x2
	str x3, [x0, #5272]
	ldr x3, [x0, #5280]
	ldr x2, [x0, #5792]
	sbcs x3, x3, x2
	str x3, [x0, #5280]
	ldr x3, [x0, #5288]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #5288]
	ldr x3, [x0, #5288]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5728]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5736]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5744]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5752]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5760]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5768]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	ldr x2, [x0, #5776]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5272]
	ldr x2, [x0, #5784]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5272]
	ldr x3, [x0, #5280]
	ldr x2, [x0, #5792]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5280]
	ldr x3, [x0, #5288]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #5288]
	str x12, [x0, #5128]
	str x12, [x0, #5136]
	str x12, [x0, #5144]
	str x12, [x0, #5152]
	str x12, [x0, #5160]
	str x12, [x0, #5168]
	str x12, [x0, #5176]
	str x12, [x0, #5184]
	str x12, [x0, #5192]
	movz x7, #0, lsl #0
	ldr x8, [x0, #5128]
	ldr x9, [x0, #5136]
	ldr x10, [x0, #5144]
	ldr x11, [x0, #5152]
	ldr x12, [x0, #5160]
	ldr x13, [x0, #5168]
	ldr x14, [x0, #5176]
	ldr x15, [x0, #5184]
	ldr x21, [x0, #5192]
	ldr x2, [x0, #5216]
	subs x8, x8, x2
	ldr x2, [x0, #5224]
	sbcs x9, x9, x2
	ldr x2, [x0, #5232]
	sbcs x10, x10, x2
	ldr x2, [x0, #5240]
	sbcs x11, x11, x2
	ldr x2, [x0, #5248]
	sbcs x12, x12, x2
	ldr x2, [x0, #5256]
	sbcs x13, x13, x2
	ldr x2, [x0, #5264]
	sbcs x14, x14, x2
	ldr x2, [x0, #5272]
	sbcs x15, x15, x2
	ldr x2, [x0, #5280]
	sbcs x21, x21, x2
	sbc x17, x7, x7
	ldr x2, [x0, #5728]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #5736]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #5744]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #5752]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #5760]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #5768]
	and x2, x2, x17
	adcs x13, x13, x2
	ldr x2, [x0, #5776]
	and x2, x2, x17
	adcs x14, x14, x2
	ldr x2, [x0, #5784]
	and x2, x2, x17
	adcs x15, x15, x2
	ldr x2, [x0, #5792]
	and x2, x2, x17
	adcs x21, x21, x2
	str x8, [x0, #2152]
	str x9, [x0, #2160]
	str x10, [x0, #2168]
	str x11, [x0, #2176]
	str x12, [x0, #2184]
	str x13, [x0, #2192]
	str x14, [x0, #2200]
	str x15, [x0, #2208]
	str x21, [x0, #2216]
	movz x12, #0, lsl #0
	ldr x3, [x0, #5112]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #5216]
	ldr x2, [x0, #2152]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2152]
	ldr x1, [x0, #5224]
	ldr x2, [x0, #2160]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2160]
	ldr x1, [x0, #5232]
	ldr x2, [x0, #2168]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2168]
	ldr x1, [x0, #5240]
	ldr x2, [x0, #2176]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #5248]
	ldr x2, [x0, #2184]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2184]
	ldr x1, [x0, #5256]
	ldr x2, [x0, #2192]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2192]
	ldr x1, [x0, #5264]
	ldr x2, [x0, #2200]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2200]
	ldr x1, [x0, #5272]
	ldr x2, [x0, #2208]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2208]
	ldr x1, [x0, #5280]
	ldr x2, [x0, #2216]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2216]
	ldr x19, [x0, #5680]
	ldr x21, [x0, #5688]
	ldr x22, [x0, #5696]
	ldr x23, [x0, #5704]
	ldr x24, [x0, #5712]
	ldr x25, [x0, #5720]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_inv_ab
.p2align 4
vg_inv_ab:
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ldr x2, [x0, #8]
	ldr x3, [x21, #8]
	mul x24, x4, x2
	madd x24, x5, x3, x24
	mul x24, x24, x8
	mul x25, x6, x2
	madd x25, x7, x3, x25
	mul x25, x25, x8
	movz x15, #0, lsl #0
	movz x23, #0, lsl #0
20:
	ldr x2, [x0, #8]
	ldr x3, [x21, #8]
	mul x8, x4, x2
	umulh x16, x4, x2
	and x17, x2, x9
	sub x16, x16, x17
	mul x17, x5, x3
	adds x8, x8, x17
	umulh x17, x5, x3
	adc x16, x16, x17
	and x17, x3, x10
	sub x16, x16, x17
	asr x17, x13, #63
	adds x8, x8, x13
	adc x13, x16, x17
	ldr x17, [x1, #0]
	mul x16, x24, x17
	umulh x17, x24, x17
	adds x16, x16, x15
	csinc x17, x17, x17, lo
	adds x8, x8, x16
	csinc x15, x17, x17, lo
	str x8, [x0, #0]
	mul x8, x6, x2
	umulh x16, x6, x2
	and x17, x2, x11
	sub x16, x16, x17
	mul x17, x7, x3
	adds x8, x8, x17
	umulh x17, x7, x3
	adc x16, x16, x17
	and x17, x3, x12
	sub x16, x16, x17
	asr x17, x14, #63
	adds x8, x8, x14
	adc x14, x16, x17
	ldr x17, [x1, #0]
	mul x16, x25, x17
	umulh x17, x25, x17
	adds x16, x16, x23
	csinc x17, x17, x17, lo
	adds x8, x8, x16
	csinc x23, x17, x17, lo
	str x8, [x21, #0]
	add x0, x0, #8
	add x21, x21, #8
	add x1, x1, #8
	sub x22, x22, #1
	cbnz x22, 20b
	ldr x2, [x0, #8]
	ldr x3, [x21, #8]
	mul x8, x4, x2
	madd x8, x5, x3, x8
	add x8, x8, x13
	asr x16, x8, #63
	adds x8, x8, x15
	csinc x16, x16, x16, lo
	str x8, [x0, #0]
	str x16, [x0, #8]
	mul x8, x6, x2
	madd x8, x7, x3, x8
	add x8, x8, x14
	asr x16, x8, #63
	adds x8, x8, x23
	csinc x16, x16, x16, lo
	str x8, [x21, #0]
	str x16, [x21, #8]
	ret
	.p2align 6
.globl vg_inv_fg
.p2align 4
vg_inv_fg:
	asr x9, x4, #63
	asr x10, x5, #63
	asr x11, x6, #63
	asr x12, x7, #63
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
20:
	ldr x2, [x24, #8]
	ldr x3, [x21, #8]
	mul x8, x4, x2
	umulh x16, x4, x2
	and x17, x2, x9
	sub x16, x16, x17
	mul x17, x5, x3
	adds x8, x8, x17
	umulh x17, x5, x3
	adc x16, x16, x17
	and x17, x3, x10
	sub x16, x16, x17
	asr x17, x13, #63
	adds x8, x8, x13
	adc x13, x16, x17
	extr x17, x8, x15, #59
	str x17, [x24, #0]
	mov x15, x8
	mul x8, x6, x2
	umulh x16, x6, x2
	and x17, x2, x11
	sub x16, x16, x17
	mul x17, x7, x3
	adds x8, x8, x17
	umulh x17, x7, x3
	adc x16, x16, x17
	and x17, x3, x12
	sub x16, x16, x17
	asr x17, x14, #63
	adds x8, x8, x14
	adc x14, x16, x17
	extr x17, x8, x23, #59
	str x17, [x21, #0]
	mov x23, x8
	add x24, x24, #8
	add x21, x21, #8
	sub x22, x22, #1
	cbnz x22, 20b
	asr x17, x15, #59
	str x17, [x24, #0]
	asr x17, x23, #59
	str x17, [x21, #0]
	ret
	.p2align 6
.globl vg_divsteps59
.p2align 4
vg_divsteps59:
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	movz x12, #1, lsl #0
	sub x1, x12, x1
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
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
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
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
	mul x16, x10, x4
	mul x12, x11, x6
	madd x4, x8, x4, x12
	madd x6, x9, x6, x16
	mul x16, x10, x5
	mul x12, x11, x7
	madd x5, x8, x5, x12
	madd x7, x9, x7, x16
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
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
	mul x16, x10, x4
	mul x12, x11, x6
	madd x4, x8, x4, x12
	madd x6, x9, x6, x16
	mul x16, x10, x5
	mul x12, x11, x7
	madd x5, x8, x5, x12
	madd x7, x9, x7, x16
	and x8, x2, #0x7fff
	and x9, x3, #0x7fff
	orr x8, x8, #0x80000000
	orr x9, x9, #0x800000000000
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x4
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x8
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x10
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x20
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x40
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x80
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x100
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x200
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x400
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x800
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, #0x1000
	csel x10, x10, x9, ne
	ccmp x1, #2, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, #0x2000
	csel x9, x9, x10, ne
	ccmp x1, #2, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	sub x12, x1, #2
	csneg x1, x12, x1, pl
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
	mul x16, x9, x4
	mul x12, x11, x6
	madd x4, x8, x4, x12
	madd x6, x10, x6, x16
	mul x16, x9, x5
	mul x12, x11, x7
	madd x5, x8, x5, x12
	madd x7, x10, x7, x16
	movz x12, #1, lsl #0
	sub x1, x12, x1
	ret
	.p2align 6
.globl vg_p521_sqr58
.p2align 4
vg_p521_sqr58:
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
.globl vg_p521_madd58_neon_tail
.p2align 4
vg_p521_madd58_neon_tail:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
	bl vg_p521_mul58_add
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_mul58_add
.p2align 4
vg_p521_mul58_add:
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
.globl vg_p521_madd58_neon
.p2align 4
vg_p521_madd58_neon:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str q8, [x0, #1744]
	str q9, [x0, #1760]
	str q10, [x0, #1776]
	str q11, [x0, #1792]
	str q12, [x0, #1808]
	str q13, [x0, #1824]
	str q14, [x0, #1840]
	str q15, [x0, #1856]
	movi v29.2d, #0
	not v29.16b, v29.16b
	ushr v29.2d, v29.2d, #6
	ushr v31.2d, v29.2d, #29
	shl v29.2d, v29.2d, #2
	movz x16, #4, lsl #0
	movi v28.2d, #0
	mov v28.d[0], x16
	sub v28.2d, v29.2d, v28.2d
	str q28, [x0, #1728]
	ldr q9, [x0, #432]
	ldr q10, [x0, #928]
	ldr q11, [x0, #944]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #448]
	ldr q10, [x0, #944]
	ldr q11, [x0, #960]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #464]
	ldr q10, [x0, #960]
	ldr q11, [x0, #976]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #480]
	ldr q10, [x0, #976]
	ldr q11, [x0, #992]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #496]
	ldr q10, [x0, #992]
	ldr q11, [x0, #1008]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #496]
	ldr q11, [x0, #512]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #496]
	ldr q11, [x0, #512]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #512]
	ldr q11, [x0, #528]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #512]
	ldr q11, [x0, #528]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #528]
	ldr q11, [x0, #544]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #528]
	ldr q11, [x0, #544]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #544]
	ldr q11, [x0, #560]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #544]
	ldr q11, [x0, #560]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #560]
	ldr q11, [x0, #576]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #560]
	ldr q11, [x0, #576]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x9, x30, #0
	bl vg_p521_mul58_neon_core
	add x30, x9, #0
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	str q27, [x0, #576]
	str q28, [x0, #720]
	zip1 v27.2d, v4.2d, v6.2d
	zip2 v28.2d, v4.2d, v6.2d
	str q27, [x0, #592]
	str q28, [x0, #736]
	zip1 v27.2d, v8.2d, v19.2d
	zip2 v28.2d, v8.2d, v19.2d
	str q27, [x0, #608]
	str q28, [x0, #752]
	zip1 v27.2d, v21.2d, v23.2d
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #624]
	str q28, [x0, #768]
	zip1 v27.2d, v25.2d, v25.2d
	zip2 v28.2d, v25.2d, v25.2d
	str q27, [x0, #640]
	str q28, [x0, #784]
	ldr q9, [x0, #720]
	ldr q12, [x0, #1728]
	add v9.2d, v9.2d, v12.2d
	ldr q12, [x0, #288]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #432]
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #304]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #448]
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #320]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #464]
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #336]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #480]
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #352]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #496]
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #720]
	ldr q12, [x0, #1728]
	add v9.2d, v9.2d, v12.2d
	ldr q12, [x0, #288]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #720]
	ldr q12, [x0, #1728]
	add v10.2d, v10.2d, v12.2d
	ldr q12, [x0, #288]
	sub v10.2d, v10.2d, v12.2d
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #304]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #736]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #304]
	sub v10.2d, v10.2d, v12.2d
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #320]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #752]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #320]
	sub v10.2d, v10.2d, v12.2d
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #336]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #768]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #336]
	sub v10.2d, v10.2d, v12.2d
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #352]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #784]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #352]
	sub v10.2d, v10.2d, v12.2d
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x9, x30, #0
	bl vg_p521_mul58_neon_core
	add x30, x9, #0
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	str q27, [x0, #864]
	str q28, [x0, #432]
	zip1 v27.2d, v4.2d, v6.2d
	zip2 v28.2d, v4.2d, v6.2d
	str q27, [x0, #880]
	str q28, [x0, #448]
	zip1 v27.2d, v8.2d, v19.2d
	zip2 v28.2d, v8.2d, v19.2d
	str q27, [x0, #896]
	str q28, [x0, #464]
	zip1 v27.2d, v21.2d, v23.2d
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #912]
	str q28, [x0, #480]
	zip1 v27.2d, v25.2d, v25.2d
	zip2 v28.2d, v25.2d, v25.2d
	str q27, [x0, #928]
	str q28, [x0, #496]
	ldr q9, [x0, #720]
	ldr q12, [x0, #1728]
	add v9.2d, v9.2d, v12.2d
	ldr q12, [x0, #288]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #288]
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #304]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #304]
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #320]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #320]
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #336]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #336]
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	add v9.2d, v9.2d, v29.2d
	ldr q12, [x0, #352]
	sub v9.2d, v9.2d, v12.2d
	ldr q10, [x0, #352]
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #864]
	ldr q10, [x0, #864]
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #880]
	ldr q10, [x0, #880]
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #896]
	ldr q10, [x0, #896]
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #912]
	ldr q10, [x0, #912]
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #928]
	ldr q10, [x0, #928]
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x30, #0
	bl vg_p521_mul58_neon_scalar
	add x30, x27, #0
	ldr q9, [x0, #352]
	ldr q11, [x0, #368]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #352]
	ldr q11, [x0, #368]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #368]
	ldr q11, [x0, #384]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #368]
	ldr q11, [x0, #384]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #384]
	ldr q11, [x0, #400]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #384]
	ldr q11, [x0, #400]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #400]
	ldr q11, [x0, #416]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #400]
	ldr q11, [x0, #416]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #416]
	ldr q11, [x0, #432]
	ext v9.16b, v9.16b, v11.16b, #8
	ldr q10, [x0, #416]
	ldr q11, [x0, #432]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #720]
	ldr q10, [x0, #720]
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	ldr q10, [x0, #736]
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	ldr q10, [x0, #752]
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	ldr q10, [x0, #768]
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	ldr q10, [x0, #784]
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #288
	add x10, x1, x1
	ext v9.16b, v8.16b, v0.16b, #8
	ext v10.16b, v0.16b, v1.16b, #8
	add x11, x2, x2
	ext v11.16b, v1.16b, v2.16b, #8
	ext v12.16b, v2.16b, v3.16b, #8
	add x12, x3, x3
	ext v13.16b, v3.16b, v4.16b, #8
	ext v14.16b, v4.16b, v5.16b, #8
	add x13, x4, x4
	ext v15.16b, v5.16b, v6.16b, #8
	ext v16.16b, v6.16b, v7.16b, #8
	add x14, x5, x5
	ext v17.16b, v7.16b, v8.16b, #8
	ldr q27, [x0, #1152]
	add x15, x6, x6
	umull v18.2d, v27.2s, v0.2s
	umull v19.2d, v27.2s, v10.2s
	add x19, x7, x7
	umull v20.2d, v27.2s, v1.2s
	add x20, x8, x8
	umull v21.2d, v27.2s, v11.2s
	umull v22.2d, v27.2s, v2.2s
	add x21, x9, x9
	umull v23.2d, v27.2s, v12.2s
	umull v24.2d, v27.2s, v3.2s
	mul x22, x11, x21
	umull v25.2d, v27.2s, v13.2s
	umull v26.2d, v27.2s, v4.2s
	umulh x23, x11, x21
	umlal2 v19.2d, v27.4s, v9.4s
	umlal2 v20.2d, v27.4s, v0.4s
	mul x24, x12, x20
	umlal2 v21.2d, v27.4s, v10.4s
	umlal2 v22.2d, v27.4s, v1.4s
	umulh x17, x12, x20
	umlal2 v23.2d, v27.4s, v11.4s
	umlal2 v24.2d, v27.4s, v2.4s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v12.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v3.4s
	ldr q27, [x0, #1296]
	mul x24, x13, x19
	umlal2 v18.2d, v27.4s, v8.4s
	ldr q27, [x0, #1168]
	umulh x17, x13, x19
	umlal v20.2d, v27.2s, v0.2s
	umlal v21.2d, v27.2s, v10.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v1.2s
	umlal v23.2d, v27.2s, v11.2s
	adc x23, x23, x17
	umlal v24.2d, v27.2s, v2.2s
	umlal v25.2d, v27.2s, v12.2s
	mul x24, x14, x15
	umlal v26.2d, v27.2s, v3.2s
	umulh x17, x14, x15
	umlal2 v21.2d, v27.4s, v9.4s
	umlal2 v22.2d, v27.4s, v0.4s
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v10.4s
	umlal2 v24.2d, v27.4s, v1.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v11.4s
	umlal2 v26.2d, v27.4s, v2.4s
	mul x24, x1, x1
	ldr q27, [x0, #1312]
	umlal v18.2d, v27.2s, v8.2s
	umulh x17, x1, x1
	umlal v19.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v7.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v17.4s
	umlal2 v20.2d, v27.4s, v8.4s
	adc x23, x23, x17
	ldr q27, [x0, #1184]
	ldr x16, [x0, #864]
	umlal v22.2d, v27.2s, v0.2s
	umlal v23.2d, v27.2s, v10.2s
	movz x17, #0, lsl #0
	umlal v24.2d, v27.2s, v1.2s
	umlal v25.2d, v27.2s, v11.2s
	adds x22, x22, x16
	umlal v26.2d, v27.2s, v2.2s
	umlal2 v23.2d, v27.4s, v9.4s
	adc x23, x23, x17
	umlal2 v24.2d, v27.4s, v0.4s
	umlal2 v25.2d, v27.4s, v10.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v26.2d, v27.4s, v1.4s
	ldr q27, [x0, #1328]
	extr x25, x23, x22, #58
	umlal v18.2d, v27.2s, v7.2s
	umlal v19.2d, v27.2s, v17.2s
	str x16, [x0, #288]
	umlal v20.2d, v27.2s, v8.2s
	lsr x26, x23, #58
	umlal v21.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v6.4s
	mul x22, x10, x2
	umlal2 v19.2d, v27.4s, v16.4s
	umlal2 v20.2d, v27.4s, v7.4s
	umulh x23, x10, x2
	umlal2 v21.2d, v27.4s, v17.4s
	umlal2 v22.2d, v27.4s, v8.4s
	mul x24, x12, x21
	ldr q27, [x0, #1200]
	umlal v24.2d, v27.2s, v0.2s
	umulh x17, x12, x21
	umlal v25.2d, v27.2s, v10.2s
	umlal v26.2d, v27.2s, v1.2s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v9.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v0.4s
	ldr q27, [x0, #1344]
	mul x24, x13, x20
	umlal v18.2d, v27.2s, v6.2s
	umlal v19.2d, v27.2s, v16.2s
	umulh x17, x13, x20
	umlal v20.2d, v27.2s, v7.2s
	umlal v21.2d, v27.2s, v17.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v8.2s
	umlal v23.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v18.2d, v27.4s, v5.4s
	umlal2 v19.2d, v27.4s, v15.4s
	mul x24, x14, x19
	umlal2 v20.2d, v27.4s, v6.4s
	umlal2 v21.2d, v27.4s, v16.4s
	umulh x17, x14, x19
	umlal2 v22.2d, v27.4s, v7.4s
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v17.4s
	umlal2 v24.2d, v27.4s, v8.4s
	adc x23, x23, x17
	ldr q27, [x0, #1216]
	umlal v26.2d, v27.2s, v0.2s
	mul x24, x15, x6
	ldr q27, [x0, #1360]
	umlal v18.2d, v27.2s, v5.2s
	umulh x17, x15, x6
	umlal v19.2d, v27.2s, v15.2s
	umlal v20.2d, v27.2s, v6.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v16.2s
	umlal v22.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umlal v23.2d, v27.2s, v17.2s
	umlal v24.2d, v27.2s, v8.2s
	ldr x16, [x0, #872]
	umlal v25.2d, v27.2s, v9.2s
	movz x17, #0, lsl #0
	umlal2 v18.2d, v27.4s, v4.4s
	umlal2 v19.2d, v27.4s, v14.4s
	adds x22, x22, x16
	umlal2 v20.2d, v27.4s, v5.4s
	umlal2 v21.2d, v27.4s, v15.4s
	adc x23, x23, x17
	umlal2 v22.2d, v27.4s, v6.4s
	umlal2 v23.2d, v27.4s, v16.4s
	adds x22, x22, x25
	umlal2 v24.2d, v27.4s, v7.4s
	umlal2 v25.2d, v27.4s, v17.4s
	adc x23, x23, x26
	umlal2 v26.2d, v27.4s, v8.4s
	ldr q27, [x0, #1376]
	and x16, x22, #0x3ffffffffffffff
	umlal v18.2d, v27.2s, v4.2s
	extr x25, x23, x22, #58
	umlal v19.2d, v27.2s, v14.2s
	umlal v20.2d, v27.2s, v5.2s
	str x16, [x0, #296]
	umlal v21.2d, v27.2s, v15.2s
	umlal v22.2d, v27.2s, v6.2s
	lsr x26, x23, #58
	umlal v23.2d, v27.2s, v16.2s
	umlal v24.2d, v27.2s, v7.2s
	mul x22, x10, x3
	umlal v25.2d, v27.2s, v17.2s
	umlal v26.2d, v27.2s, v8.2s
	umulh x23, x10, x3
	umlal2 v18.2d, v27.4s, v3.4s
	umlal2 v19.2d, v27.4s, v13.4s
	mul x24, x13, x21
	umlal2 v20.2d, v27.4s, v4.4s
	umlal2 v21.2d, v27.4s, v14.4s
	umulh x17, x13, x21
	umlal2 v22.2d, v27.4s, v5.4s
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v15.4s
	umlal2 v24.2d, v27.4s, v6.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v16.4s
	umlal2 v26.2d, v27.4s, v7.4s
	mul x24, x14, x20
	ldr q27, [x0, #1392]
	umlal v18.2d, v27.2s, v3.2s
	umulh x17, x14, x20
	umlal v19.2d, v27.2s, v13.2s
	umlal v20.2d, v27.2s, v4.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v14.2s
	umlal v22.2d, v27.2s, v5.2s
	adc x23, x23, x17
	umlal v23.2d, v27.2s, v15.2s
	umlal v24.2d, v27.2s, v6.2s
	mul x24, x15, x19
	umlal v25.2d, v27.2s, v16.2s
	umulh x17, x15, x19
	umlal v26.2d, v27.2s, v7.2s
	umlal2 v18.2d, v27.4s, v2.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v12.4s
	umlal2 v20.2d, v27.4s, v3.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v13.4s
	umlal2 v22.2d, v27.4s, v4.4s
	mul x24, x2, x2
	umlal2 v23.2d, v27.4s, v14.4s
	umlal2 v24.2d, v27.4s, v5.4s
	umulh x17, x2, x2
	umlal2 v25.2d, v27.4s, v15.4s
	umlal2 v26.2d, v27.4s, v6.4s
	adds x22, x22, x24
	ldr q27, [x0, #1408]
	adc x23, x23, x17
	umlal v18.2d, v27.2s, v2.2s
	umlal v19.2d, v27.2s, v12.2s
	ldr x16, [x0, #880]
	umlal v20.2d, v27.2s, v3.2s
	umlal v21.2d, v27.2s, v13.2s
	movz x17, #0, lsl #0
	umlal v22.2d, v27.2s, v4.2s
	umlal v23.2d, v27.2s, v14.2s
	adds x22, x22, x16
	umlal v24.2d, v27.2s, v5.2s
	umlal v25.2d, v27.2s, v15.2s
	adc x23, x23, x17
	umlal v26.2d, v27.2s, v6.2s
	umlal2 v18.2d, v27.4s, v1.4s
	adds x22, x22, x25
	umlal2 v19.2d, v27.4s, v11.4s
	umlal2 v20.2d, v27.4s, v2.4s
	adc x23, x23, x26
	umlal2 v21.2d, v27.4s, v12.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v22.2d, v27.4s, v3.4s
	umlal2 v23.2d, v27.4s, v13.4s
	extr x25, x23, x22, #58
	umlal2 v24.2d, v27.4s, v4.4s
	umlal2 v25.2d, v27.4s, v14.4s
	str x16, [x0, #304]
	umlal2 v26.2d, v27.4s, v5.4s
	ldr q27, [x0, #1424]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v1.2s
	umlal v19.2d, v27.2s, v11.2s
	mul x22, x10, x4
	umlal v20.2d, v27.2s, v2.2s
	umlal v21.2d, v27.2s, v12.2s
	umulh x23, x10, x4
	umlal v22.2d, v27.2s, v3.2s
	umlal v23.2d, v27.2s, v13.2s
	mul x24, x11, x3
	umlal v24.2d, v27.2s, v4.2s
	umulh x17, x11, x3
	umlal v25.2d, v27.2s, v14.2s
	umlal v26.2d, v27.2s, v5.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v0.4s
	umlal2 v19.2d, v27.4s, v10.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v1.4s
	umlal2 v21.2d, v27.4s, v11.4s
	mul x24, x14, x21
	umlal2 v22.2d, v27.4s, v2.4s
	umlal2 v23.2d, v27.4s, v12.4s
	umulh x17, x14, x21
	umlal2 v24.2d, v27.4s, v3.4s
	umlal2 v25.2d, v27.4s, v13.4s
	adds x22, x22, x24
	umlal2 v26.2d, v27.4s, v4.4s
	adc x23, x23, x17
	str q18, [x0, #1584]
	str q19, [x0, #1600]
	mul x24, x15, x20
	str q20, [x0, #1616]
	str q21, [x0, #1632]
	umulh x17, x15, x20
	str q22, [x0, #1648]
	str q23, [x0, #1664]
	adds x22, x22, x24
	str q24, [x0, #1680]
	str q25, [x0, #1696]
	adc x23, x23, x17
	str q26, [x0, #1712]
	ldr q27, [x0, #1152]
	mul x24, x19, x7
	umull v18.2d, v27.2s, v14.2s
	umull v19.2d, v27.2s, v5.2s
	umulh x17, x19, x7
	umull v20.2d, v27.2s, v15.2s
	adds x22, x22, x24
	umull v21.2d, v27.2s, v6.2s
	umull v22.2d, v27.2s, v16.2s
	adc x23, x23, x17
	umull v23.2d, v27.2s, v7.2s
	umull v24.2d, v27.2s, v17.2s
	ldr x16, [x0, #888]
	umull v25.2d, v27.2s, v8.2s
	umull v26.2d, v27.2s, v9.2s
	movz x17, #0, lsl #0
	umlal2 v18.2d, v27.4s, v13.4s
	umlal2 v19.2d, v27.4s, v4.4s
	adds x22, x22, x16
	umlal2 v20.2d, v27.4s, v14.4s
	umlal2 v21.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v22.2d, v27.4s, v15.4s
	umlal2 v23.2d, v27.4s, v6.4s
	adds x22, x22, x25
	umlal2 v24.2d, v27.4s, v16.4s
	adc x23, x23, x26
	umlal2 v25.2d, v27.4s, v7.4s
	umlal2 v26.2d, v27.4s, v17.4s
	and x16, x22, #0x3ffffffffffffff
	ldr q27, [x0, #1168]
	umlal v18.2d, v27.2s, v13.2s
	extr x25, x23, x22, #58
	umlal v19.2d, v27.2s, v4.2s
	umlal v20.2d, v27.2s, v14.2s
	str x16, [x0, #312]
	umlal v21.2d, v27.2s, v5.2s
	umlal v22.2d, v27.2s, v15.2s
	lsr x26, x23, #58
	umlal v23.2d, v27.2s, v6.2s
	umlal v24.2d, v27.2s, v16.2s
	mul x22, x10, x5
	umlal v25.2d, v27.2s, v7.2s
	umulh x23, x10, x5
	umlal v26.2d, v27.2s, v17.2s
	umlal2 v18.2d, v27.4s, v12.4s
	mul x24, x11, x4
	umlal2 v19.2d, v27.4s, v3.4s
	umlal2 v20.2d, v27.4s, v13.4s
	umulh x17, x11, x4
	umlal2 v21.2d, v27.4s, v4.4s
	umlal2 v22.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v5.4s
	umlal2 v24.2d, v27.4s, v15.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v6.4s
	umlal2 v26.2d, v27.4s, v16.4s
	mul x24, x15, x21
	ldr q27, [x0, #1184]
	umlal v18.2d, v27.2s, v12.2s
	umulh x17, x15, x21
	umlal v19.2d, v27.2s, v3.2s
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v13.2s
	umlal v21.2d, v27.2s, v4.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v14.2s
	umlal v23.2d, v27.2s, v5.2s
	mul x24, x19, x20
	umlal v24.2d, v27.2s, v15.2s
	umlal v25.2d, v27.2s, v6.2s
	umulh x17, x19, x20
	umlal v26.2d, v27.2s, v16.2s
	umlal2 v18.2d, v27.4s, v11.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v2.4s
	umlal2 v20.2d, v27.4s, v12.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v3.4s
	mul x24, x3, x3
	umlal2 v22.2d, v27.4s, v13.4s
	umlal2 v23.2d, v27.4s, v4.4s
	umulh x17, x3, x3
	umlal2 v24.2d, v27.4s, v14.4s
	umlal2 v25.2d, v27.4s, v5.4s
	adds x22, x22, x24
	umlal2 v26.2d, v27.4s, v15.4s
	ldr q27, [x0, #1200]
	adc x23, x23, x17
	umlal v18.2d, v27.2s, v11.2s
	umlal v19.2d, v27.2s, v2.2s
	ldr x16, [x0, #896]
	umlal v20.2d, v27.2s, v12.2s
	umlal v21.2d, v27.2s, v3.2s
	movz x17, #0, lsl #0
	umlal v22.2d, v27.2s, v13.2s
	umlal v23.2d, v27.2s, v4.2s
	adds x22, x22, x16
	umlal v24.2d, v27.2s, v14.2s
	adc x23, x23, x17
	umlal v25.2d, v27.2s, v5.2s
	umlal v26.2d, v27.2s, v15.2s
	adds x22, x22, x25
	umlal2 v18.2d, v27.4s, v10.4s
	umlal2 v19.2d, v27.4s, v1.4s
	adc x23, x23, x26
	umlal2 v20.2d, v27.4s, v11.4s
	umlal2 v21.2d, v27.4s, v2.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v22.2d, v27.4s, v12.4s
	umlal2 v23.2d, v27.4s, v3.4s
	extr x25, x23, x22, #58
	umlal2 v24.2d, v27.4s, v13.4s
	umlal2 v25.2d, v27.4s, v4.4s
	str x16, [x0, #320]
	umlal2 v26.2d, v27.4s, v14.4s
	ldr q27, [x0, #1216]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v10.2s
	mul x22, x10, x6
	umlal v19.2d, v27.2s, v1.2s
	umlal v20.2d, v27.2s, v11.2s
	umulh x23, x10, x6
	umlal v21.2d, v27.2s, v2.2s
	umlal v22.2d, v27.2s, v12.2s
	mul x24, x11, x5
	umlal v23.2d, v27.2s, v3.2s
	umlal v24.2d, v27.2s, v13.2s
	umulh x17, x11, x5
	umlal v25.2d, v27.2s, v4.2s
	umlal v26.2d, v27.2s, v14.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v9.4s
	umlal2 v19.2d, v27.4s, v0.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v10.4s
	mul x24, x12, x4
	umlal2 v21.2d, v27.4s, v1.4s
	umlal2 v22.2d, v27.4s, v11.4s
	umulh x17, x12, x4
	umlal2 v23.2d, v27.4s, v2.4s
	umlal2 v24.2d, v27.4s, v12.4s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v3.4s
	umlal2 v26.2d, v27.4s, v13.4s
	adc x23, x23, x17
	ldr q27, [x0, #1232]
	umlal v19.2d, v27.2s, v0.2s
	mul x24, x19, x21
	umlal v20.2d, v27.2s, v10.2s
	umlal v21.2d, v27.2s, v1.2s
	umulh x17, x19, x21
	umlal v22.2d, v27.2s, v11.2s
	umlal v23.2d, v27.2s, v2.2s
	adds x22, x22, x24
	umlal v24.2d, v27.2s, v12.2s
	adc x23, x23, x17
	umlal v25.2d, v27.2s, v3.2s
	umlal v26.2d, v27.2s, v13.2s
	mul x24, x20, x8
	umlal2 v20.2d, v27.4s, v9.4s
	umlal2 v21.2d, v27.4s, v0.4s
	umulh x17, x20, x8
	umlal2 v22.2d, v27.4s, v10.4s
	umlal2 v23.2d, v27.4s, v1.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v11.4s
	umlal2 v25.2d, v27.4s, v2.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v12.4s
	ldr q27, [x0, #1376]
	ldr x16, [x0, #904]
	umlal v18.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v17.4s
	movz x17, #0, lsl #0
	umlal2 v19.2d, v27.4s, v8.4s
	adds x22, x22, x16
	ldr q27, [x0, #1248]
	umlal v21.2d, v27.2s, v0.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v10.2s
	umlal v23.2d, v27.2s, v1.2s
	adds x22, x22, x25
	umlal v24.2d, v27.2s, v11.2s
	umlal v25.2d, v27.2s, v2.2s
	adc x23, x23, x26
	umlal v26.2d, v27.2s, v12.2s
	umlal2 v22.2d, v27.4s, v9.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v23.2d, v27.4s, v0.4s
	umlal2 v24.2d, v27.4s, v10.4s
	extr x25, x23, x22, #58
	umlal2 v25.2d, v27.4s, v1.4s
	str x16, [x0, #328]
	umlal2 v26.2d, v27.4s, v11.4s
	ldr q27, [x0, #1392]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v17.2s
	umlal v19.2d, v27.2s, v8.2s
	mul x22, x10, x7
	umlal v20.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v16.4s
	umulh x23, x10, x7
	umlal2 v19.2d, v27.4s, v7.4s
	umlal2 v20.2d, v27.4s, v17.4s
	mul x24, x11, x6
	umlal2 v21.2d, v27.4s, v8.4s
	ldr q27, [x0, #1264]
	umulh x17, x11, x6
	umlal v23.2d, v27.2s, v0.2s
	umlal v24.2d, v27.2s, v10.2s
	adds x22, x22, x24
	umlal v25.2d, v27.2s, v1.2s
	adc x23, x23, x17
	umlal v26.2d, v27.2s, v11.2s
	umlal2 v24.2d, v27.4s, v9.4s
	mul x24, x12, x5
	umlal2 v25.2d, v27.4s, v0.4s
	umlal2 v26.2d, v27.4s, v10.4s
	umulh x17, x12, x5
	ldr q27, [x0, #1408]
	umlal v18.2d, v27.2s, v16.2s
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v7.2s
	umlal v20.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v8.2s
	umlal v22.2d, v27.2s, v9.2s
	mul x24, x20, x21
	umlal2 v18.2d, v27.4s, v15.4s
	umlal2 v19.2d, v27.4s, v6.4s
	umulh x17, x20, x21
	umlal2 v20.2d, v27.4s, v16.4s
	adds x22, x22, x24
	umlal2 v21.2d, v27.4s, v7.4s
	umlal2 v22.2d, v27.4s, v17.4s
	adc x23, x23, x17
	umlal2 v23.2d, v27.4s, v8.4s
	ldr q27, [x0, #1280]
	mul x24, x4, x4
	umlal v25.2d, v27.2s, v0.2s
	umlal v26.2d, v27.2s, v10.2s
	umulh x17, x4, x4
	umlal2 v26.2d, v27.4s, v9.4s
	ldr q27, [x0, #1424]
	adds x22, x22, x24
	umlal v18.2d, v27.2s, v15.2s
	umlal v19.2d, v27.2s, v6.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v16.2s
	ldr x16, [x0, #912]
	umlal v21.2d, v27.2s, v7.2s
	umlal v22.2d, v27.2s, v17.2s
	movz x17, #0, lsl #0
	umlal v23.2d, v27.2s, v8.2s
	umlal v24.2d, v27.2s, v9.2s
	adds x22, x22, x16
	umlal2 v18.2d, v27.4s, v14.4s
	umlal2 v19.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v15.4s
	umlal2 v21.2d, v27.4s, v6.4s
	adds x22, x22, x25
	umlal2 v22.2d, v27.4s, v16.4s
	umlal2 v23.2d, v27.4s, v7.4s
	adc x23, x23, x26
	umlal2 v24.2d, v27.4s, v17.4s
	umlal2 v25.2d, v27.4s, v8.4s
	and x16, x22, #0x3ffffffffffffff
	ldr q0, [x0, #1584]
	extr x25, x23, x22, #58
	ldr q1, [x0, #1600]
	ldr q2, [x0, #1616]
	str x16, [x0, #336]
	ldr q3, [x0, #1632]
	ldr q4, [x0, #1648]
	lsr x26, x23, #58
	ldr q5, [x0, #1664]
	ldr q6, [x0, #1680]
	mul x22, x10, x8
	ldr q7, [x0, #1696]
	ldr q8, [x0, #1712]
	umulh x23, x10, x8
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	mul x24, x11, x7
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	umulh x17, x11, x7
	and v25.16b, v25.16b, v31.16b
	adds x22, x22, x24
	usra v25.2d, v24.2d, #29
	and v24.16b, v24.16b, v31.16b
	adc x23, x23, x17
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	mul x24, x12, x6
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	umulh x17, x12, x6
	usra v22.2d, v21.2d, #29
	and v21.16b, v21.16b, v31.16b
	adds x22, x22, x24
	usra v21.2d, v20.2d, #29
	and v20.16b, v20.16b, v31.16b
	adc x23, x23, x17
	usra v20.2d, v19.2d, #29
	mul x24, x13, x5
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	umulh x17, x13, x5
	and v18.16b, v18.16b, v31.16b
	usra v18.2d, v8.2d, #29
	adds x22, x22, x24
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	adc x23, x23, x17
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	mul x24, x21, x9
	and v6.16b, v6.16b, v31.16b
	usra v6.2d, v5.2d, #29
	umulh x17, x21, x9
	and v5.16b, v5.16b, v31.16b
	usra v5.2d, v4.2d, #29
	adds x22, x22, x24
	and v4.16b, v4.16b, v31.16b
	adc x23, x23, x17
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	ldr x16, [x0, #920]
	usra v3.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	movz x17, #0, lsl #0
	usra v2.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	adds x22, x22, x16
	usra v1.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	adc x23, x23, x17
	add v0.2d, v0.2d, v27.2d
	ushr v27.2d, v26.2d, #29
	adds x22, x22, x25
	shl v27.2d, v27.2d, #1
	and v26.16b, v26.16b, v31.16b
	adc x23, x23, x26
	usra v26.2d, v25.2d, #29
	and x16, x22, #0x3ffffffffffffff
	and v25.16b, v25.16b, v31.16b
	usra v25.2d, v24.2d, #29
	extr x25, x23, x22, #58
	and v24.16b, v24.16b, v31.16b
	usra v24.2d, v23.2d, #29
	str x16, [x0, #344]
	and v23.16b, v23.16b, v31.16b
	usra v23.2d, v22.2d, #29
	lsr x26, x23, #58
	and v22.16b, v22.16b, v31.16b
	usra v22.2d, v21.2d, #29
	mul x22, x10, x9
	and v21.16b, v21.16b, v31.16b
	usra v21.2d, v20.2d, #29
	umulh x23, x10, x9
	and v20.16b, v20.16b, v31.16b
	mul x24, x11, x8
	usra v20.2d, v19.2d, #29
	and v19.16b, v19.16b, v31.16b
	umulh x17, x11, x8
	usra v19.2d, v18.2d, #29
	and v18.16b, v18.16b, v31.16b
	adds x22, x22, x24
	usra v18.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	adc x23, x23, x17
	usra v8.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	mul x24, x12, x7
	usra v7.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	umulh x17, x12, x7
	usra v6.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	adds x22, x22, x24
	usra v5.2d, v4.2d, #29
	adc x23, x23, x17
	and v4.16b, v4.16b, v31.16b
	usra v4.2d, v3.2d, #29
	mul x24, x13, x6
	and v3.16b, v3.16b, v31.16b
	usra v3.2d, v2.2d, #29
	umulh x17, x13, x6
	and v2.16b, v2.16b, v31.16b
	usra v2.2d, v1.2d, #29
	adds x22, x22, x24
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	adc x23, x23, x17
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	mul x24, x5, x5
	shl v1.2d, v1.2d, #29
	add v0.2d, v0.2d, v1.2d
	umulh x17, x5, x5
	shl v3.2d, v3.2d, #29
	adds x22, x22, x24
	add v2.2d, v2.2d, v3.2d
	shl v5.2d, v5.2d, #29
	adc x23, x23, x17
	add v4.2d, v4.2d, v5.2d
	shl v7.2d, v7.2d, #29
	ldr x16, [x0, #928]
	add v6.2d, v6.2d, v7.2d
	shl v18.2d, v18.2d, #29
	movz x17, #0, lsl #0
	add v8.2d, v8.2d, v18.2d
	shl v20.2d, v20.2d, #29
	adds x22, x22, x16
	add v19.2d, v19.2d, v20.2d
	shl v22.2d, v22.2d, #29
	adc x23, x23, x17
	add v21.2d, v21.2d, v22.2d
	adds x22, x22, x25
	shl v24.2d, v24.2d, #29
	add v23.2d, v23.2d, v24.2d
	adc x23, x23, x26
	shl v26.2d, v26.2d, #29
	add v25.2d, v25.2d, v26.2d
	and x16, x22, #0x3ffffffffffffff
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	extr x25, x23, x22, #58
	str q27, [x0, #720]
	str q28, [x0, #144]
	str x16, [x0, #352]
	zip1 v27.2d, v4.2d, v6.2d
	zip2 v28.2d, v4.2d, v6.2d
	lsr x26, x23, #58
	str q27, [x0, #736]
	str q28, [x0, #160]
	ldp x16, x17, [x0, #288]
	zip1 v27.2d, v8.2d, v19.2d
	extr x26, x26, x25, #57
	zip2 v28.2d, v8.2d, v19.2d
	str q27, [x0, #752]
	lsl x25, x25, #1
	str q28, [x0, #176]
	zip1 v27.2d, v21.2d, v23.2d
	and x25, x25, #0x3ffffffffffffff
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #768]
	add x16, x16, x25
	str q28, [x0, #192]
	zip1 v27.2d, v25.2d, v25.2d
	add x17, x17, x26
	zip2 v28.2d, v25.2d, v25.2d
	str q27, [x0, #784]
	stp x16, x17, [x0, #288]
	str q28, [x0, #208]
	ldr q8, [x0, #1744]
	ldr q9, [x0, #1760]
	ldr q10, [x0, #1776]
	ldr q11, [x0, #1792]
	ldr q12, [x0, #1808]
	ldr q13, [x0, #1824]
	ldr q14, [x0, #1840]
	ldr q15, [x0, #1856]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_mul58_neon_scalar
.p2align 4
vg_p521_mul58_neon_scalar:
	mul x25, x1, x10
	ext v9.16b, v8.16b, v0.16b, #8
	ext v10.16b, v0.16b, v1.16b, #8
	umulh x26, x1, x10
	ext v11.16b, v1.16b, v2.16b, #8
	stp x25, x26, [x0, #0]
	ext v12.16b, v2.16b, v3.16b, #8
	mul x16, x2, x11
	ext v13.16b, v3.16b, v4.16b, #8
	umulh x17, x2, x11
	ext v14.16b, v4.16b, v5.16b, #8
	stp x16, x17, [x0, #16]
	ext v15.16b, v5.16b, v6.16b, #8
	ext v16.16b, v6.16b, v7.16b, #8
	adds x25, x25, x16
	ext v17.16b, v7.16b, v8.16b, #8
	adc x26, x26, x17
	ldr q27, [x0, #1152]
	mul x16, x3, x12
	umull v18.2d, v27.2s, v0.2s
	umulh x17, x3, x12
	umull v19.2d, v27.2s, v10.2s
	stp x16, x17, [x0, #32]
	umull v20.2d, v27.2s, v1.2s
	adds x25, x25, x16
	umull v21.2d, v27.2s, v11.2s
	umull v22.2d, v27.2s, v2.2s
	adc x26, x26, x17
	umull v23.2d, v27.2s, v12.2s
	mul x16, x4, x13
	umull v24.2d, v27.2s, v3.2s
	umulh x17, x4, x13
	umull v25.2d, v27.2s, v13.2s
	stp x16, x17, [x0, #48]
	umull v26.2d, v27.2s, v4.2s
	adds x25, x25, x16
	umlal2 v19.2d, v27.4s, v9.4s
	umlal2 v20.2d, v27.4s, v0.4s
	adc x26, x26, x17
	umlal2 v21.2d, v27.4s, v10.4s
	mul x16, x5, x14
	umlal2 v22.2d, v27.4s, v1.4s
	umulh x17, x5, x14
	umlal2 v23.2d, v27.4s, v11.4s
	stp x16, x17, [x0, #64]
	umlal2 v24.2d, v27.4s, v2.4s
	adds x25, x25, x16
	umlal2 v25.2d, v27.4s, v12.4s
	adc x26, x26, x17
	umlal2 v26.2d, v27.4s, v3.4s
	ldr q27, [x0, #1296]
	mul x16, x6, x15
	umlal2 v18.2d, v27.4s, v8.4s
	umulh x17, x6, x15
	ldr q27, [x0, #1168]
	stp x16, x17, [x0, #80]
	umlal v20.2d, v27.2s, v0.2s
	adds x25, x25, x16
	umlal v21.2d, v27.2s, v10.2s
	adc x26, x26, x17
	umlal v22.2d, v27.2s, v1.2s
	mul x16, x7, x19
	umlal v23.2d, v27.2s, v11.2s
	umlal v24.2d, v27.2s, v2.2s
	umulh x17, x7, x19
	umlal v25.2d, v27.2s, v12.2s
	stp x16, x17, [x0, #96]
	umlal v26.2d, v27.2s, v3.2s
	adds x25, x25, x16
	umlal2 v21.2d, v27.4s, v9.4s
	adc x26, x26, x17
	umlal2 v22.2d, v27.4s, v0.4s
	mul x16, x8, x20
	umlal2 v23.2d, v27.4s, v10.4s
	umlal2 v24.2d, v27.4s, v1.4s
	umulh x17, x8, x20
	umlal2 v25.2d, v27.4s, v11.4s
	stp x16, x17, [x0, #112]
	umlal2 v26.2d, v27.4s, v2.4s
	adds x25, x25, x16
	ldr q27, [x0, #1312]
	adc x26, x26, x17
	umlal v18.2d, v27.2s, v8.2s
	mul x16, x9, x21
	umlal v19.2d, v27.2s, v9.2s
	umulh x17, x9, x21
	umlal2 v18.2d, v27.4s, v7.4s
	umlal2 v19.2d, v27.4s, v17.4s
	stp x16, x17, [x0, #128]
	umlal2 v20.2d, v27.4s, v8.4s
	adds x25, x25, x16
	ldr q27, [x0, #1184]
	adc x26, x26, x17
	umlal v22.2d, v27.2s, v0.2s
	adds x25, x25, x25
	umlal v23.2d, v27.2s, v10.2s
	adc x26, x26, x26
	umlal v24.2d, v27.2s, v1.2s
	ldp x16, x17, [x0, #0]
	umlal v25.2d, v27.2s, v11.2s
	umlal v26.2d, v27.2s, v2.2s
	subs x25, x25, x16
	umlal2 v23.2d, v27.4s, v9.4s
	sbc x26, x26, x17
	umlal2 v24.2d, v27.4s, v0.4s
	stp x25, x26, [x0, #144]
	umlal2 v25.2d, v27.4s, v10.4s
	ldp x16, x17, [x0, #16]
	umlal2 v26.2d, v27.4s, v1.4s
	subs x25, x25, x16
	ldr q27, [x0, #1328]
	umlal v18.2d, v27.2s, v7.2s
	sbc x26, x26, x17
	umlal v19.2d, v27.2s, v17.2s
	stp x25, x26, [x0, #160]
	umlal v20.2d, v27.2s, v8.2s
	ldp x16, x17, [x0, #32]
	umlal v21.2d, v27.2s, v9.2s
	subs x25, x25, x16
	umlal2 v18.2d, v27.4s, v6.4s
	sbc x26, x26, x17
	umlal2 v19.2d, v27.4s, v16.4s
	stp x25, x26, [x0, #176]
	umlal2 v20.2d, v27.4s, v7.4s
	umlal2 v21.2d, v27.4s, v17.4s
	ldp x16, x17, [x0, #48]
	umlal2 v22.2d, v27.4s, v8.4s
	subs x25, x25, x16
	ldr q27, [x0, #1200]
	sbc x26, x26, x17
	umlal v24.2d, v27.2s, v0.2s
	stp x25, x26, [x0, #192]
	umlal v25.2d, v27.2s, v10.2s
	ldp x16, x17, [x0, #64]
	umlal v26.2d, v27.2s, v1.2s
	subs x25, x25, x16
	umlal2 v25.2d, v27.4s, v9.4s
	umlal2 v26.2d, v27.4s, v0.4s
	sbc x26, x26, x17
	ldr q27, [x0, #1344]
	stp x25, x26, [x0, #208]
	umlal v18.2d, v27.2s, v6.2s
	ldp x16, x17, [x0, #80]
	umlal v19.2d, v27.2s, v16.2s
	subs x25, x25, x16
	umlal v20.2d, v27.2s, v7.2s
	sbc x26, x26, x17
	umlal v21.2d, v27.2s, v17.2s
	umlal v22.2d, v27.2s, v8.2s
	stp x25, x26, [x0, #224]
	umlal v23.2d, v27.2s, v9.2s
	ldp x16, x17, [x0, #96]
	umlal2 v18.2d, v27.4s, v5.4s
	subs x25, x25, x16
	umlal2 v19.2d, v27.4s, v15.4s
	sbc x26, x26, x17
	umlal2 v20.2d, v27.4s, v6.4s
	stp x25, x26, [x0, #240]
	umlal2 v21.2d, v27.4s, v16.4s
	ldp x16, x17, [x0, #112]
	umlal2 v22.2d, v27.4s, v7.4s
	umlal2 v23.2d, v27.4s, v17.4s
	subs x25, x25, x16
	umlal2 v24.2d, v27.4s, v8.4s
	sbc x26, x26, x17
	ldr q27, [x0, #1216]
	stp x25, x26, [x0, #256]
	umlal v26.2d, v27.2s, v0.2s
	ldp x16, x17, [x0, #128]
	ldr q27, [x0, #1360]
	subs x25, x25, x16
	umlal v18.2d, v27.2s, v5.2s
	sbc x26, x26, x17
	umlal v19.2d, v27.2s, v15.2s
	umlal v20.2d, v27.2s, v6.2s
	stp x25, x26, [x0, #272]
	umlal v21.2d, v27.2s, v16.2s
	ldp x22, x23, [x0, #0]
	umlal v22.2d, v27.2s, v7.2s
	add x16, x2, x9
	umlal v23.2d, v27.2s, v17.2s
	add x17, x11, x21
	umlal v24.2d, v27.2s, v8.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v19.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v20.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v15.4s
	add x16, x3, x8
	umlal2 v22.2d, v27.4s, v6.4s
	add x17, x12, x20
	umlal2 v23.2d, v27.4s, v16.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v7.4s
	umlal2 v25.2d, v27.4s, v17.4s
	umulh x17, x16, x17
	umlal2 v26.2d, v27.4s, v8.4s
	adds x22, x22, x24
	ldr q27, [x0, #1376]
	adc x23, x23, x17
	umlal v18.2d, v27.2s, v4.2s
	add x16, x4, x7
	umlal v19.2d, v27.2s, v14.2s
	add x17, x13, x19
	umlal v20.2d, v27.2s, v5.2s
	mul x24, x16, x17
	umlal v21.2d, v27.2s, v15.2s
	umlal v22.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal v23.2d, v27.2s, v16.2s
	adds x22, x22, x24
	umlal v24.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umlal v25.2d, v27.2s, v17.2s
	add x16, x5, x6
	umlal v26.2d, v27.2s, v8.2s
	add x17, x14, x15
	umlal2 v18.2d, v27.4s, v3.4s
	umlal2 v19.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v20.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v21.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v22.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v23.2d, v27.4s, v15.4s
	extr x23, x23, x22, #63
	umlal2 v24.2d, v27.4s, v6.4s
	lsl x22, x22, #1
	umlal2 v25.2d, v27.4s, v16.4s
	umlal2 v26.2d, v27.4s, v7.4s
	ldp x16, x17, [x0, #144]
	ldr q27, [x0, #1392]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v3.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v13.2s
	and x16, x22, #0x3ffffffffffffff
	umlal v20.2d, v27.2s, v4.2s
	extr x25, x23, x22, #58
	umlal v21.2d, v27.2s, v14.2s
	umlal v22.2d, v27.2s, v5.2s
	str x16, [x0, #504]
	umlal v23.2d, v27.2s, v15.2s
	lsr x26, x23, #58
	umlal v24.2d, v27.2s, v6.2s
	ldp x22, x23, [x0, #80]
	umlal v25.2d, v27.2s, v16.2s
	extr x23, x23, x22, #63
	umlal v26.2d, v27.2s, v7.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v2.4s
	add x16, x3, x9
	umlal2 v19.2d, v27.4s, v12.4s
	umlal2 v20.2d, v27.4s, v3.4s
	add x17, x12, x21
	umlal2 v21.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v15.4s
	add x16, x4, x8
	umlal2 v26.2d, v27.4s, v6.4s
	ldr q27, [x0, #1408]
	add x17, x13, x20
	umlal v18.2d, v27.2s, v2.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v12.2s
	umulh x17, x16, x17
	umlal v20.2d, v27.2s, v3.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v13.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v4.2s
	umlal v23.2d, v27.2s, v14.2s
	add x16, x5, x7
	umlal v24.2d, v27.2s, v5.2s
	add x17, x14, x19
	umlal v25.2d, v27.2s, v15.2s
	mul x24, x16, x17
	umlal v26.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal2 v18.2d, v27.4s, v1.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v11.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v2.4s
	umlal2 v21.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	umlal2 v22.2d, v27.4s, v3.4s
	lsl x22, x22, #1
	umlal2 v23.2d, v27.4s, v13.4s
	add x16, x1, x2
	umlal2 v24.2d, v27.4s, v4.4s
	add x17, x10, x11
	umlal2 v25.2d, v27.4s, v14.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v5.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1424]
	umlal v18.2d, v27.2s, v1.2s
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v11.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v2.2s
	ldp x16, x17, [x0, #160]
	umlal v21.2d, v27.2s, v12.2s
	subs x22, x22, x16
	umlal v22.2d, v27.2s, v3.2s
	sbc x23, x23, x17
	umlal v23.2d, v27.2s, v13.2s
	umlal v24.2d, v27.2s, v4.2s
	adds x22, x22, x25
	umlal v25.2d, v27.2s, v14.2s
	adc x23, x23, x26
	umlal v26.2d, v27.2s, v5.2s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v18.2d, v27.4s, v0.4s
	extr x25, x23, x22, #58
	umlal2 v19.2d, v27.4s, v10.4s
	str x16, [x0, #512]
	umlal2 v20.2d, v27.4s, v1.4s
	lsr x26, x23, #58
	umlal2 v21.2d, v27.4s, v11.4s
	umlal2 v22.2d, v27.4s, v2.4s
	ldp x22, x23, [x0, #16]
	umlal2 v23.2d, v27.4s, v12.4s
	add x16, x4, x9
	umlal2 v24.2d, v27.4s, v3.4s
	add x17, x13, x21
	umlal2 v25.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	str q18, [x0, #1584]
	adds x22, x22, x24
	str q19, [x0, #1600]
	str q20, [x0, #1616]
	adc x23, x23, x17
	str q21, [x0, #1632]
	add x16, x5, x8
	str q22, [x0, #1648]
	add x17, x14, x20
	str q23, [x0, #1664]
	mul x24, x16, x17
	str q24, [x0, #1680]
	umulh x17, x16, x17
	str q25, [x0, #1696]
	str q26, [x0, #1712]
	adds x22, x22, x24
	ldr q27, [x0, #1152]
	adc x23, x23, x17
	umull v18.2d, v27.2s, v14.2s
	add x16, x6, x7
	umull v19.2d, v27.2s, v5.2s
	add x17, x15, x19
	umull v20.2d, v27.2s, v15.2s
	mul x24, x16, x17
	umull v21.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umull v22.2d, v27.2s, v16.2s
	umull v23.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umull v24.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umull v25.2d, v27.2s, v8.2s
	extr x23, x23, x22, #63
	umull v26.2d, v27.2s, v9.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v13.4s
	add x16, x1, x3
	umlal2 v19.2d, v27.4s, v4.4s
	add x17, x10, x12
	umlal2 v20.2d, v27.4s, v14.4s
	umlal2 v21.2d, v27.4s, v5.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v15.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v6.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v16.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v7.4s
	ldp x16, x17, [x0, #176]
	umlal2 v26.2d, v27.4s, v17.4s
	ldr q27, [x0, #1168]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v13.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v4.2s
	adds x22, x22, x25
	umlal v20.2d, v27.2s, v14.2s
	adc x23, x23, x26
	umlal v21.2d, v27.2s, v5.2s
	and x16, x22, #0x3ffffffffffffff
	umlal v22.2d, v27.2s, v15.2s
	extr x25, x23, x22, #58
	umlal v23.2d, v27.2s, v6.2s
	umlal v24.2d, v27.2s, v16.2s
	str x16, [x0, #520]
	umlal v25.2d, v27.2s, v7.2s
	lsr x26, x23, #58
	umlal v26.2d, v27.2s, v17.2s
	ldp x22, x23, [x0, #96]
	umlal2 v18.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	umlal2 v19.2d, v27.4s, v3.4s
	lsl x22, x22, #1
	umlal2 v20.2d, v27.4s, v13.4s
	add x16, x5, x9
	umlal2 v21.2d, v27.4s, v4.4s
	umlal2 v22.2d, v27.4s, v14.4s
	add x17, x14, x21
	umlal2 v23.2d, v27.4s, v5.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v15.4s
	umulh x17, x16, x17
	umlal2 v25.2d, v27.4s, v6.4s
	adds x22, x22, x24
	umlal2 v26.2d, v27.4s, v16.4s
	adc x23, x23, x17
	ldr q27, [x0, #1184]
	umlal v18.2d, v27.2s, v12.2s
	add x16, x6, x8
	umlal v19.2d, v27.2s, v3.2s
	add x17, x15, x20
	umlal v20.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v21.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	umlal v22.2d, v27.2s, v14.2s
	adds x22, x22, x24
	umlal v23.2d, v27.2s, v5.2s
	adc x23, x23, x17
	umlal v24.2d, v27.2s, v15.2s
	umlal v25.2d, v27.2s, v6.2s
	extr x23, x23, x22, #63
	umlal v26.2d, v27.2s, v16.2s
	lsl x22, x22, #1
	umlal2 v18.2d, v27.4s, v11.4s
	add x16, x1, x4
	umlal2 v19.2d, v27.4s, v2.4s
	add x17, x10, x13
	umlal2 v20.2d, v27.4s, v12.4s
	mul x24, x16, x17
	umlal2 v21.2d, v27.4s, v3.4s
	umulh x17, x16, x17
	umlal2 v22.2d, v27.4s, v13.4s
	umlal2 v23.2d, v27.4s, v4.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v14.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v5.4s
	add x16, x2, x3
	umlal2 v26.2d, v27.4s, v15.4s
	add x17, x11, x12
	ldr q27, [x0, #1200]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v11.2s
	umlal v19.2d, v27.2s, v2.2s
	umulh x17, x16, x17
	umlal v20.2d, v27.2s, v12.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v3.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v13.2s
	ldp x16, x17, [x0, #192]
	umlal v23.2d, v27.2s, v4.2s
	subs x22, x22, x16
	umlal v24.2d, v27.2s, v14.2s
	sbc x23, x23, x17
	umlal v25.2d, v27.2s, v5.2s
	umlal v26.2d, v27.2s, v15.2s
	adds x22, x22, x25
	umlal2 v18.2d, v27.4s, v10.4s
	adc x23, x23, x26
	umlal2 v19.2d, v27.4s, v1.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v20.2d, v27.4s, v11.4s
	extr x25, x23, x22, #58
	umlal2 v21.2d, v27.4s, v2.4s
	str x16, [x0, #528]
	umlal2 v22.2d, v27.4s, v12.4s
	umlal2 v23.2d, v27.4s, v3.4s
	lsr x26, x23, #58
	umlal2 v24.2d, v27.4s, v13.4s
	ldp x22, x23, [x0, #32]
	umlal2 v25.2d, v27.4s, v4.4s
	add x16, x6, x9
	umlal2 v26.2d, v27.4s, v14.4s
	add x17, x15, x21
	ldr q27, [x0, #1216]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v10.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v1.2s
	umlal v20.2d, v27.2s, v11.2s
	adds x22, x22, x24
	umlal v21.2d, v27.2s, v2.2s
	adc x23, x23, x17
	umlal v22.2d, v27.2s, v12.2s
	add x16, x7, x8
	umlal v23.2d, v27.2s, v3.2s
	add x17, x19, x20
	umlal v24.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	umlal v26.2d, v27.2s, v14.2s
	umlal2 v18.2d, v27.4s, v9.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v0.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v10.4s
	extr x23, x23, x22, #63
	umlal2 v21.2d, v27.4s, v1.4s
	lsl x22, x22, #1
	umlal2 v22.2d, v27.4s, v11.4s
	add x16, x1, x5
	umlal2 v23.2d, v27.4s, v2.4s
	umlal2 v24.2d, v27.4s, v12.4s
	add x17, x10, x14
	umlal2 v25.2d, v27.4s, v3.4s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v13.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1232]
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v0.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v10.2s
	add x16, x2, x4
	umlal v21.2d, v27.2s, v1.2s
	umlal v22.2d, v27.2s, v11.2s
	add x17, x11, x13
	umlal v23.2d, v27.2s, v2.2s
	mul x24, x16, x17
	umlal v24.2d, v27.2s, v12.2s
	umulh x17, x16, x17
	umlal v25.2d, v27.2s, v3.2s
	adds x22, x22, x24
	umlal v26.2d, v27.2s, v13.2s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v9.4s
	ldp x16, x17, [x0, #208]
	umlal2 v21.2d, v27.4s, v0.4s
	umlal2 v22.2d, v27.4s, v10.4s
	subs x22, x22, x16
	umlal2 v23.2d, v27.4s, v1.4s
	sbc x23, x23, x17
	umlal2 v24.2d, v27.4s, v11.4s
	adds x22, x22, x25
	umlal2 v25.2d, v27.4s, v2.4s
	adc x23, x23, x26
	umlal2 v26.2d, v27.4s, v12.4s
	and x16, x22, #0x3ffffffffffffff
	ldr q27, [x0, #1376]
	umlal v18.2d, v27.2s, v9.2s
	extr x25, x23, x22, #58
	umlal2 v18.2d, v27.4s, v17.4s
	str x16, [x0, #536]
	umlal2 v19.2d, v27.4s, v8.4s
	lsr x26, x23, #58
	ldr q27, [x0, #1248]
	ldp x22, x23, [x0, #112]
	umlal v21.2d, v27.2s, v0.2s
	extr x23, x23, x22, #63
	umlal v22.2d, v27.2s, v10.2s
	lsl x22, x22, #1
	umlal v23.2d, v27.2s, v1.2s
	umlal v24.2d, v27.2s, v11.2s
	add x16, x7, x9
	umlal v25.2d, v27.2s, v2.2s
	add x17, x19, x21
	umlal v26.2d, v27.2s, v12.2s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v9.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v0.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v10.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v1.4s
	umlal2 v26.2d, v27.4s, v11.4s
	extr x23, x23, x22, #63
	ldr q27, [x0, #1392]
	lsl x22, x22, #1
	umlal v18.2d, v27.2s, v17.2s
	add x16, x1, x6
	umlal v19.2d, v27.2s, v8.2s
	add x17, x10, x15
	umlal v20.2d, v27.2s, v9.2s
	mul x24, x16, x17
	umlal2 v18.2d, v27.4s, v16.4s
	umlal2 v19.2d, v27.4s, v7.4s
	umulh x17, x16, x17
	umlal2 v20.2d, v27.4s, v17.4s
	adds x22, x22, x24
	umlal2 v21.2d, v27.4s, v8.4s
	adc x23, x23, x17
	ldr q27, [x0, #1264]
	add x16, x2, x5
	umlal v23.2d, v27.2s, v0.2s
	add x17, x11, x14
	umlal v24.2d, v27.2s, v10.2s
	mul x24, x16, x17
	umlal v25.2d, v27.2s, v1.2s
	umlal v26.2d, v27.2s, v11.2s
	umulh x17, x16, x17
	umlal2 v24.2d, v27.4s, v9.4s
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v0.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v10.4s
	add x16, x3, x4
	ldr q27, [x0, #1408]
	add x17, x12, x13
	umlal v18.2d, v27.2s, v16.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v7.2s
	umlal v20.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v21.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v18.2d, v27.4s, v15.4s
	ldp x16, x17, [x0, #224]
	umlal2 v19.2d, v27.4s, v6.4s
	subs x22, x22, x16
	umlal2 v20.2d, v27.4s, v16.4s
	umlal2 v21.2d, v27.4s, v7.4s
	sbc x23, x23, x17
	umlal2 v22.2d, v27.4s, v17.4s
	adds x22, x22, x25
	umlal2 v23.2d, v27.4s, v8.4s
	adc x23, x23, x26
	ldr q27, [x0, #1280]
	and x16, x22, #0x3ffffffffffffff
	umlal v25.2d, v27.2s, v0.2s
	extr x25, x23, x22, #58
	umlal v26.2d, v27.2s, v10.2s
	str x16, [x0, #544]
	umlal2 v26.2d, v27.4s, v9.4s
	ldr q27, [x0, #1424]
	lsr x26, x23, #58
	umlal v18.2d, v27.2s, v15.2s
	ldp x22, x23, [x0, #48]
	umlal v19.2d, v27.2s, v6.2s
	add x16, x8, x9
	umlal v20.2d, v27.2s, v16.2s
	add x17, x20, x21
	umlal v21.2d, v27.2s, v7.2s
	mul x24, x16, x17
	umlal v22.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v23.2d, v27.2s, v8.2s
	umlal v24.2d, v27.2s, v9.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v14.4s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v5.4s
	extr x23, x23, x22, #63
	umlal2 v20.2d, v27.4s, v15.4s
	lsl x22, x22, #1
	umlal2 v21.2d, v27.4s, v6.4s
	add x16, x1, x7
	umlal2 v22.2d, v27.4s, v16.4s
	umlal2 v23.2d, v27.4s, v7.4s
	add x17, x10, x19
	umlal2 v24.2d, v27.4s, v17.4s
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v8.4s
	umulh x17, x16, x17
	ldr q0, [x0, #1584]
	adds x22, x22, x24
	ldr q1, [x0, #1600]
	adc x23, x23, x17
	ldr q2, [x0, #1616]
	add x16, x2, x6
	ldr q3, [x0, #1632]
	ldr q4, [x0, #1648]
	add x17, x11, x15
	ldr q5, [x0, #1664]
	mul x24, x16, x17
	ldr q6, [x0, #1680]
	umulh x17, x16, x17
	ldr q7, [x0, #1696]
	adds x22, x22, x24
	ldr q8, [x0, #1712]
	adc x23, x23, x17
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	add x16, x3, x5
	and v26.16b, v26.16b, v31.16b
	add x17, x12, x14
	usra v26.2d, v25.2d, #29
	mul x24, x16, x17
	and v25.16b, v25.16b, v31.16b
	umulh x17, x16, x17
	usra v25.2d, v24.2d, #29
	adds x22, x22, x24
	and v24.16b, v24.16b, v31.16b
	adc x23, x23, x17
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	ldp x16, x17, [x0, #240]
	usra v23.2d, v22.2d, #29
	subs x22, x22, x16
	and v22.16b, v22.16b, v31.16b
	sbc x23, x23, x17
	usra v22.2d, v21.2d, #29
	adds x22, x22, x25
	and v21.16b, v21.16b, v31.16b
	adc x23, x23, x26
	usra v21.2d, v20.2d, #29
	and x16, x22, #0x3ffffffffffffff
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	extr x25, x23, x22, #58
	and v19.16b, v19.16b, v31.16b
	str x16, [x0, #552]
	usra v19.2d, v18.2d, #29
	lsr x26, x23, #58
	and v18.16b, v18.16b, v31.16b
	ldp x22, x23, [x0, #128]
	usra v18.2d, v8.2d, #29
	extr x23, x23, x22, #63
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	lsl x22, x22, #1
	and v7.16b, v7.16b, v31.16b
	extr x23, x23, x22, #63
	usra v7.2d, v6.2d, #29
	lsl x22, x22, #1
	and v6.16b, v6.16b, v31.16b
	add x16, x1, x8
	usra v6.2d, v5.2d, #29
	add x17, x10, x20
	and v5.16b, v5.16b, v31.16b
	mul x24, x16, x17
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	umulh x17, x16, x17
	usra v4.2d, v3.2d, #29
	adds x22, x22, x24
	and v3.16b, v3.16b, v31.16b
	adc x23, x23, x17
	usra v3.2d, v2.2d, #29
	add x16, x2, x7
	and v2.16b, v2.16b, v31.16b
	add x17, x11, x19
	usra v2.2d, v1.2d, #29
	mul x24, x16, x17
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	umulh x17, x16, x17
	and v0.16b, v0.16b, v31.16b
	adds x22, x22, x24
	add v0.2d, v0.2d, v27.2d
	adc x23, x23, x17
	ushr v27.2d, v26.2d, #29
	add x16, x3, x6
	shl v27.2d, v27.2d, #1
	add x17, x12, x15
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	mul x24, x16, x17
	and v25.16b, v25.16b, v31.16b
	umulh x17, x16, x17
	usra v25.2d, v24.2d, #29
	adds x22, x22, x24
	and v24.16b, v24.16b, v31.16b
	adc x23, x23, x17
	usra v24.2d, v23.2d, #29
	add x16, x4, x5
	and v23.16b, v23.16b, v31.16b
	add x17, x13, x14
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	mul x24, x16, x17
	usra v22.2d, v21.2d, #29
	umulh x17, x16, x17
	and v21.16b, v21.16b, v31.16b
	adds x22, x22, x24
	usra v21.2d, v20.2d, #29
	adc x23, x23, x17
	and v20.16b, v20.16b, v31.16b
	ldp x16, x17, [x0, #256]
	usra v20.2d, v19.2d, #29
	subs x22, x22, x16
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	sbc x23, x23, x17
	and v18.16b, v18.16b, v31.16b
	adds x22, x22, x25
	usra v18.2d, v8.2d, #29
	adc x23, x23, x26
	and v8.16b, v8.16b, v31.16b
	and x16, x22, #0x3ffffffffffffff
	usra v8.2d, v7.2d, #29
	extr x25, x23, x22, #58
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	str x16, [x0, #560]
	and v6.16b, v6.16b, v31.16b
	lsr x26, x23, #58
	usra v6.2d, v5.2d, #29
	ldp x22, x23, [x0, #64]
	and v5.16b, v5.16b, v31.16b
	extr x23, x23, x22, #63
	usra v5.2d, v4.2d, #29
	lsl x22, x22, #1
	and v4.16b, v4.16b, v31.16b
	add x16, x1, x9
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	add x17, x10, x21
	usra v3.2d, v2.2d, #29
	mul x24, x16, x17
	and v2.16b, v2.16b, v31.16b
	umulh x17, x16, x17
	usra v2.2d, v1.2d, #29
	adds x22, x22, x24
	and v1.16b, v1.16b, v31.16b
	adc x23, x23, x17
	usra v1.2d, v0.2d, #29
	add x16, x2, x8
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	add x17, x11, x20
	shl v1.2d, v1.2d, #29
	mul x24, x16, x17
	add v0.2d, v0.2d, v1.2d
	umulh x17, x16, x17
	shl v3.2d, v3.2d, #29
	adds x22, x22, x24
	add v2.2d, v2.2d, v3.2d
	adc x23, x23, x17
	shl v5.2d, v5.2d, #29
	add v4.2d, v4.2d, v5.2d
	add x16, x3, x7
	shl v7.2d, v7.2d, #29
	add x17, x12, x19
	add v6.2d, v6.2d, v7.2d
	mul x24, x16, x17
	shl v18.2d, v18.2d, #29
	umulh x17, x16, x17
	add v8.2d, v8.2d, v18.2d
	adds x22, x22, x24
	shl v20.2d, v20.2d, #29
	adc x23, x23, x17
	add v19.2d, v19.2d, v20.2d
	shl v22.2d, v22.2d, #29
	add x16, x4, x6
	add v21.2d, v21.2d, v22.2d
	add x17, x13, x15
	shl v24.2d, v24.2d, #29
	mul x24, x16, x17
	add v23.2d, v23.2d, v24.2d
	umulh x17, x16, x17
	shl v26.2d, v26.2d, #29
	adds x22, x22, x24
	add v25.2d, v25.2d, v26.2d
	adc x23, x23, x17
	zip1 v27.2d, v0.2d, v2.2d
	zip2 v28.2d, v0.2d, v2.2d
	ldp x16, x17, [x0, #272]
	str q27, [x0, #720]
	subs x22, x22, x16
	str q28, [x0, #576]
	sbc x23, x23, x17
	zip1 v27.2d, v4.2d, v6.2d
	adds x22, x22, x25
	zip2 v28.2d, v4.2d, v6.2d
	adc x23, x23, x26
	str q27, [x0, #736]
	str q28, [x0, #592]
	and x16, x22, #0x3ffffffffffffff
	zip1 v27.2d, v8.2d, v19.2d
	extr x25, x23, x22, #58
	zip2 v28.2d, v8.2d, v19.2d
	str x16, [x0, #568]
	str q27, [x0, #752]
	lsr x26, x23, #58
	str q28, [x0, #608]
	ldp x16, x17, [x0, #504]
	zip1 v27.2d, v21.2d, v23.2d
	extr x26, x26, x25, #57
	zip2 v28.2d, v21.2d, v23.2d
	str q27, [x0, #768]
	lsl x25, x25, #1
	str q28, [x0, #624]
	and x25, x25, #0x3ffffffffffffff
	zip1 v27.2d, v25.2d, v25.2d
	add x16, x16, x25
	zip2 v28.2d, v25.2d, v25.2d
	add x17, x17, x26
	str q27, [x0, #784]
	stp x16, x17, [x0, #504]
	str q28, [x0, #640]
	ret
	.p2align 6
.globl vg_p521_mul58_neon_core
.p2align 4
vg_p521_mul58_neon_core:
	ext v9.16b, v8.16b, v0.16b, #8
	ext v10.16b, v0.16b, v1.16b, #8
	ext v11.16b, v1.16b, v2.16b, #8
	ext v12.16b, v2.16b, v3.16b, #8
	ext v13.16b, v3.16b, v4.16b, #8
	ext v14.16b, v4.16b, v5.16b, #8
	ext v15.16b, v5.16b, v6.16b, #8
	ext v16.16b, v6.16b, v7.16b, #8
	ext v17.16b, v7.16b, v8.16b, #8
	ldr q27, [x0, #1152]
	umull v18.2d, v27.2s, v0.2s
	umull v19.2d, v27.2s, v10.2s
	umull v20.2d, v27.2s, v1.2s
	umull v21.2d, v27.2s, v11.2s
	umull v22.2d, v27.2s, v2.2s
	umull v23.2d, v27.2s, v12.2s
	umull v24.2d, v27.2s, v3.2s
	umull v25.2d, v27.2s, v13.2s
	umull v26.2d, v27.2s, v4.2s
	umlal2 v19.2d, v27.4s, v9.4s
	umlal2 v20.2d, v27.4s, v0.4s
	umlal2 v21.2d, v27.4s, v10.4s
	umlal2 v22.2d, v27.4s, v1.4s
	umlal2 v23.2d, v27.4s, v11.4s
	umlal2 v24.2d, v27.4s, v2.4s
	umlal2 v25.2d, v27.4s, v12.4s
	umlal2 v26.2d, v27.4s, v3.4s
	ldr q27, [x0, #1296]
	umlal2 v18.2d, v27.4s, v8.4s
	ldr q27, [x0, #1168]
	umlal v20.2d, v27.2s, v0.2s
	umlal v21.2d, v27.2s, v10.2s
	umlal v22.2d, v27.2s, v1.2s
	umlal v23.2d, v27.2s, v11.2s
	umlal v24.2d, v27.2s, v2.2s
	umlal v25.2d, v27.2s, v12.2s
	umlal v26.2d, v27.2s, v3.2s
	umlal2 v21.2d, v27.4s, v9.4s
	umlal2 v22.2d, v27.4s, v0.4s
	umlal2 v23.2d, v27.4s, v10.4s
	umlal2 v24.2d, v27.4s, v1.4s
	umlal2 v25.2d, v27.4s, v11.4s
	umlal2 v26.2d, v27.4s, v2.4s
	ldr q27, [x0, #1312]
	umlal v18.2d, v27.2s, v8.2s
	umlal v19.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v7.4s
	umlal2 v19.2d, v27.4s, v17.4s
	umlal2 v20.2d, v27.4s, v8.4s
	ldr q27, [x0, #1184]
	umlal v22.2d, v27.2s, v0.2s
	umlal v23.2d, v27.2s, v10.2s
	umlal v24.2d, v27.2s, v1.2s
	umlal v25.2d, v27.2s, v11.2s
	umlal v26.2d, v27.2s, v2.2s
	umlal2 v23.2d, v27.4s, v9.4s
	umlal2 v24.2d, v27.4s, v0.4s
	umlal2 v25.2d, v27.4s, v10.4s
	umlal2 v26.2d, v27.4s, v1.4s
	ldr q27, [x0, #1328]
	umlal v18.2d, v27.2s, v7.2s
	umlal v19.2d, v27.2s, v17.2s
	umlal v20.2d, v27.2s, v8.2s
	umlal v21.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v6.4s
	umlal2 v19.2d, v27.4s, v16.4s
	umlal2 v20.2d, v27.4s, v7.4s
	umlal2 v21.2d, v27.4s, v17.4s
	umlal2 v22.2d, v27.4s, v8.4s
	ldr q27, [x0, #1200]
	umlal v24.2d, v27.2s, v0.2s
	umlal v25.2d, v27.2s, v10.2s
	umlal v26.2d, v27.2s, v1.2s
	umlal2 v25.2d, v27.4s, v9.4s
	umlal2 v26.2d, v27.4s, v0.4s
	ldr q27, [x0, #1344]
	umlal v18.2d, v27.2s, v6.2s
	umlal v19.2d, v27.2s, v16.2s
	umlal v20.2d, v27.2s, v7.2s
	umlal v21.2d, v27.2s, v17.2s
	umlal v22.2d, v27.2s, v8.2s
	umlal v23.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v5.4s
	umlal2 v19.2d, v27.4s, v15.4s
	umlal2 v20.2d, v27.4s, v6.4s
	umlal2 v21.2d, v27.4s, v16.4s
	umlal2 v22.2d, v27.4s, v7.4s
	umlal2 v23.2d, v27.4s, v17.4s
	umlal2 v24.2d, v27.4s, v8.4s
	ldr q27, [x0, #1216]
	umlal v26.2d, v27.2s, v0.2s
	ldr q27, [x0, #1360]
	umlal v18.2d, v27.2s, v5.2s
	umlal v19.2d, v27.2s, v15.2s
	umlal v20.2d, v27.2s, v6.2s
	umlal v21.2d, v27.2s, v16.2s
	umlal v22.2d, v27.2s, v7.2s
	umlal v23.2d, v27.2s, v17.2s
	umlal v24.2d, v27.2s, v8.2s
	umlal v25.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v4.4s
	umlal2 v19.2d, v27.4s, v14.4s
	umlal2 v20.2d, v27.4s, v5.4s
	umlal2 v21.2d, v27.4s, v15.4s
	umlal2 v22.2d, v27.4s, v6.4s
	umlal2 v23.2d, v27.4s, v16.4s
	umlal2 v24.2d, v27.4s, v7.4s
	umlal2 v25.2d, v27.4s, v17.4s
	umlal2 v26.2d, v27.4s, v8.4s
	ldr q27, [x0, #1376]
	umlal v18.2d, v27.2s, v4.2s
	umlal v19.2d, v27.2s, v14.2s
	umlal v20.2d, v27.2s, v5.2s
	umlal v21.2d, v27.2s, v15.2s
	umlal v22.2d, v27.2s, v6.2s
	umlal v23.2d, v27.2s, v16.2s
	umlal v24.2d, v27.2s, v7.2s
	umlal v25.2d, v27.2s, v17.2s
	umlal v26.2d, v27.2s, v8.2s
	umlal2 v18.2d, v27.4s, v3.4s
	umlal2 v19.2d, v27.4s, v13.4s
	umlal2 v20.2d, v27.4s, v4.4s
	umlal2 v21.2d, v27.4s, v14.4s
	umlal2 v22.2d, v27.4s, v5.4s
	umlal2 v23.2d, v27.4s, v15.4s
	umlal2 v24.2d, v27.4s, v6.4s
	umlal2 v25.2d, v27.4s, v16.4s
	umlal2 v26.2d, v27.4s, v7.4s
	ldr q27, [x0, #1392]
	umlal v18.2d, v27.2s, v3.2s
	umlal v19.2d, v27.2s, v13.2s
	umlal v20.2d, v27.2s, v4.2s
	umlal v21.2d, v27.2s, v14.2s
	umlal v22.2d, v27.2s, v5.2s
	umlal v23.2d, v27.2s, v15.2s
	umlal v24.2d, v27.2s, v6.2s
	umlal v25.2d, v27.2s, v16.2s
	umlal v26.2d, v27.2s, v7.2s
	umlal2 v18.2d, v27.4s, v2.4s
	umlal2 v19.2d, v27.4s, v12.4s
	umlal2 v20.2d, v27.4s, v3.4s
	umlal2 v21.2d, v27.4s, v13.4s
	umlal2 v22.2d, v27.4s, v4.4s
	umlal2 v23.2d, v27.4s, v14.4s
	umlal2 v24.2d, v27.4s, v5.4s
	umlal2 v25.2d, v27.4s, v15.4s
	umlal2 v26.2d, v27.4s, v6.4s
	ldr q27, [x0, #1408]
	umlal v18.2d, v27.2s, v2.2s
	umlal v19.2d, v27.2s, v12.2s
	umlal v20.2d, v27.2s, v3.2s
	umlal v21.2d, v27.2s, v13.2s
	umlal v22.2d, v27.2s, v4.2s
	umlal v23.2d, v27.2s, v14.2s
	umlal v24.2d, v27.2s, v5.2s
	umlal v25.2d, v27.2s, v15.2s
	umlal v26.2d, v27.2s, v6.2s
	umlal2 v18.2d, v27.4s, v1.4s
	umlal2 v19.2d, v27.4s, v11.4s
	umlal2 v20.2d, v27.4s, v2.4s
	umlal2 v21.2d, v27.4s, v12.4s
	umlal2 v22.2d, v27.4s, v3.4s
	umlal2 v23.2d, v27.4s, v13.4s
	umlal2 v24.2d, v27.4s, v4.4s
	umlal2 v25.2d, v27.4s, v14.4s
	umlal2 v26.2d, v27.4s, v5.4s
	ldr q27, [x0, #1424]
	umlal v18.2d, v27.2s, v1.2s
	umlal v19.2d, v27.2s, v11.2s
	umlal v20.2d, v27.2s, v2.2s
	umlal v21.2d, v27.2s, v12.2s
	umlal v22.2d, v27.2s, v3.2s
	umlal v23.2d, v27.2s, v13.2s
	umlal v24.2d, v27.2s, v4.2s
	umlal v25.2d, v27.2s, v14.2s
	umlal v26.2d, v27.2s, v5.2s
	umlal2 v18.2d, v27.4s, v0.4s
	umlal2 v19.2d, v27.4s, v10.4s
	umlal2 v20.2d, v27.4s, v1.4s
	umlal2 v21.2d, v27.4s, v11.4s
	umlal2 v22.2d, v27.4s, v2.4s
	umlal2 v23.2d, v27.4s, v12.4s
	umlal2 v24.2d, v27.4s, v3.4s
	umlal2 v25.2d, v27.4s, v13.4s
	umlal2 v26.2d, v27.4s, v4.4s
	str q18, [x0, #1584]
	str q19, [x0, #1600]
	str q20, [x0, #1616]
	str q21, [x0, #1632]
	str q22, [x0, #1648]
	str q23, [x0, #1664]
	str q24, [x0, #1680]
	str q25, [x0, #1696]
	str q26, [x0, #1712]
	ldr q27, [x0, #1152]
	umull v18.2d, v27.2s, v14.2s
	umull v19.2d, v27.2s, v5.2s
	umull v20.2d, v27.2s, v15.2s
	umull v21.2d, v27.2s, v6.2s
	umull v22.2d, v27.2s, v16.2s
	umull v23.2d, v27.2s, v7.2s
	umull v24.2d, v27.2s, v17.2s
	umull v25.2d, v27.2s, v8.2s
	umull v26.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v13.4s
	umlal2 v19.2d, v27.4s, v4.4s
	umlal2 v20.2d, v27.4s, v14.4s
	umlal2 v21.2d, v27.4s, v5.4s
	umlal2 v22.2d, v27.4s, v15.4s
	umlal2 v23.2d, v27.4s, v6.4s
	umlal2 v24.2d, v27.4s, v16.4s
	umlal2 v25.2d, v27.4s, v7.4s
	umlal2 v26.2d, v27.4s, v17.4s
	ldr q27, [x0, #1168]
	umlal v18.2d, v27.2s, v13.2s
	umlal v19.2d, v27.2s, v4.2s
	umlal v20.2d, v27.2s, v14.2s
	umlal v21.2d, v27.2s, v5.2s
	umlal v22.2d, v27.2s, v15.2s
	umlal v23.2d, v27.2s, v6.2s
	umlal v24.2d, v27.2s, v16.2s
	umlal v25.2d, v27.2s, v7.2s
	umlal v26.2d, v27.2s, v17.2s
	umlal2 v18.2d, v27.4s, v12.4s
	umlal2 v19.2d, v27.4s, v3.4s
	umlal2 v20.2d, v27.4s, v13.4s
	umlal2 v21.2d, v27.4s, v4.4s
	umlal2 v22.2d, v27.4s, v14.4s
	umlal2 v23.2d, v27.4s, v5.4s
	umlal2 v24.2d, v27.4s, v15.4s
	umlal2 v25.2d, v27.4s, v6.4s
	umlal2 v26.2d, v27.4s, v16.4s
	ldr q27, [x0, #1184]
	umlal v18.2d, v27.2s, v12.2s
	umlal v19.2d, v27.2s, v3.2s
	umlal v20.2d, v27.2s, v13.2s
	umlal v21.2d, v27.2s, v4.2s
	umlal v22.2d, v27.2s, v14.2s
	umlal v23.2d, v27.2s, v5.2s
	umlal v24.2d, v27.2s, v15.2s
	umlal v25.2d, v27.2s, v6.2s
	umlal v26.2d, v27.2s, v16.2s
	umlal2 v18.2d, v27.4s, v11.4s
	umlal2 v19.2d, v27.4s, v2.4s
	umlal2 v20.2d, v27.4s, v12.4s
	umlal2 v21.2d, v27.4s, v3.4s
	umlal2 v22.2d, v27.4s, v13.4s
	umlal2 v23.2d, v27.4s, v4.4s
	umlal2 v24.2d, v27.4s, v14.4s
	umlal2 v25.2d, v27.4s, v5.4s
	umlal2 v26.2d, v27.4s, v15.4s
	ldr q27, [x0, #1200]
	umlal v18.2d, v27.2s, v11.2s
	umlal v19.2d, v27.2s, v2.2s
	umlal v20.2d, v27.2s, v12.2s
	umlal v21.2d, v27.2s, v3.2s
	umlal v22.2d, v27.2s, v13.2s
	umlal v23.2d, v27.2s, v4.2s
	umlal v24.2d, v27.2s, v14.2s
	umlal v25.2d, v27.2s, v5.2s
	umlal v26.2d, v27.2s, v15.2s
	umlal2 v18.2d, v27.4s, v10.4s
	umlal2 v19.2d, v27.4s, v1.4s
	umlal2 v20.2d, v27.4s, v11.4s
	umlal2 v21.2d, v27.4s, v2.4s
	umlal2 v22.2d, v27.4s, v12.4s
	umlal2 v23.2d, v27.4s, v3.4s
	umlal2 v24.2d, v27.4s, v13.4s
	umlal2 v25.2d, v27.4s, v4.4s
	umlal2 v26.2d, v27.4s, v14.4s
	ldr q27, [x0, #1216]
	umlal v18.2d, v27.2s, v10.2s
	umlal v19.2d, v27.2s, v1.2s
	umlal v20.2d, v27.2s, v11.2s
	umlal v21.2d, v27.2s, v2.2s
	umlal v22.2d, v27.2s, v12.2s
	umlal v23.2d, v27.2s, v3.2s
	umlal v24.2d, v27.2s, v13.2s
	umlal v25.2d, v27.2s, v4.2s
	umlal v26.2d, v27.2s, v14.2s
	umlal2 v18.2d, v27.4s, v9.4s
	umlal2 v19.2d, v27.4s, v0.4s
	umlal2 v20.2d, v27.4s, v10.4s
	umlal2 v21.2d, v27.4s, v1.4s
	umlal2 v22.2d, v27.4s, v11.4s
	umlal2 v23.2d, v27.4s, v2.4s
	umlal2 v24.2d, v27.4s, v12.4s
	umlal2 v25.2d, v27.4s, v3.4s
	umlal2 v26.2d, v27.4s, v13.4s
	ldr q27, [x0, #1232]
	umlal v19.2d, v27.2s, v0.2s
	umlal v20.2d, v27.2s, v10.2s
	umlal v21.2d, v27.2s, v1.2s
	umlal v22.2d, v27.2s, v11.2s
	umlal v23.2d, v27.2s, v2.2s
	umlal v24.2d, v27.2s, v12.2s
	umlal v25.2d, v27.2s, v3.2s
	umlal v26.2d, v27.2s, v13.2s
	umlal2 v20.2d, v27.4s, v9.4s
	umlal2 v21.2d, v27.4s, v0.4s
	umlal2 v22.2d, v27.4s, v10.4s
	umlal2 v23.2d, v27.4s, v1.4s
	umlal2 v24.2d, v27.4s, v11.4s
	umlal2 v25.2d, v27.4s, v2.4s
	umlal2 v26.2d, v27.4s, v12.4s
	ldr q27, [x0, #1376]
	umlal v18.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v17.4s
	umlal2 v19.2d, v27.4s, v8.4s
	ldr q27, [x0, #1248]
	umlal v21.2d, v27.2s, v0.2s
	umlal v22.2d, v27.2s, v10.2s
	umlal v23.2d, v27.2s, v1.2s
	umlal v24.2d, v27.2s, v11.2s
	umlal v25.2d, v27.2s, v2.2s
	umlal v26.2d, v27.2s, v12.2s
	umlal2 v22.2d, v27.4s, v9.4s
	umlal2 v23.2d, v27.4s, v0.4s
	umlal2 v24.2d, v27.4s, v10.4s
	umlal2 v25.2d, v27.4s, v1.4s
	umlal2 v26.2d, v27.4s, v11.4s
	ldr q27, [x0, #1392]
	umlal v18.2d, v27.2s, v17.2s
	umlal v19.2d, v27.2s, v8.2s
	umlal v20.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v16.4s
	umlal2 v19.2d, v27.4s, v7.4s
	umlal2 v20.2d, v27.4s, v17.4s
	umlal2 v21.2d, v27.4s, v8.4s
	ldr q27, [x0, #1264]
	umlal v23.2d, v27.2s, v0.2s
	umlal v24.2d, v27.2s, v10.2s
	umlal v25.2d, v27.2s, v1.2s
	umlal v26.2d, v27.2s, v11.2s
	umlal2 v24.2d, v27.4s, v9.4s
	umlal2 v25.2d, v27.4s, v0.4s
	umlal2 v26.2d, v27.4s, v10.4s
	ldr q27, [x0, #1408]
	umlal v18.2d, v27.2s, v16.2s
	umlal v19.2d, v27.2s, v7.2s
	umlal v20.2d, v27.2s, v17.2s
	umlal v21.2d, v27.2s, v8.2s
	umlal v22.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v15.4s
	umlal2 v19.2d, v27.4s, v6.4s
	umlal2 v20.2d, v27.4s, v16.4s
	umlal2 v21.2d, v27.4s, v7.4s
	umlal2 v22.2d, v27.4s, v17.4s
	umlal2 v23.2d, v27.4s, v8.4s
	ldr q27, [x0, #1280]
	umlal v25.2d, v27.2s, v0.2s
	umlal v26.2d, v27.2s, v10.2s
	umlal2 v26.2d, v27.4s, v9.4s
	ldr q27, [x0, #1424]
	umlal v18.2d, v27.2s, v15.2s
	umlal v19.2d, v27.2s, v6.2s
	umlal v20.2d, v27.2s, v16.2s
	umlal v21.2d, v27.2s, v7.2s
	umlal v22.2d, v27.2s, v17.2s
	umlal v23.2d, v27.2s, v8.2s
	umlal v24.2d, v27.2s, v9.2s
	umlal2 v18.2d, v27.4s, v14.4s
	umlal2 v19.2d, v27.4s, v5.4s
	umlal2 v20.2d, v27.4s, v15.4s
	umlal2 v21.2d, v27.4s, v6.4s
	umlal2 v22.2d, v27.4s, v16.4s
	umlal2 v23.2d, v27.4s, v7.4s
	umlal2 v24.2d, v27.4s, v17.4s
	umlal2 v25.2d, v27.4s, v8.4s
	ldr q0, [x0, #1584]
	ldr q1, [x0, #1600]
	ldr q2, [x0, #1616]
	ldr q3, [x0, #1632]
	ldr q4, [x0, #1648]
	ldr q5, [x0, #1664]
	ldr q6, [x0, #1680]
	ldr q7, [x0, #1696]
	ldr q8, [x0, #1712]
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	and v25.16b, v25.16b, v31.16b
	usra v25.2d, v24.2d, #29
	and v24.16b, v24.16b, v31.16b
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	usra v22.2d, v21.2d, #29
	and v21.16b, v21.16b, v31.16b
	usra v21.2d, v20.2d, #29
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	and v18.16b, v18.16b, v31.16b
	usra v18.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	usra v6.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	usra v3.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	usra v2.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	ushr v27.2d, v26.2d, #29
	shl v27.2d, v27.2d, #1
	and v26.16b, v26.16b, v31.16b
	usra v26.2d, v25.2d, #29
	and v25.16b, v25.16b, v31.16b
	usra v25.2d, v24.2d, #29
	and v24.16b, v24.16b, v31.16b
	usra v24.2d, v23.2d, #29
	and v23.16b, v23.16b, v31.16b
	usra v23.2d, v22.2d, #29
	and v22.16b, v22.16b, v31.16b
	usra v22.2d, v21.2d, #29
	and v21.16b, v21.16b, v31.16b
	usra v21.2d, v20.2d, #29
	and v20.16b, v20.16b, v31.16b
	usra v20.2d, v19.2d, #29
	and v19.16b, v19.16b, v31.16b
	usra v19.2d, v18.2d, #29
	and v18.16b, v18.16b, v31.16b
	usra v18.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	usra v8.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	usra v7.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	usra v6.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	usra v5.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	usra v4.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	usra v3.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	usra v2.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	usra v1.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	add v0.2d, v0.2d, v27.2d
	shl v1.2d, v1.2d, #29
	add v0.2d, v0.2d, v1.2d
	shl v3.2d, v3.2d, #29
	add v2.2d, v2.2d, v3.2d
	shl v5.2d, v5.2d, #29
	add v4.2d, v4.2d, v5.2d
	shl v7.2d, v7.2d, #29
	add v6.2d, v6.2d, v7.2d
	shl v18.2d, v18.2d, #29
	add v8.2d, v8.2d, v18.2d
	shl v20.2d, v20.2d, #29
	add v19.2d, v19.2d, v20.2d
	shl v22.2d, v22.2d, #29
	add v21.2d, v21.2d, v22.2d
	shl v24.2d, v24.2d, #29
	add v23.2d, v23.2d, v24.2d
	shl v26.2d, v26.2d, #29
	add v25.2d, v25.2d, v26.2d
	ret
	.p2align 6
.globl vg_p521_madd58_neon_head
.p2align 4
vg_p521_madd58_neon_head:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_sqr58
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_dbl58_neon_tail
.p2align 4
vg_p521_dbl58_neon_tail:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #288
	bl vg_p521_sqr58_add
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	bl vg_p521_mul58_add
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_sqr58_add
.p2align 4
vg_p521_sqr58_add:
	add x10, x1, x1
	add x11, x2, x2
	add x12, x3, x3
	add x13, x4, x4
	add x14, x5, x5
	add x15, x6, x6
	add x19, x7, x7
	add x20, x8, x8
	add x21, x9, x9
	mul x22, x11, x21
	umulh x23, x11, x21
	mul x24, x12, x20
	umulh x17, x12, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x19
	umulh x17, x13, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x15
	umulh x17, x14, x15
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x1, x1
	umulh x17, x1, x1
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #864]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	mul x22, x10, x2
	umulh x23, x10, x2
	mul x24, x12, x21
	umulh x17, x12, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x20
	umulh x17, x13, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x19
	umulh x17, x14, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x6
	umulh x17, x15, x6
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #872]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	mul x22, x10, x3
	umulh x23, x10, x3
	mul x24, x13, x21
	umulh x17, x13, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x20
	umulh x17, x14, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x19
	umulh x17, x15, x19
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x2, x2
	umulh x17, x2, x2
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #880]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	mul x22, x10, x4
	umulh x23, x10, x4
	mul x24, x11, x3
	umulh x17, x11, x3
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x14, x21
	umulh x17, x14, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x20
	umulh x17, x15, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x7
	umulh x17, x19, x7
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #888]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	mul x22, x10, x5
	umulh x23, x10, x5
	mul x24, x11, x4
	umulh x17, x11, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x15, x21
	umulh x17, x15, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x20
	umulh x17, x19, x20
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x3, x3
	umulh x17, x3, x3
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #896]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	mul x22, x10, x6
	umulh x23, x10, x6
	mul x24, x11, x5
	umulh x17, x11, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x4
	umulh x17, x12, x4
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x19, x21
	umulh x17, x19, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x8
	umulh x17, x20, x8
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #904]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	mul x22, x10, x7
	umulh x23, x10, x7
	mul x24, x11, x6
	umulh x17, x11, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x5
	umulh x17, x12, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x20, x21
	umulh x17, x20, x21
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x4, x4
	umulh x17, x4, x4
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #912]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	mul x22, x10, x8
	umulh x23, x10, x8
	mul x24, x11, x7
	umulh x17, x11, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x6
	umulh x17, x12, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x5
	umulh x17, x13, x5
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x21, x9
	umulh x17, x21, x9
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #920]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	mul x22, x10, x9
	umulh x23, x10, x9
	mul x24, x11, x8
	umulh x17, x11, x8
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x12, x7
	umulh x17, x12, x7
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x13, x6
	umulh x17, x13, x6
	adds x22, x22, x24
	adc x23, x23, x17
	mul x24, x5, x5
	umulh x17, x5, x5
	adds x22, x22, x24
	adc x23, x23, x17
	ldr x16, [x0, #928]
	movz x17, #0, lsl #0
	adds x22, x22, x16
	adc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
.globl vg_p521_dbl58_neon
.p2align 4
vg_p521_dbl58_neon:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str q8, [x0, #1744]
	str q9, [x0, #1760]
	str q10, [x0, #1776]
	str q11, [x0, #1792]
	str q12, [x0, #1808]
	str q13, [x0, #1824]
	str q14, [x0, #1840]
	str q15, [x0, #1856]
	movi v29.2d, #0
	not v29.16b, v29.16b
	ushr v29.2d, v29.2d, #6
	ushr v31.2d, v29.2d, #29
	shl v29.2d, v29.2d, #2
	movz x16, #4, lsl #0
	movi v28.2d, #0
	mov v28.d[0], x16
	sub v28.2d, v29.2d, v28.2d
	str q28, [x0, #1728]
	ldr q9, [x0, #432]
	ldr q10, [x0, #352]
	ldr q11, [x0, #368]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #448]
	ldr q10, [x0, #368]
	ldr q11, [x0, #384]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #464]
	ldr q10, [x0, #384]
	ldr q11, [x0, #400]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #480]
	ldr q10, [x0, #400]
	ldr q11, [x0, #416]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #496]
	ldr q10, [x0, #416]
	ldr q11, [x0, #432]
	ext v10.16b, v10.16b, v11.16b, #8
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #432
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	mul x25, x1, x10
	shl v27.4s, v0.4s, #1
	umulh x26, x1, x10
	str q27, [x0, #1296]
	stp x25, x26, [x0, #0]
	shl v28.4s, v0.4s, #2
	mul x16, x2, x11
	str q28, [x0, #1440]
	umulh x17, x2, x11
	shl v27.4s, v1.4s, #1
	stp x16, x17, [x0, #16]
	str q27, [x0, #1312]
	adds x25, x25, x16
	shl v28.4s, v1.4s, #2
	adc x26, x26, x17
	str q28, [x0, #1456]
	mul x16, x3, x12
	umulh x17, x3, x12
	shl v27.4s, v2.4s, #1
	stp x16, x17, [x0, #32]
	str q27, [x0, #1328]
	adds x25, x25, x16
	shl v28.4s, v2.4s, #2
	adc x26, x26, x17
	str q28, [x0, #1472]
	mul x16, x4, x13
	shl v27.4s, v3.4s, #1
	umulh x17, x4, x13
	str q27, [x0, #1344]
	stp x16, x17, [x0, #48]
	shl v28.4s, v3.4s, #2
	adds x25, x25, x16
	str q28, [x0, #1488]
	adc x26, x26, x17
	mul x16, x5, x14
	shl v27.4s, v4.4s, #1
	umulh x17, x5, x14
	str q27, [x0, #1360]
	stp x16, x17, [x0, #64]
	shl v28.4s, v4.4s, #2
	adds x25, x25, x16
	str q28, [x0, #1504]
	adc x26, x26, x17
	shl v27.4s, v5.4s, #1
	mul x16, x6, x15
	str q27, [x0, #1376]
	umulh x17, x6, x15
	shl v28.4s, v5.4s, #2
	stp x16, x17, [x0, #80]
	str q28, [x0, #1520]
	adds x25, x25, x16
	adc x26, x26, x17
	shl v27.4s, v6.4s, #1
	mul x16, x7, x19
	str q27, [x0, #1392]
	umulh x17, x7, x19
	shl v28.4s, v6.4s, #2
	stp x16, x17, [x0, #96]
	str q28, [x0, #1536]
	adds x25, x25, x16
	shl v27.4s, v7.4s, #1
	adc x26, x26, x17
	str q27, [x0, #1408]
	mul x16, x8, x20
	shl v28.4s, v7.4s, #2
	umulh x17, x8, x20
	str q28, [x0, #1552]
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	shl v27.4s, v8.4s, #1
	adc x26, x26, x17
	str q27, [x0, #1424]
	mul x16, x9, x21
	shl v28.4s, v8.4s, #2
	umulh x17, x9, x21
	str q28, [x0, #1568]
	stp x16, x17, [x0, #128]
	ext v9.16b, v8.16b, v0.16b, #8
	adds x25, x25, x16
	ext v10.16b, v0.16b, v1.16b, #8
	adc x26, x26, x17
	ext v11.16b, v1.16b, v2.16b, #8
	adds x25, x25, x25
	ext v12.16b, v2.16b, v3.16b, #8
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	ext v13.16b, v3.16b, v4.16b, #8
	subs x25, x25, x16
	ext v14.16b, v4.16b, v5.16b, #8
	sbc x26, x26, x17
	ext v15.16b, v5.16b, v6.16b, #8
	stp x25, x26, [x0, #144]
	ext v16.16b, v6.16b, v7.16b, #8
	ldp x16, x17, [x0, #16]
	ext v17.16b, v7.16b, v8.16b, #8
	subs x25, x25, x16
	umull v18.2d, v0.2s, v0.2s
	sbc x26, x26, x17
	umull2 v20.2d, v0.4s, v0.4s
	stp x25, x26, [x0, #160]
	ldr q27, [x0, #1296]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	umull v19.2d, v27.2s, v10.2s
	sbc x26, x26, x17
	umlal v20.2d, v27.2s, v1.2s
	stp x25, x26, [x0, #176]
	umull v21.2d, v27.2s, v11.2s
	ldp x16, x17, [x0, #48]
	umull v22.2d, v27.2s, v2.2s
	subs x25, x25, x16
	umull v23.2d, v27.2s, v12.2s
	sbc x26, x26, x17
	umull v24.2d, v27.2s, v3.2s
	stp x25, x26, [x0, #192]
	umull v25.2d, v27.2s, v13.2s
	ldp x16, x17, [x0, #64]
	umull v26.2d, v27.2s, v4.2s
	subs x25, x25, x16
	sbc x26, x26, x17
	umlal2 v21.2d, v27.4s, v10.4s
	stp x25, x26, [x0, #208]
	umlal2 v22.2d, v27.4s, v1.4s
	ldp x16, x17, [x0, #80]
	umlal2 v23.2d, v27.4s, v11.4s
	subs x25, x25, x16
	umlal2 v24.2d, v27.4s, v2.4s
	sbc x26, x26, x17
	umlal2 v25.2d, v27.4s, v12.4s
	stp x25, x26, [x0, #224]
	umlal2 v26.2d, v27.4s, v3.4s
	ldp x16, x17, [x0, #96]
	ldr q27, [x0, #1440]
	subs x25, x25, x16
	umlal2 v18.2d, v27.4s, v8.4s
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	umlal v22.2d, v1.2s, v1.2s
	ldp x16, x17, [x0, #112]
	umlal2 v24.2d, v1.4s, v1.4s
	subs x25, x25, x16
	ldr q27, [x0, #1312]
	sbc x26, x26, x17
	umlal v23.2d, v27.2s, v11.2s
	stp x25, x26, [x0, #256]
	umlal v24.2d, v27.2s, v2.2s
	ldp x16, x17, [x0, #128]
	umlal v25.2d, v27.2s, v12.2s
	subs x25, x25, x16
	umlal v26.2d, v27.2s, v3.2s
	sbc x26, x26, x17
	umlal2 v25.2d, v27.4s, v11.4s
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	umlal2 v26.2d, v27.4s, v2.4s
	add x16, x2, x9
	ldr q27, [x0, #1456]
	add x17, x11, x21
	umlal v18.2d, v27.2s, v8.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v9.2s
	umulh x17, x16, x17
	umlal2 v18.2d, v27.4s, v7.4s
	adds x22, x22, x24
	umlal2 v19.2d, v27.4s, v17.4s
	adc x23, x23, x17
	umlal2 v20.2d, v27.4s, v8.4s
	add x16, x3, x8
	add x17, x12, x20
	umlal v26.2d, v2.2s, v2.2s
	mul x24, x16, x17
	ldr q27, [x0, #1472]
	umulh x17, x16, x17
	umlal v18.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umlal v19.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umlal v20.2d, v27.2s, v8.2s
	add x16, x4, x7
	umlal v21.2d, v27.2s, v9.2s
	add x17, x13, x19
	umlal2 v18.2d, v27.4s, v6.4s
	mul x24, x16, x17
	umlal2 v19.2d, v27.4s, v16.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v20.2d, v27.4s, v7.4s
	adc x23, x23, x17
	umlal2 v21.2d, v27.4s, v17.4s
	add x16, x5, x6
	umlal2 v22.2d, v27.4s, v8.4s
	add x17, x14, x15
	ldr q27, [x0, #1488]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v6.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v16.2s
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v17.2s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal v22.2d, v27.2s, v8.2s
	ldp x16, x17, [x0, #144]
	umlal v23.2d, v27.2s, v9.2s
	subs x22, x22, x16
	umlal2 v18.2d, v27.4s, v5.4s
	sbc x23, x23, x17
	umlal2 v19.2d, v27.4s, v15.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v20.2d, v27.4s, v6.4s
	extr x25, x23, x22, #58
	umlal2 v21.2d, v27.4s, v16.4s
	str x16, [x0, #432]
	umlal2 v22.2d, v27.4s, v7.4s
	lsr x26, x23, #58
	umlal2 v23.2d, v27.4s, v17.4s
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	umlal2 v24.2d, v27.4s, v8.4s
	lsl x22, x22, #1
	ldr q27, [x0, #1360]
	add x16, x3, x9
	umlal2 v18.2d, v27.4s, v4.4s
	add x17, x12, x21
	ldr q27, [x0, #1504]
	mul x24, x16, x17
	umlal v18.2d, v27.2s, v5.2s
	umulh x17, x16, x17
	umlal v19.2d, v27.2s, v15.2s
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v6.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v16.2s
	add x16, x4, x8
	add x17, x13, x20
	umlal v22.2d, v27.2s, v7.2s
	mul x24, x16, x17
	umlal v23.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v24.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v25.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v14.4s
	add x16, x5, x7
	umlal2 v20.2d, v27.4s, v5.4s
	add x17, x14, x19
	umlal2 v21.2d, v27.4s, v15.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v6.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v23.2d, v27.4s, v16.4s
	adc x23, x23, x17
	umlal2 v24.2d, v27.4s, v7.4s
	extr x23, x23, x22, #63
	umlal2 v25.2d, v27.4s, v17.4s
	lsl x22, x22, #1
	umlal2 v26.2d, v27.4s, v8.4s
	add x16, x1, x2
	ldr q27, [x0, #1376]
	add x17, x10, x11
	umlal v20.2d, v27.2s, v5.2s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v5.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1520]
	adds x22, x22, x24
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v15.2s
	ldp x16, x17, [x0, #160]
	umlal v22.2d, v27.2s, v6.2s
	subs x22, x22, x16
	umlal v23.2d, v27.2s, v16.2s
	sbc x23, x23, x17
	umlal v24.2d, v27.2s, v7.2s
	adds x22, x22, x25
	umlal v25.2d, v27.2s, v17.2s
	adc x23, x23, x26
	umlal v26.2d, v27.2s, v8.2s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v23.2d, v27.4s, v15.4s
	extr x25, x23, x22, #58
	umlal2 v24.2d, v27.4s, v6.4s
	str x16, [x0, #440]
	lsr x26, x23, #58
	umlal2 v25.2d, v27.4s, v16.4s
	ldp x22, x23, [x0, #16]
	umlal2 v26.2d, v27.4s, v7.4s
	add x16, x4, x9
	ldr q27, [x0, #1392]
	add x17, x13, x21
	umlal v24.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umlal2 v26.2d, v27.4s, v6.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1536]
	adds x22, x22, x24
	umlal v25.2d, v27.2s, v16.2s
	adc x23, x23, x17
	umlal v26.2d, v27.2s, v7.2s
	add x16, x5, x8
	add x17, x14, x20
	str q18, [x0, #1584]
	mul x24, x16, x17
	str q19, [x0, #1600]
	umulh x17, x16, x17
	str q20, [x0, #1616]
	adds x22, x22, x24
	str q21, [x0, #1632]
	adc x23, x23, x17
	str q22, [x0, #1648]
	add x16, x6, x7
	str q23, [x0, #1664]
	add x17, x15, x19
	str q24, [x0, #1680]
	mul x24, x16, x17
	umulh x17, x16, x17
	str q25, [x0, #1696]
	adds x22, x22, x24
	str q26, [x0, #1712]
	adc x23, x23, x17
	ldr q27, [x0, #1296]
	extr x23, x23, x22, #63
	umull v18.2d, v27.2s, v14.2s
	lsl x22, x22, #1
	umull v19.2d, v27.2s, v5.2s
	add x16, x1, x3
	umull v20.2d, v27.2s, v15.2s
	add x17, x10, x12
	umull v21.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umull v22.2d, v27.2s, v16.2s
	umulh x17, x16, x17
	adds x22, x22, x24
	umull v23.2d, v27.2s, v7.2s
	adc x23, x23, x17
	umull v24.2d, v27.2s, v17.2s
	ldp x16, x17, [x0, #176]
	umull v25.2d, v27.2s, v8.2s
	subs x22, x22, x16
	umull v26.2d, v27.2s, v9.2s
	sbc x23, x23, x17
	umlal2 v18.2d, v27.4s, v13.4s
	adds x22, x22, x25
	umlal2 v19.2d, v27.4s, v4.4s
	adc x23, x23, x26
	umlal2 v20.2d, v27.4s, v14.4s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v21.2d, v27.4s, v5.4s
	extr x25, x23, x22, #58
	str x16, [x0, #448]
	umlal2 v22.2d, v27.4s, v15.4s
	lsr x26, x23, #58
	umlal2 v23.2d, v27.4s, v6.4s
	ldp x22, x23, [x0, #96]
	umlal2 v24.2d, v27.4s, v16.4s
	extr x23, x23, x22, #63
	umlal2 v25.2d, v27.4s, v7.4s
	lsl x22, x22, #1
	umlal2 v26.2d, v27.4s, v17.4s
	add x16, x5, x9
	ldr q27, [x0, #1312]
	add x17, x14, x21
	umlal v18.2d, v27.2s, v13.2s
	mul x24, x16, x17
	umlal v19.2d, v27.2s, v4.2s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal v20.2d, v27.2s, v14.2s
	adc x23, x23, x17
	umlal v21.2d, v27.2s, v5.2s
	add x16, x6, x8
	umlal v22.2d, v27.2s, v15.2s
	add x17, x15, x20
	umlal v23.2d, v27.2s, v6.2s
	mul x24, x16, x17
	umlal v24.2d, v27.2s, v16.2s
	umulh x17, x16, x17
	umlal v25.2d, v27.2s, v7.2s
	adds x22, x22, x24
	umlal v26.2d, v27.2s, v17.2s
	adc x23, x23, x17
	umlal2 v18.2d, v27.4s, v12.4s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal2 v19.2d, v27.4s, v3.4s
	add x16, x1, x4
	umlal2 v20.2d, v27.4s, v13.4s
	add x17, x10, x13
	umlal2 v21.2d, v27.4s, v4.4s
	mul x24, x16, x17
	umlal2 v22.2d, v27.4s, v14.4s
	umulh x17, x16, x17
	umlal2 v23.2d, v27.4s, v5.4s
	adds x22, x22, x24
	umlal2 v24.2d, v27.4s, v15.4s
	adc x23, x23, x17
	umlal2 v25.2d, v27.4s, v6.4s
	add x16, x2, x3
	umlal2 v26.2d, v27.4s, v16.4s
	add x17, x11, x12
	mul x24, x16, x17
	umlal2 v19.2d, v2.4s, v2.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1328]
	adds x22, x22, x24
	umlal v18.2d, v27.2s, v12.2s
	adc x23, x23, x17
	umlal v19.2d, v27.2s, v3.2s
	ldp x16, x17, [x0, #192]
	umlal v20.2d, v27.2s, v13.2s
	subs x22, x22, x16
	umlal v21.2d, v27.2s, v4.2s
	sbc x23, x23, x17
	umlal v22.2d, v27.2s, v14.2s
	adds x22, x22, x25
	umlal v23.2d, v27.2s, v5.2s
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	umlal v24.2d, v27.2s, v15.2s
	extr x25, x23, x22, #58
	umlal v25.2d, v27.2s, v6.2s
	str x16, [x0, #456]
	umlal v26.2d, v27.2s, v16.2s
	lsr x26, x23, #58
	umlal2 v20.2d, v27.4s, v12.4s
	ldp x22, x23, [x0, #32]
	umlal2 v21.2d, v27.4s, v3.4s
	add x16, x6, x9
	umlal2 v22.2d, v27.4s, v13.4s
	add x17, x15, x21
	umlal2 v23.2d, v27.4s, v4.4s
	mul x24, x16, x17
	umlal2 v24.2d, v27.4s, v14.4s
	umulh x17, x16, x17
	adds x22, x22, x24
	umlal2 v25.2d, v27.4s, v5.4s
	adc x23, x23, x17
	umlal2 v26.2d, v27.4s, v15.4s
	add x16, x7, x8
	umlal v21.2d, v3.2s, v3.2s
	add x17, x19, x20
	umlal2 v23.2d, v3.4s, v3.4s
	mul x24, x16, x17
	ldr q27, [x0, #1344]
	umulh x17, x16, x17
	umlal v22.2d, v27.2s, v13.2s
	adds x22, x22, x24
	umlal v23.2d, v27.2s, v4.2s
	adc x23, x23, x17
	umlal v24.2d, v27.2s, v14.2s
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	umlal v25.2d, v27.2s, v5.2s
	add x16, x1, x5
	umlal v26.2d, v27.2s, v15.2s
	add x17, x10, x14
	umlal2 v24.2d, v27.4s, v13.4s
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v4.4s
	umulh x17, x16, x17
	umlal2 v26.2d, v27.4s, v14.4s
	adds x22, x22, x24
	umlal v25.2d, v4.2s, v4.2s
	adc x23, x23, x17
	ldr q27, [x0, #1360]
	add x16, x2, x4
	umlal v26.2d, v27.2s, v14.2s
	add x17, x11, x13
	mul x24, x16, x17
	ldr q27, [x0, #1520]
	umulh x17, x16, x17
	umlal v18.2d, v27.2s, v9.2s
	adds x22, x22, x24
	umlal2 v18.2d, v27.4s, v17.4s
	adc x23, x23, x17
	umlal2 v19.2d, v27.4s, v8.4s
	ldp x16, x17, [x0, #208]
	ldr q27, [x0, #1536]
	subs x22, x22, x16
	umlal v18.2d, v27.2s, v17.2s
	sbc x23, x23, x17
	umlal v19.2d, v27.2s, v8.2s
	adds x22, x22, x25
	adc x23, x23, x26
	umlal v20.2d, v27.2s, v9.2s
	and x16, x22, #0x3ffffffffffffff
	umlal2 v18.2d, v27.4s, v16.4s
	extr x25, x23, x22, #58
	umlal2 v19.2d, v27.4s, v7.4s
	str x16, [x0, #464]
	umlal2 v20.2d, v27.4s, v17.4s
	lsr x26, x23, #58
	umlal2 v21.2d, v27.4s, v8.4s
	ldp x22, x23, [x0, #112]
	ldr q27, [x0, #1408]
	extr x23, x23, x22, #63
	umlal v19.2d, v27.2s, v7.2s
	lsl x22, x22, #1
	umlal2 v21.2d, v27.4s, v7.4s
	add x16, x7, x9
	add x17, x19, x21
	ldr q27, [x0, #1552]
	mul x24, x16, x17
	umlal v20.2d, v27.2s, v17.2s
	umulh x17, x16, x17
	umlal v21.2d, v27.2s, v8.2s
	adds x22, x22, x24
	umlal v22.2d, v27.2s, v9.2s
	adc x23, x23, x17
	umlal2 v22.2d, v27.4s, v17.4s
	extr x23, x23, x22, #63
	umlal2 v23.2d, v27.4s, v8.4s
	lsl x22, x22, #1
	ldr q27, [x0, #1424]
	add x16, x1, x6
	umlal v23.2d, v27.2s, v8.2s
	add x17, x10, x15
	mul x24, x16, x17
	umlal2 v25.2d, v27.4s, v8.4s
	umulh x17, x16, x17
	ldr q27, [x0, #1568]
	adds x22, x22, x24
	umlal v24.2d, v27.2s, v9.2s
	adc x23, x23, x17
	ldr q0, [x0, #1584]
	add x16, x2, x5
	ldr q1, [x0, #1600]
	add x17, x11, x14
	ldr q2, [x0, #1616]
	mul x24, x16, x17
	ldr q3, [x0, #1632]
	umulh x17, x16, x17
	ldr q4, [x0, #1648]
	adds x22, x22, x24
	adc x23, x23, x17
	ldr q5, [x0, #1664]
	add x16, x3, x4
	ldr q6, [x0, #1680]
	add x17, x12, x13
	ldr q7, [x0, #1696]
	mul x24, x16, x17
	ldr q8, [x0, #1712]
	umulh x17, x16, x17
	ushr v27.2d, v26.2d, #29
	adds x22, x22, x24
	shl v27.2d, v27.2d, #1
	adc x23, x23, x17
	and v26.16b, v26.16b, v31.16b
	ldp x16, x17, [x0, #224]
	usra v26.2d, v25.2d, #29
	subs x22, x22, x16
	sbc x23, x23, x17
	and v25.16b, v25.16b, v31.16b
	adds x22, x22, x25
	usra v25.2d, v24.2d, #29
	adc x23, x23, x26
	and v24.16b, v24.16b, v31.16b
	and x16, x22, #0x3ffffffffffffff
	usra v24.2d, v23.2d, #29
	extr x25, x23, x22, #58
	and v23.16b, v23.16b, v31.16b
	str x16, [x0, #472]
	usra v23.2d, v22.2d, #29
	lsr x26, x23, #58
	and v22.16b, v22.16b, v31.16b
	ldp x22, x23, [x0, #48]
	usra v22.2d, v21.2d, #29
	add x16, x8, x9
	add x17, x20, x21
	and v21.16b, v21.16b, v31.16b
	mul x24, x16, x17
	usra v21.2d, v20.2d, #29
	umulh x17, x16, x17
	and v20.16b, v20.16b, v31.16b
	adds x22, x22, x24
	usra v20.2d, v19.2d, #29
	adc x23, x23, x17
	and v19.16b, v19.16b, v31.16b
	extr x23, x23, x22, #63
	usra v19.2d, v18.2d, #29
	lsl x22, x22, #1
	and v18.16b, v18.16b, v31.16b
	add x16, x1, x7
	usra v18.2d, v8.2d, #29
	add x17, x10, x19
	mul x24, x16, x17
	and v8.16b, v8.16b, v31.16b
	umulh x17, x16, x17
	usra v8.2d, v7.2d, #29
	adds x22, x22, x24
	and v7.16b, v7.16b, v31.16b
	adc x23, x23, x17
	usra v7.2d, v6.2d, #29
	add x16, x2, x6
	and v6.16b, v6.16b, v31.16b
	add x17, x11, x15
	usra v6.2d, v5.2d, #29
	mul x24, x16, x17
	and v5.16b, v5.16b, v31.16b
	umulh x17, x16, x17
	usra v5.2d, v4.2d, #29
	adds x22, x22, x24
	adc x23, x23, x17
	and v4.16b, v4.16b, v31.16b
	add x16, x3, x5
	usra v4.2d, v3.2d, #29
	add x17, x12, x14
	and v3.16b, v3.16b, v31.16b
	mul x24, x16, x17
	usra v3.2d, v2.2d, #29
	umulh x17, x16, x17
	and v2.16b, v2.16b, v31.16b
	adds x22, x22, x24
	usra v2.2d, v1.2d, #29
	adc x23, x23, x17
	and v1.16b, v1.16b, v31.16b
	ldp x16, x17, [x0, #240]
	usra v1.2d, v0.2d, #29
	subs x22, x22, x16
	sbc x23, x23, x17
	and v0.16b, v0.16b, v31.16b
	adds x22, x22, x25
	add v0.2d, v0.2d, v27.2d
	adc x23, x23, x26
	ushr v27.2d, v26.2d, #29
	and x16, x22, #0x3ffffffffffffff
	shl v27.2d, v27.2d, #1
	extr x25, x23, x22, #58
	and v26.16b, v26.16b, v31.16b
	str x16, [x0, #480]
	usra v26.2d, v25.2d, #29
	lsr x26, x23, #58
	and v25.16b, v25.16b, v31.16b
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	usra v25.2d, v24.2d, #29
	lsl x22, x22, #1
	and v24.16b, v24.16b, v31.16b
	extr x23, x23, x22, #63
	usra v24.2d, v23.2d, #29
	lsl x22, x22, #1
	and v23.16b, v23.16b, v31.16b
	add x16, x1, x8
	usra v23.2d, v22.2d, #29
	add x17, x10, x20
	and v22.16b, v22.16b, v31.16b
	mul x24, x16, x17
	usra v22.2d, v21.2d, #29
	umulh x17, x16, x17
	and v21.16b, v21.16b, v31.16b
	adds x22, x22, x24
	adc x23, x23, x17
	usra v21.2d, v20.2d, #29
	add x16, x2, x7
	and v20.16b, v20.16b, v31.16b
	add x17, x11, x19
	usra v20.2d, v19.2d, #29
	mul x24, x16, x17
	and v19.16b, v19.16b, v31.16b
	umulh x17, x16, x17
	usra v19.2d, v18.2d, #29
	adds x22, x22, x24
	and v18.16b, v18.16b, v31.16b
	adc x23, x23, x17
	usra v18.2d, v8.2d, #29
	add x16, x3, x6
	and v8.16b, v8.16b, v31.16b
	add x17, x12, x15
	mul x24, x16, x17
	usra v8.2d, v7.2d, #29
	umulh x17, x16, x17
	and v7.16b, v7.16b, v31.16b
	adds x22, x22, x24
	usra v7.2d, v6.2d, #29
	adc x23, x23, x17
	and v6.16b, v6.16b, v31.16b
	add x16, x4, x5
	usra v6.2d, v5.2d, #29
	add x17, x13, x14
	and v5.16b, v5.16b, v31.16b
	mul x24, x16, x17
	usra v5.2d, v4.2d, #29
	umulh x17, x16, x17
	and v4.16b, v4.16b, v31.16b
	adds x22, x22, x24
	adc x23, x23, x17
	usra v4.2d, v3.2d, #29
	ldp x16, x17, [x0, #256]
	and v3.16b, v3.16b, v31.16b
	subs x22, x22, x16
	usra v3.2d, v2.2d, #29
	sbc x23, x23, x17
	and v2.16b, v2.16b, v31.16b
	adds x22, x22, x25
	usra v2.2d, v1.2d, #29
	adc x23, x23, x26
	and v1.16b, v1.16b, v31.16b
	and x16, x22, #0x3ffffffffffffff
	usra v1.2d, v0.2d, #29
	extr x25, x23, x22, #58
	and v0.16b, v0.16b, v31.16b
	str x16, [x0, #488]
	lsr x26, x23, #58
	add v0.2d, v0.2d, v27.2d
	ldp x22, x23, [x0, #64]
	shl v1.2d, v1.2d, #29
	extr x23, x23, x22, #63
	add v0.2d, v0.2d, v1.2d
	lsl x22, x22, #1
	shl v3.2d, v3.2d, #29
	add x16, x1, x9
	add v2.2d, v2.2d, v3.2d
	add x17, x10, x21
	shl v5.2d, v5.2d, #29
	mul x24, x16, x17
	add v4.2d, v4.2d, v5.2d
	umulh x17, x16, x17
	shl v7.2d, v7.2d, #29
	adds x22, x22, x24
	adc x23, x23, x17
	add v6.2d, v6.2d, v7.2d
	add x16, x2, x8
	shl v18.2d, v18.2d, #29
	add x17, x11, x20
	add v8.2d, v8.2d, v18.2d
	mul x24, x16, x17
	shl v20.2d, v20.2d, #29
	umulh x17, x16, x17
	add v19.2d, v19.2d, v20.2d
	adds x22, x22, x24
	shl v22.2d, v22.2d, #29
	adc x23, x23, x17
	add v21.2d, v21.2d, v22.2d
	add x16, x3, x7
	shl v24.2d, v24.2d, #29
	add x17, x12, x19
	mul x24, x16, x17
	add v23.2d, v23.2d, v24.2d
	umulh x17, x16, x17
	shl v26.2d, v26.2d, #29
	adds x22, x22, x24
	add v25.2d, v25.2d, v26.2d
	adc x23, x23, x17
	zip1 v27.2d, v0.2d, v2.2d
	add x16, x4, x6
	zip2 v28.2d, v0.2d, v2.2d
	add x17, x13, x15
	str q27, [x0, #576]
	mul x24, x16, x17
	str q28, [x0, #720]
	umulh x17, x16, x17
	zip1 v27.2d, v4.2d, v6.2d
	adds x22, x22, x24
	adc x23, x23, x17
	zip2 v28.2d, v4.2d, v6.2d
	ldp x16, x17, [x0, #272]
	str q27, [x0, #592]
	subs x22, x22, x16
	str q28, [x0, #736]
	sbc x23, x23, x17
	zip1 v27.2d, v8.2d, v19.2d
	adds x22, x22, x25
	zip2 v28.2d, v8.2d, v19.2d
	adc x23, x23, x26
	str q27, [x0, #608]
	and x16, x22, #0x3ffffffffffffff
	str q28, [x0, #752]
	extr x25, x23, x22, #58
	zip1 v27.2d, v21.2d, v23.2d
	str x16, [x0, #496]
	lsr x26, x23, #58
	zip2 v28.2d, v21.2d, v23.2d
	ldp x16, x17, [x0, #432]
	str q27, [x0, #624]
	extr x26, x26, x25, #57
	str q28, [x0, #768]
	lsl x25, x25, #1
	zip1 v27.2d, v25.2d, v25.2d
	and x25, x25, #0x3ffffffffffffff
	zip2 v28.2d, v25.2d, v25.2d
	add x16, x16, x25
	str q27, [x0, #640]
	add x17, x17, x26
	str q28, [x0, #784]
	stp x16, x17, [x0, #432]
	ldr q9, [x0, #720]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #288]
	ldr q12, [x0, #1728]
	add v10.2d, v10.2d, v12.2d
	ldr q12, [x0, #576]
	sub v10.2d, v10.2d, v12.2d
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #304]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #592]
	sub v10.2d, v10.2d, v12.2d
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #320]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #608]
	sub v10.2d, v10.2d, v12.2d
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #336]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #624]
	sub v10.2d, v10.2d, v12.2d
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #352]
	add v10.2d, v10.2d, v29.2d
	ldr q12, [x0, #640]
	sub v10.2d, v10.2d, v12.2d
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	str q0, [x0, #1152]
	shl v27.4s, v0.4s, #1
	str q27, [x0, #1296]
	str q1, [x0, #1168]
	shl v27.4s, v1.4s, #1
	str q27, [x0, #1312]
	str q2, [x0, #1184]
	shl v27.4s, v2.4s, #1
	str q27, [x0, #1328]
	str q3, [x0, #1200]
	shl v27.4s, v3.4s, #1
	str q27, [x0, #1344]
	str q4, [x0, #1216]
	shl v27.4s, v4.4s, #1
	str q27, [x0, #1360]
	str q5, [x0, #1232]
	shl v27.4s, v5.4s, #1
	str q27, [x0, #1376]
	str q6, [x0, #1248]
	shl v27.4s, v6.4s, #1
	str q27, [x0, #1392]
	str q7, [x0, #1264]
	shl v27.4s, v7.4s, #1
	str q27, [x0, #1408]
	str q8, [x0, #1280]
	shl v27.4s, v8.4s, #1
	str q27, [x0, #1424]
	ldr q9, [x0, #720]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #288]
	ldr q12, [x0, #576]
	add v10.2d, v10.2d, v12.2d
	trn1 v0.2d, v9.2d, v10.2d
	trn2 v1.2d, v9.2d, v10.2d
	ldr q9, [x0, #736]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #304]
	ldr q12, [x0, #592]
	add v10.2d, v10.2d, v12.2d
	trn1 v2.2d, v9.2d, v10.2d
	trn2 v3.2d, v9.2d, v10.2d
	ldr q9, [x0, #752]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #320]
	ldr q12, [x0, #608]
	add v10.2d, v10.2d, v12.2d
	trn1 v4.2d, v9.2d, v10.2d
	trn2 v5.2d, v9.2d, v10.2d
	ldr q9, [x0, #768]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #336]
	ldr q12, [x0, #624]
	add v10.2d, v10.2d, v12.2d
	trn1 v6.2d, v9.2d, v10.2d
	trn2 v7.2d, v9.2d, v10.2d
	ldr q9, [x0, #784]
	shl v9.2d, v9.2d, #1
	ldr q10, [x0, #352]
	ldr q12, [x0, #640]
	add v10.2d, v10.2d, v12.2d
	trn1 v8.2d, v9.2d, v10.2d
	ushr v9.2d, v29.2d, #2
	ushr v18.2d, v8.2d, #58
	shl v18.2d, v18.2d, #1
	and v8.16b, v8.16b, v9.16b
	usra v8.2d, v7.2d, #58
	and v7.16b, v7.16b, v9.16b
	usra v7.2d, v6.2d, #58
	and v6.16b, v6.16b, v9.16b
	usra v6.2d, v5.2d, #58
	and v5.16b, v5.16b, v9.16b
	usra v5.2d, v4.2d, #58
	and v4.16b, v4.16b, v9.16b
	usra v4.2d, v3.2d, #58
	and v3.16b, v3.16b, v9.16b
	usra v3.2d, v2.2d, #58
	and v2.16b, v2.16b, v9.16b
	usra v2.2d, v1.2d, #58
	and v1.16b, v1.16b, v9.16b
	usra v1.2d, v0.2d, #58
	and v0.16b, v0.16b, v9.16b
	add v0.2d, v0.2d, v18.2d
	ushr v9.2d, v0.2d, #29
	and v0.16b, v0.16b, v31.16b
	uzp1 v0.4s, v0.4s, v9.4s
	ushr v10.2d, v1.2d, #29
	and v1.16b, v1.16b, v31.16b
	uzp1 v1.4s, v1.4s, v10.4s
	ushr v11.2d, v2.2d, #29
	and v2.16b, v2.16b, v31.16b
	uzp1 v2.4s, v2.4s, v11.4s
	ushr v12.2d, v3.2d, #29
	and v3.16b, v3.16b, v31.16b
	uzp1 v3.4s, v3.4s, v12.4s
	ushr v13.2d, v4.2d, #29
	and v4.16b, v4.16b, v31.16b
	uzp1 v4.4s, v4.4s, v13.4s
	ushr v14.2d, v5.2d, #29
	and v5.16b, v5.16b, v31.16b
	uzp1 v5.4s, v5.4s, v14.4s
	ushr v15.2d, v6.2d, #29
	and v6.16b, v6.16b, v31.16b
	uzp1 v6.4s, v6.4s, v15.4s
	ushr v16.2d, v7.2d, #29
	and v7.16b, v7.16b, v31.16b
	uzp1 v7.4s, v7.4s, v16.4s
	ushr v17.2d, v8.2d, #29
	and v8.16b, v8.16b, v31.16b
	uzp1 v8.4s, v8.4s, v17.4s
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x30, #0
	bl vg_p521_mul58_neon_scalar
	add x30, x27, #0
	ldr q8, [x0, #1744]
	ldr q9, [x0, #1760]
	ldr q10, [x0, #1776]
	ldr q11, [x0, #1792]
	ldr q12, [x0, #1808]
	ldr q13, [x0, #1824]
	ldr q14, [x0, #1840]
	ldr q15, [x0, #1856]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_ecdh_digit58
.p2align 4
vg_p521_ecdh_digit58:
	umov x14, v30.d[0]
	umov x15, v30.d[1]
	add x27, x0, #1080
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsr x10, x9, #59
	extr x9, x9, x8, #59
	extr x8, x8, x7, #59
	extr x7, x7, x6, #59
	extr x6, x6, x5, #59
	extr x5, x5, x4, #59
	extr x4, x4, x3, #59
	extr x3, x3, x2, #59
	extr x2, x2, x1, #59
	lsl x1, x1, #5
	add x27, x0, #1080
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	lsr x17, x10, #4
	sub x17, x17, #1
	eor x17, x10, x17
	movz x16, #15, lsl #0
	and x17, x17, x16
	dup v24.2d, x17
	lsr x10, x10, #1
	add x16, x0, #1872
	movz x17, #1, lsl #0
	dup v20.2d, x17
	movi v19.2d, #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	cmeq v18.2d, v19.2d, v24.2d
	add v19.2d, v19.2d, v20.2d
	ldr q17, [x16, #0]
	bit v0.16b, v17.16b, v18.16b
	ldr q17, [x16, #16]
	bit v1.16b, v17.16b, v18.16b
	ldr q17, [x16, #32]
	bit v2.16b, v17.16b, v18.16b
	ldr q17, [x16, #48]
	bit v3.16b, v17.16b, v18.16b
	ldr q17, [x16, #64]
	bit v4.16b, v17.16b, v18.16b
	ldr q17, [x16, #80]
	bit v5.16b, v17.16b, v18.16b
	ldr q17, [x16, #96]
	bit v6.16b, v17.16b, v18.16b
	ldr q17, [x16, #112]
	bit v7.16b, v17.16b, v18.16b
	ldr q17, [x16, #128]
	bit v16.16b, v17.16b, v18.16b
	add x16, x16, #216
	add x16, x0, #936
	str q0, [x16, #0]
	str q1, [x16, #16]
	str q2, [x16, #32]
	str q3, [x16, #48]
	str q4, [x16, #64]
	str q5, [x16, #80]
	str q6, [x16, #96]
	str q7, [x16, #112]
	str q16, [x16, #128]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	movz x17, #8, lsl #0
	subs x16, x10, x17
	sub x16, x22, x1
	csel x1, x1, x16, hs
	sub x16, x23, x2
	csel x2, x2, x16, hs
	sub x16, x23, x3
	csel x3, x3, x16, hs
	sub x16, x23, x4
	csel x4, x4, x16, hs
	sub x16, x23, x5
	csel x5, x5, x16, hs
	sub x16, x23, x6
	csel x6, x6, x16, hs
	sub x16, x23, x7
	csel x7, x7, x16, hs
	sub x16, x23, x8
	csel x8, x8, x16, hs
	sub x16, x23, x9
	csel x9, x9, x16, hs
	add x27, x0, #1008
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	mov v30.d[0], x14
	mov v30.d[1], x15
	ret
	.p2align 6
.globl vg_p521_tback58
.p2align 4
vg_p521_tback58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v24.d[0], x30
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, #0x3ffffffffffffff
	extr x2, x3, x2, #49
	and x2, x2, #0x3ffffffffffffff
	extr x3, x4, x3, #43
	and x3, x3, #0x3ffffffffffffff
	extr x4, x5, x4, #37
	and x4, x4, #0x3ffffffffffffff
	extr x5, x6, x5, #31
	and x5, x5, #0x3ffffffffffffff
	extr x6, x7, x6, #25
	and x6, x6, #0x3ffffffffffffff
	extr x7, x8, x7, #19
	and x7, x7, #0x3ffffffffffffff
	extr x8, x9, x8, #13
	and x8, x8, #0x3ffffffffffffff
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #432
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	umov x16, v26.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
20:
	umov x16, v30.d[0]
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	ldp x1, x2, [x17, #0]
	ldp x3, x4, [x17, #16]
	ldp x5, x6, [x17, #32]
	ldp x7, x8, [x17, #48]
	ldr x9, [x17, #64]
	add x27, x0, #720
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #72]
	ldp x3, x4, [x17, #88]
	ldp x5, x6, [x17, #104]
	ldp x7, x8, [x17, #120]
	ldr x9, [x17, #136]
	add x27, x0, #792
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	ldp x1, x2, [x17, #144]
	ldp x3, x4, [x17, #160]
	ldp x5, x6, [x17, #176]
	ldp x7, x8, [x17, #192]
	ldr x9, [x17, #208]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl vg_p521_mul58
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_sqr58
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl vg_p521_mul58
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_mul58
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #792
	bl vg_p521_mul58
	umov x16, v30.d[0]
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #0]
	stp x3, x4, [x17, #16]
	stp x5, x6, [x17, #32]
	stp x7, x8, [x17, #48]
	str x9, [x17, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #72]
	stp x3, x4, [x17, #88]
	stp x5, x6, [x17, #104]
	stp x7, x8, [x17, #120]
	str x9, [x17, #136]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 20b
	umov x30, v24.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_mul58
.p2align 4
vg_p521_mul58:
	mul x25, x1, x10
	umulh x26, x1, x10
	stp x25, x26, [x0, #0]
	mul x16, x2, x11
	umulh x17, x2, x11
	stp x16, x17, [x0, #16]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x3, x12
	umulh x17, x3, x12
	stp x16, x17, [x0, #32]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x4, x13
	umulh x17, x4, x13
	stp x16, x17, [x0, #48]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x5, x14
	umulh x17, x5, x14
	stp x16, x17, [x0, #64]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x6, x15
	umulh x17, x6, x15
	stp x16, x17, [x0, #80]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x7, x19
	umulh x17, x7, x19
	stp x16, x17, [x0, #96]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x8, x20
	umulh x17, x8, x20
	stp x16, x17, [x0, #112]
	adds x25, x25, x16
	adc x26, x26, x17
	mul x16, x9, x21
	umulh x17, x9, x21
	stp x16, x17, [x0, #128]
	adds x25, x25, x16
	adc x26, x26, x17
	adds x25, x25, x25
	adc x26, x26, x26
	ldp x16, x17, [x0, #0]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #144]
	ldp x16, x17, [x0, #16]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #160]
	ldp x16, x17, [x0, #32]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #176]
	ldp x16, x17, [x0, #48]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #192]
	ldp x16, x17, [x0, #64]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #208]
	ldp x16, x17, [x0, #80]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #224]
	ldp x16, x17, [x0, #96]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #240]
	ldp x16, x17, [x0, #112]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #256]
	ldp x16, x17, [x0, #128]
	subs x25, x25, x16
	sbc x26, x26, x17
	stp x25, x26, [x0, #272]
	ldp x22, x23, [x0, #0]
	add x16, x2, x9
	add x17, x11, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x8
	add x17, x12, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x7
	add x17, x13, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x6
	add x17, x14, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	ldp x16, x17, [x0, #144]
	subs x22, x22, x16
	sbc x23, x23, x17
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #0]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #80]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x3, x9
	add x17, x12, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x8
	add x17, x13, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x7
	add x17, x14, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x2
	add x17, x10, x11
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #160]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #8]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #16]
	add x16, x4, x9
	add x17, x13, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x5, x8
	add x17, x14, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x7
	add x17, x15, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x3
	add x17, x10, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #176]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #16]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #96]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x5, x9
	add x17, x14, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x6, x8
	add x17, x15, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x4
	add x17, x10, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x3
	add x17, x11, x12
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #192]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #24]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #32]
	add x16, x6, x9
	add x17, x15, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x7, x8
	add x17, x19, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x5
	add x17, x10, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x4
	add x17, x11, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #208]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #32]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #112]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x7, x9
	add x17, x19, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x6
	add x17, x10, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x5
	add x17, x11, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x4
	add x17, x12, x13
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #224]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #40]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #48]
	add x16, x8, x9
	add x17, x20, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x7
	add x17, x10, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x6
	add x17, x11, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x5
	add x17, x12, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #240]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #48]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #128]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x8
	add x17, x10, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x7
	add x17, x11, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x6
	add x17, x12, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x5
	add x17, x13, x14
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #256]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #56]
	lsr x26, x23, #58
	ldp x22, x23, [x0, #64]
	extr x23, x23, x22, #63
	lsl x22, x22, #1
	add x16, x1, x9
	add x17, x10, x21
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x2, x8
	add x17, x11, x20
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x3, x7
	add x17, x12, x19
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	add x16, x4, x6
	add x17, x13, x15
	mul x24, x16, x17
	umulh x17, x16, x17
	adds x22, x22, x24
	adc x23, x23, x17
	ldp x16, x17, [x0, #272]
	subs x22, x22, x16
	sbc x23, x23, x17
	adds x22, x22, x25
	adc x23, x23, x26
	and x16, x22, #0x3ffffffffffffff
	extr x25, x23, x22, #58
	str x16, [x27, #64]
	lsr x26, x23, #58
	ldp x16, x17, [x27, #0]
	extr x26, x26, x25, #57
	lsl x25, x25, #1
	and x25, x25, #0x3ffffffffffffff
	add x16, x16, x25
	add x17, x17, x26
	stp x16, x17, [x27, #0]
	ret
	.p2align 6
.globl vg_p521_ecdh_table58
.p2align 4
vg_p521_ecdh_table58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v25.2d, x30
	ldr x1, [x0, #2800]
	str x1, [x0, #5248]
	ldr x1, [x0, #2808]
	str x1, [x0, #5256]
	ldr x1, [x0, #2816]
	str x1, [x0, #5264]
	ldr x1, [x0, #2824]
	str x1, [x0, #5272]
	ldr x1, [x0, #2832]
	str x1, [x0, #5280]
	ldr x1, [x0, #2840]
	str x1, [x0, #5288]
	ldr x1, [x0, #2848]
	str x1, [x0, #5296]
	ldr x1, [x0, #2856]
	str x1, [x0, #5304]
	ldr x1, [x0, #2864]
	str x1, [x0, #5312]
	ldr x1, [x0, #3160]
	str x1, [x0, #5320]
	ldr x1, [x0, #3168]
	str x1, [x0, #5328]
	ldr x1, [x0, #3176]
	str x1, [x0, #5336]
	ldr x1, [x0, #3184]
	str x1, [x0, #5344]
	ldr x1, [x0, #3192]
	str x1, [x0, #5352]
	ldr x1, [x0, #3200]
	str x1, [x0, #5360]
	ldr x1, [x0, #3208]
	str x1, [x0, #5368]
	ldr x1, [x0, #3216]
	str x1, [x0, #5376]
	ldr x1, [x0, #3224]
	str x1, [x0, #5384]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #5328]
	str x27, [x0, #5336]
	mov v30.d[1], x20
	movz x16, #16, lsl #0
	mov v26.d[0], x16
	bl vg_p521_tfwd58
	umov x20, v30.d[1]
	ldr x26, [x0, #5328]
	ldr x27, [x0, #5336]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5248]
	ldr x9, [x0, #5256]
	ldr x10, [x0, #5264]
	ldr x11, [x0, #5272]
	ldr x12, [x0, #5280]
	ldr x13, [x0, #5288]
	ldr x14, [x0, #5296]
	ldr x15, [x0, #5304]
	ldr x21, [x0, #5312]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5320]
	adds x8, x8, x2
	ldr x2, [x0, #5328]
	adcs x9, x9, x2
	ldr x2, [x0, #5336]
	adcs x10, x10, x2
	ldr x2, [x0, #5344]
	adcs x11, x11, x2
	ldr x2, [x0, #5352]
	adcs x12, x12, x2
	ldr x2, [x0, #5360]
	adcs x13, x13, x2
	ldr x2, [x0, #5368]
	adcs x14, x14, x2
	ldr x2, [x0, #5376]
	adcs x15, x15, x2
	ldr x2, [x0, #5384]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	ldr x1, [x0, #64]
	str x1, [x0, #5728]
	ldr x1, [x0, #72]
	str x1, [x0, #5736]
	ldr x1, [x0, #80]
	str x1, [x0, #5744]
	ldr x1, [x0, #88]
	str x1, [x0, #5752]
	ldr x1, [x0, #96]
	str x1, [x0, #5760]
	ldr x1, [x0, #104]
	str x1, [x0, #5768]
	ldr x1, [x0, #112]
	str x1, [x0, #5776]
	ldr x1, [x0, #120]
	str x1, [x0, #5784]
	ldr x1, [x0, #128]
	str x1, [x0, #5792]
	ldr x1, [x0, #1216]
	str x1, [x0, #5800]
	ldr x1, [x0, #1224]
	str x1, [x0, #5808]
	ldr x1, [x0, #1232]
	str x1, [x0, #5816]
	ldr x1, [x0, #1240]
	str x1, [x0, #5824]
	ldr x1, [x0, #1248]
	str x1, [x0, #5832]
	ldr x1, [x0, #1256]
	str x1, [x0, #5840]
	ldr x1, [x0, #1264]
	str x1, [x0, #5848]
	ldr x1, [x0, #1272]
	str x1, [x0, #5856]
	ldr x1, [x0, #1280]
	str x1, [x0, #5864]
	str xzr, [x0, #5872]
	str xzr, [x0, #5880]
	str xzr, [x0, #5888]
	movz x1, #128, lsl #16
	str x1, [x0, #5896]
	str xzr, [x0, #5904]
	str xzr, [x0, #5912]
	str xzr, [x0, #5920]
	str xzr, [x0, #5928]
	str xzr, [x0, #5936]
	movz x1, #1, lsl #0
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl vg_inv9
	umov x30, v29.d[0]
	ldr x1, [x0, #2152]
	str x1, [x0, #5248]
	ldr x1, [x0, #2160]
	str x1, [x0, #5256]
	ldr x1, [x0, #2168]
	str x1, [x0, #5264]
	ldr x1, [x0, #2176]
	str x1, [x0, #5272]
	ldr x1, [x0, #2184]
	str x1, [x0, #5280]
	ldr x1, [x0, #2192]
	str x1, [x0, #5288]
	ldr x1, [x0, #2200]
	str x1, [x0, #5296]
	ldr x1, [x0, #2208]
	str x1, [x0, #5304]
	ldr x1, [x0, #2216]
	str x1, [x0, #5312]
	umov x30, v25.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_tfwd58
.p2align 4
vg_p521_tfwd58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v24.d[0], x30
	add x27, x0, #1152
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, #0x3ffffffffffffff
	extr x2, x3, x2, #49
	and x2, x2, #0x3ffffffffffffff
	extr x3, x4, x3, #43
	and x3, x3, #0x3ffffffffffffff
	extr x4, x5, x4, #37
	and x4, x4, #0x3ffffffffffffff
	extr x5, x6, x5, #31
	and x5, x5, #0x3ffffffffffffff
	extr x6, x7, x6, #25
	and x6, x6, #0x3ffffffffffffff
	extr x7, x8, x7, #19
	and x7, x7, #0x3ffffffffffffff
	extr x8, x9, x8, #13
	and x8, x8, #0x3ffffffffffffff
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1224
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #9
	lsr x16, x16, #7
	extr x1, x2, x1, #55
	and x1, x1, #0x3ffffffffffffff
	extr x2, x3, x2, #49
	and x2, x2, #0x3ffffffffffffff
	extr x3, x4, x3, #43
	and x3, x3, #0x3ffffffffffffff
	extr x4, x5, x4, #37
	and x4, x4, #0x3ffffffffffffff
	extr x5, x6, x5, #31
	and x5, x5, #0x3ffffffffffffff
	extr x6, x7, x6, #25
	and x6, x6, #0x3ffffffffffffff
	extr x7, x8, x7, #19
	and x7, x7, #0x3ffffffffffffff
	extr x8, x9, x8, #13
	and x8, x8, #0x3ffffffffffffff
	lsr x9, x9, #7
	add x9, x9, x16
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1872
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1944
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	bl vg_p521_dbl58
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
	bl vg_p521_mul58
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl vg_p521_mul58
	umov x16, v26.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
20:
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #728]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #736]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #744]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #752]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #760]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #768]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #776]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #784]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	bl vg_p521_sqr58
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	bl vg_p521_mul58
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_mul58
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #800]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #808]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #816]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #824]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #832]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #840]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #848]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #856]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #720
	bl vg_p521_sqr58_add
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl vg_p521_mul58
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #792]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #800]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #808]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #816]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #824]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #832]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #840]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #848]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #856]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #792
	bl vg_p521_mul58_add
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #720]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #728]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #736]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #744]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #752]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #760]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #768]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #776]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #784]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl vg_p521_mul58
	umov x16, v30.d[0]
	umov x17, v26.d[0]
	sub x16, x17, x16
	movz x17, #216, lsl #0
	mul x16, x16, x17
	add x17, x0, #1872
	add x17, x17, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #0]
	stp x3, x4, [x17, #16]
	stp x5, x6, [x17, #32]
	stp x7, x8, [x17, #48]
	str x9, [x17, #64]
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #72]
	stp x3, x4, [x17, #88]
	stp x5, x6, [x17, #104]
	stp x7, x8, [x17, #120]
	str x9, [x17, #136]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	stp x1, x2, [x17, #144]
	stp x3, x4, [x17, #160]
	stp x5, x6, [x17, #176]
	stp x7, x8, [x17, #192]
	str x9, [x17, #208]
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 20b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x30, v24.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_dbl58
.p2align 4
vg_p521_dbl58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_sqr58
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl vg_p521_sqr58
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	ldr x16, [x0, #432]
	add x1, x1, x16
	ldr x16, [x0, #440]
	add x2, x2, x16
	ldr x16, [x0, #448]
	add x3, x3, x16
	ldr x16, [x0, #456]
	add x4, x4, x16
	ldr x16, [x0, #464]
	add x5, x5, x16
	ldr x16, [x0, #472]
	add x6, x6, x16
	ldr x16, [x0, #480]
	add x7, x7, x16
	ldr x16, [x0, #488]
	add x8, x8, x16
	ldr x16, [x0, #496]
	add x9, x9, x16
	add x27, x0, #432
	bl vg_p521_sqr58_add
	add x27, x0, #288
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	ldr x16, [x0, #504]
	add x10, x10, x16
	ldr x16, [x0, #512]
	add x11, x11, x16
	ldr x16, [x0, #520]
	add x12, x12, x16
	ldr x16, [x0, #528]
	add x13, x13, x16
	ldr x16, [x0, #536]
	add x14, x14, x16
	ldr x16, [x0, #544]
	add x15, x15, x16
	ldr x16, [x0, #552]
	add x19, x19, x16
	ldr x16, [x0, #560]
	add x20, x20, x16
	ldr x16, [x0, #568]
	add x21, x21, x16
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #504]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #512]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #520]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #528]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #536]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #544]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #552]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #560]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #568]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	bl vg_p521_mul58
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #2
	lsl x11, x11, #2
	lsl x12, x12, #2
	lsl x13, x13, #2
	lsl x14, x14, #2
	lsl x15, x15, #2
	lsl x19, x19, #2
	lsl x20, x20, #2
	lsl x21, x21, #2
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #720
	bl vg_p521_mul58
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	add x27, x0, #792
	bl vg_p521_sqr58
	add x27, x0, #720
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #288
	bl vg_p521_sqr58_add
	add x27, x0, #792
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x1, x1, #1
	lsl x2, x2, #1
	lsl x3, x3, #1
	lsl x4, x4, #1
	lsl x5, x5, #1
	lsl x6, x6, #1
	lsl x7, x7, #1
	lsl x8, x8, #1
	lsl x9, x9, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #720
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #648
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	lsl x16, x1, #1
	add x1, x1, x16
	lsl x16, x2, #1
	add x2, x2, x16
	lsl x16, x3, #1
	add x3, x3, x16
	lsl x16, x4, #1
	add x4, x4, x16
	lsl x16, x5, #1
	add x5, x5, x16
	lsl x16, x6, #1
	add x6, x6, x16
	lsl x16, x7, #1
	add x7, x7, x16
	lsl x16, x8, #1
	add x8, x8, x16
	lsl x16, x9, #1
	add x9, x9, x16
	add x27, x0, #360
	bl vg_p521_mul58_add
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_ecdh_start
.p2align 4
vg_p521_ecdh_start:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v21.2d, x30
	umov x30, v25.d[0]
	add x4, x3, #0
	add x6, x2, #0
	add x3, x1, #0
	add x2, x2, #1
	stp x19, x20, [x4, #0]
	stp x21, x22, [x4, #16]
	stp x23, x24, [x4, #32]
	stp x25, x30, [x4, #48]
	add x20, x0, #0
	add x0, x4, #0
	bl vg_p521_setup
	ldr x30, [x0, #56]
	movz x19, #72, lsl #0
	movz x5, #1, lsl #0
20:
	sub x19, x19, #1
	add x16, x0, x19
	ldrb w1, [x16, #2296]
	lsl x17, x19, #3
	add x17, x0, x17
	and x2, x1, x5
	strb w2, [x17, #3304]
	lsr x2, x1, #1
	and x2, x2, x5
	strb w2, [x17, #3305]
	lsr x2, x1, #2
	and x2, x2, x5
	strb w2, [x17, #3306]
	lsr x2, x1, #3
	and x2, x2, x5
	strb w2, [x17, #3307]
	lsr x2, x1, #4
	and x2, x2, x5
	strb w2, [x17, #3308]
	lsr x2, x1, #5
	and x2, x2, x5
	strb w2, [x17, #3309]
	lsr x2, x1, #6
	and x2, x2, x5
	strb w2, [x17, #3310]
	lsr x2, x1, #7
	and x2, x2, x5
	strb w2, [x17, #3311]
	cbnz x19, 20b
	str xzr, [x0, #2872]
	movz x1, #16384, lsl #32
	str x1, [x0, #2880]
	str xzr, [x0, #2888]
	str xzr, [x0, #2896]
	str xzr, [x0, #2904]
	str xzr, [x0, #2912]
	str xzr, [x0, #2920]
	str xzr, [x0, #2928]
	str xzr, [x0, #2936]
	movz x1, #25479, lsl #0
	movk x1, #44632, lsl #16
	movk x1, #25935, lsl #32
	movk x1, #32788, lsl #48
	str x1, [x0, #2944]
	movz x1, #43039, lsl #0
	movk x1, #59957, lsl #16
	movk x1, #41615, lsl #32
	movk x1, #30967, lsl #48
	str x1, [x0, #2952]
	movz x1, #38426, lsl #0
	movk x1, #50206, lsl #16
	movk x1, #47599, lsl #32
	movk x1, #33690, lsl #48
	str x1, [x0, #2960]
	movz x1, #55519, lsl #0
	movk x1, #24221, lsl #16
	movk x1, #10592, lsl #32
	movk x1, #48523, lsl #48
	str x1, [x0, #2968]
	movz x1, #16201, lsl #0
	movk x1, #43254, lsl #16
	movk x1, #3228, lsl #32
	movk x1, #61611, lsl #48
	str x1, [x0, #2976]
	movz x1, #30852, lsl #0
	movk x1, #51399, lsl #16
	movk x1, #23108, lsl #32
	movk x1, #63964, lsl #48
	str x1, [x0, #2984]
	movz x1, #55690, lsl #0
	movk x1, #11724, lsl #16
	movk x1, #27961, lsl #32
	movk x1, #30545, lsl #48
	str x1, [x0, #2992]
	movz x1, #17056, lsl #0
	movk x1, #53339, lsl #16
	movk x1, #19728, lsl #32
	movk x1, #4041, lsl #48
	str x1, [x0, #3000]
	movz x1, #77, lsl #0
	str x1, [x0, #3008]
	add x2, x6, #67
	add x17, x2, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2656]
	add x17, x2, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2664]
	add x17, x2, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2672]
	add x17, x2, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2680]
	add x17, x2, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2688]
	add x17, x2, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2696]
	add x17, x2, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2704]
	add x17, x2, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2712]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2720]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v28.d[0], x30
	bl vg_p521_check_point
	umov x30, v28.d[0]
	dup v25.2d, x30
	umov x30, v21.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_check_point
.p2align 4
vg_p521_check_point:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v24.d[0], x21
	mov v24.d[1], x22
	mov v25.d[0], x23
	mov v25.d[1], x24
	mov v26.d[0], x25
	movz x7, #0, lsl #0
	ldr x1, [x0, #2440]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #2448]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #2456]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #2464]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #2472]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #2480]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #2488]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #2496]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #2504]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2656]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #2664]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #2672]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #2680]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #2688]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #2696]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	ldr x1, [x0, #2704]
	ldr x2, [x0, #112]
	sbcs x16, x1, x2
	ldr x1, [x0, #2712]
	ldr x2, [x0, #120]
	sbcs x16, x1, x2
	ldr x1, [x0, #2720]
	ldr x2, [x0, #128]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #2440, lsl #0
	movz x3, #2872, lsl #0
	bl vg_p521_mul_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2656, lsl #0
	movz x3, #2872, lsl #0
	bl vg_p521_mul_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2728, lsl #0
	movz x2, #2584, lsl #0
	movz x3, #2584, lsl #0
	bl vg_p521_sqr_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #2512, lsl #0
	bl vg_p521_sqr_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #2512, lsl #0
	bl vg_p521_prod_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #496, lsl #0
	movz x3, #2512, lsl #0
	bl vg_p521_prod_mod_p
	umov x30, v29.d[0]
	ldr x8, [x0, #3088]
	ldr x9, [x0, #3096]
	ldr x10, [x0, #3104]
	ldr x11, [x0, #3112]
	ldr x12, [x0, #3120]
	ldr x13, [x0, #3128]
	ldr x14, [x0, #3136]
	ldr x15, [x0, #3144]
	ldr x21, [x0, #3152]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3016]
	adds x8, x8, x2
	ldr x2, [x0, #3024]
	adcs x9, x9, x2
	ldr x2, [x0, #3032]
	adcs x10, x10, x2
	ldr x2, [x0, #3040]
	adcs x11, x11, x2
	ldr x2, [x0, #3048]
	adcs x12, x12, x2
	ldr x2, [x0, #3056]
	adcs x13, x13, x2
	ldr x2, [x0, #3064]
	adcs x14, x14, x2
	ldr x2, [x0, #3072]
	adcs x15, x15, x2
	ldr x2, [x0, #3080]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #2800]
	str x9, [x0, #2808]
	str x10, [x0, #2816]
	str x11, [x0, #2824]
	str x12, [x0, #2832]
	str x13, [x0, #2840]
	str x14, [x0, #2848]
	str x15, [x0, #2856]
	str x21, [x0, #2864]
	ldr x8, [x0, #2800]
	ldr x9, [x0, #2808]
	ldr x10, [x0, #2816]
	ldr x11, [x0, #2824]
	ldr x12, [x0, #2832]
	ldr x13, [x0, #2840]
	ldr x14, [x0, #2848]
	ldr x15, [x0, #2856]
	ldr x21, [x0, #2864]
	movz x7, #0, lsl #0
	ldr x2, [x0, #2944]
	adds x8, x8, x2
	ldr x2, [x0, #2952]
	adcs x9, x9, x2
	ldr x2, [x0, #2960]
	adcs x10, x10, x2
	ldr x2, [x0, #2968]
	adcs x11, x11, x2
	ldr x2, [x0, #2976]
	adcs x12, x12, x2
	ldr x2, [x0, #2984]
	adcs x13, x13, x2
	ldr x2, [x0, #2992]
	adcs x14, x14, x2
	ldr x2, [x0, #3000]
	adcs x15, x15, x2
	ldr x2, [x0, #3008]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #3088]
	str x9, [x0, #3096]
	str x10, [x0, #3104]
	str x11, [x0, #3112]
	str x12, [x0, #3120]
	str x13, [x0, #3128]
	str x14, [x0, #3136]
	str x15, [x0, #3144]
	str x21, [x0, #3152]
	ldr x8, [x0, #2728]
	ldr x9, [x0, #2736]
	ldr x10, [x0, #2744]
	ldr x11, [x0, #2752]
	ldr x12, [x0, #2760]
	ldr x13, [x0, #2768]
	ldr x14, [x0, #2776]
	ldr x15, [x0, #2784]
	ldr x21, [x0, #2792]
	movz x7, #0, lsl #0
	ldr x2, [x0, #3088]
	subs x8, x8, x2
	ldr x2, [x0, #3096]
	sbcs x9, x9, x2
	ldr x2, [x0, #3104]
	sbcs x10, x10, x2
	ldr x2, [x0, #3112]
	sbcs x11, x11, x2
	ldr x2, [x0, #3120]
	sbcs x12, x12, x2
	ldr x2, [x0, #3128]
	sbcs x13, x13, x2
	ldr x2, [x0, #3136]
	sbcs x14, x14, x2
	ldr x2, [x0, #3144]
	sbcs x15, x15, x2
	ldr x2, [x0, #3152]
	sbcs x21, x21, x2
	sbcs x8, x8, x7
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbcs x11, x11, x7
	sbcs x12, x12, x7
	sbcs x13, x13, x7
	sbcs x14, x14, x7
	sbcs x15, x15, x7
	sbcs x21, x21, x7
	movz x2, #511, lsl #0
	and x21, x21, x2
	str x8, [x0, #3016]
	str x9, [x0, #3024]
	str x10, [x0, #3032]
	str x11, [x0, #3040]
	str x12, [x0, #3048]
	str x13, [x0, #3056]
	str x14, [x0, #3064]
	str x15, [x0, #3072]
	str x21, [x0, #3080]
	movz x7, #0, lsl #0
	ldr x1, [x0, #3016]
	ldr x2, [x0, #3024]
	orr x1, x1, x2
	ldr x2, [x0, #3032]
	orr x1, x1, x2
	ldr x2, [x0, #3040]
	orr x1, x1, x2
	ldr x2, [x0, #3048]
	orr x1, x1, x2
	ldr x2, [x0, #3056]
	orr x1, x1, x2
	ldr x2, [x0, #3064]
	orr x1, x1, x2
	ldr x2, [x0, #3072]
	orr x1, x1, x2
	ldr x2, [x0, #3080]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	ldr x1, [x0, #640]
	ldr x2, [x0, #2512]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2800]
	ldr x1, [x0, #648]
	ldr x2, [x0, #2520]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2808]
	ldr x1, [x0, #656]
	ldr x2, [x0, #2528]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2816]
	ldr x1, [x0, #664]
	ldr x2, [x0, #2536]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2824]
	ldr x1, [x0, #672]
	ldr x2, [x0, #2544]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2832]
	ldr x1, [x0, #680]
	ldr x2, [x0, #2552]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2840]
	ldr x1, [x0, #688]
	ldr x2, [x0, #2560]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2848]
	ldr x1, [x0, #696]
	ldr x2, [x0, #2568]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2856]
	ldr x1, [x0, #704]
	ldr x2, [x0, #2576]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2864]
	ldr x1, [x0, #712]
	ldr x2, [x0, #2584]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3160]
	ldr x1, [x0, #720]
	ldr x2, [x0, #2592]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3168]
	ldr x1, [x0, #728]
	ldr x2, [x0, #2600]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3176]
	ldr x1, [x0, #736]
	ldr x2, [x0, #2608]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3184]
	ldr x1, [x0, #744]
	ldr x2, [x0, #2616]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3192]
	ldr x1, [x0, #752]
	ldr x2, [x0, #2624]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3200]
	ldr x1, [x0, #760]
	ldr x2, [x0, #2632]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3208]
	ldr x1, [x0, #768]
	ldr x2, [x0, #2640]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3216]
	ldr x1, [x0, #776]
	ldr x2, [x0, #2648]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #3224]
	umov x21, v24.d[0]
	umov x22, v24.d[1]
	umov x23, v25.d[0]
	umov x24, v25.d[1]
	umov x25, v26.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_p521_prod_mod_p
.p2align 4
vg_p521_prod_mod_p:
	add w1, w1, #0
	add w2, w2, #0
	add w3, w3, #0
	mov v16.d[0], x21
	mov v16.d[1], x22
	mov v17.d[0], x23
	mov v17.d[1], x24
	mov v18.d[0], x25
	mov v18.d[1], x26
	mov v19.d[0], x27
	mov v19.d[1], x19
	mov v20.d[0], x30
	add x30, x0, x1
	add x19, x0, x2
	add x3, x0, x3
	add x27, x3, #0
	ldr x3, [x27, #0]
	ldr x4, [x27, #8]
	ldr x5, [x27, #16]
	ldr x6, [x27, #24]
	ldr x16, [x27, #32]
	ldr x17, [x27, #40]
	ldr x24, [x27, #48]
	ldr x25, [x27, #56]
	movz x7, #0, lsl #0
	ldr x1, [x19, #0]
	mul x8, x1, x3
	mul x9, x1, x4
	mul x10, x1, x5
	mul x11, x1, x6
	mul x12, x1, x16
	mul x13, x1, x17
	mul x14, x1, x24
	mul x15, x1, x25
	ldr x2, [x27, #64]
	mul x21, x1, x2
	umulh x2, x1, x3
	adds x9, x9, x2
	umulh x2, x1, x4
	adcs x10, x10, x2
	umulh x2, x1, x5
	adcs x11, x11, x2
	umulh x2, x1, x6
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x17
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adcs x21, x21, x2
	ldr x2, [x27, #64]
	umulh x2, x1, x2
	adc x22, x2, x7
	ldr x1, [x19, #8]
	mul x2, x1, x3
	adds x9, x9, x2
	mul x2, x1, x4
	adcs x10, x10, x2
	mul x2, x1, x5
	adcs x11, x11, x2
	mul x2, x1, x6
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x17
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	ldr x2, [x27, #64]
	mul x2, x1, x2
	adcs x22, x22, x2
	ldr x2, [x27, #64]
	umulh x2, x1, x2
	adc x23, x2, x7
	umulh x2, x1, x3
	adds x10, x10, x2
	umulh x2, x1, x4
	adcs x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x6
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adcs x22, x22, x2
	adc x23, x23, x7
	lsl x2, x8, #9
	extr x8, x9, x8, #55
	lsr x9, x9, #55
	adds x21, x21, x2
	adcs x22, x22, x8
	adc x23, x23, x9
	ldr x1, [x19, #16]
	mul x2, x1, x3
	adds x10, x10, x2
	mul x2, x1, x4
	adcs x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x6
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x22, x22, x2
	ldr x2, [x27, #64]
	mul x2, x1, x2
	adcs x23, x23, x2
	ldr x2, [x27, #64]
	umulh x2, x1, x2
	adc x8, x2, x7
	umulh x2, x1, x3
	adds x11, x11, x2
	umulh x2, x1, x4
	adcs x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x6
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x17
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x22, x22, x2
	umulh x2, x1, x25
	adcs x23, x23, x2
	adc x8, x8, x7
	ldr x1, [x19, #24]
	mul x2, x1, x3
	adds x11, x11, x2
	mul x2, x1, x4
	adcs x12, x12, x2
	mul x2, x1, x5
	adcs x13, x13, x2
	mul x2, x1, x6
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x17
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x22, x22, x2
	mul x2, x1, x25
	adcs x23, x23, x2
	ldr x2, [x27, #64]
	mul x2, x1, x2
	adcs x8, x8, x2
	ldr x2, [x27, #64]
	umulh x2, x1, x2
	adc x9, x2, x7
	umulh x2, x1, x3
	adds x12, x12, x2
	umulh x2, x1, x4
	adcs x13, x13, x2
	umulh x2, x1, x5
	adcs x14, x14, x2
	umulh x2, x1, x6
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x17
	adcs x22, x22, x2
	umulh x2, x1, x24
	adcs x23, x23, x2
	umulh x2, x1, x25
	adcs x8, x8, x2
	adc x9, x9, x7
	lsl x2, x10, #9
	extr x10, x11, x10, #55
	lsr x11, x11, #55
	adds x23, x23, x2
	adcs x8, x8, x10
	adc x9, x9, x11
	ldr x1, [x19, #32]
	mul x2, x1, x3
	adds x12, x12, x2
	mul x2, x1, x4
	adcs x13, x13, x2
	mul x2, x1, x5
	adcs x14, x14, x2
	mul x2, x1, x6
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x17
	adcs x22, x22, x2
	mul x2, x1, x24
	adcs x23, x23, x2
	mul x2, x1, x25
	adcs x8, x8, x2
	ldr x2, [x27, #64]
	mul x2, x1, x2
	adcs x9, x9, x2
	ldr x2, [x27, #64]
	umulh x2, x1, x2
	adc x10, x2, x7
	umulh x2, x1, x3
	adds x13, x13, x2
	umulh x2, x1, x4
	adcs x14, x14, x2
	umulh x2, x1, x5
	adcs x15, x15, x2
	umulh x2, x1, x6
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x22, x22, x2
	umulh x2, x1, x17
	adcs x23, x23, x2
	umulh x2, x1, x24
	adcs x8, x8, x2
	umulh x2, x1, x25
	adcs x9, x9, x2
	adc x10, x10, x7
	ldr x1, [x19, #40]
	mul x2, x1, x3
	adds x13, x13, x2
	mul x2, x1, x4
	adcs x14, x14, x2
	mul x2, x1, x5
	adcs x15, x15, x2
	mul x2, x1, x6
	adcs x21, x21, x2
	mul x2, x1, x16
	adcs x22, x22, x2
	mul x2, x1, x17
	adcs x23, x23, x2
	mul x2, x1, x24
	adcs x8, x8, x2
	mul x2, x1, x25
	adcs x9, x9, x2
	ldr x2, [x27, #64]
	mul x2, x1, x2
	adcs x10, x10, x2
	ldr x2, [x27, #64]
	umulh x2, x1, x2
	adc x11, x2, x7
	umulh x2, x1, x3
	adds x14, x14, x2
	umulh x2, x1, x4
	adcs x15, x15, x2
	umulh x2, x1, x5
	adcs x21, x21, x2
	umulh x2, x1, x6
	adcs x22, x22, x2
	umulh x2, x1, x16
	adcs x23, x23, x2
	umulh x2, x1, x17
	adcs x8, x8, x2
	umulh x2, x1, x24
	adcs x9, x9, x2
	umulh x2, x1, x25
	adcs x10, x10, x2
	adc x11, x11, x7
	lsl x2, x12, #9
	extr x12, x13, x12, #55
	lsr x13, x13, #55
	adds x9, x9, x2
	adcs x10, x10, x12
	adc x11, x11, x13
	ldr x1, [x19, #48]
	mul x2, x1, x3
	adds x14, x14, x2
	mul x2, x1, x4
	adcs x15, x15, x2
	mul x2, x1, x5
	adcs x21, x21, x2
	mul x2, x1, x6
	adcs x22, x22, x2
	mul x2, x1, x16
	adcs x23, x23, x2
	mul x2, x1, x17
	adcs x8, x8, x2
	mul x2, x1, x24
	adcs x9, x9, x2
	mul x2, x1, x25
	adcs x10, x10, x2
	ldr x2, [x27, #64]
	mul x2, x1, x2
	adcs x11, x11, x2
	ldr x2, [x27, #64]
	umulh x2, x1, x2
	adc x12, x2, x7
	umulh x2, x1, x3
	adds x15, x15, x2
	umulh x2, x1, x4
	adcs x21, x21, x2
	umulh x2, x1, x5
	adcs x22, x22, x2
	umulh x2, x1, x6
	adcs x23, x23, x2
	umulh x2, x1, x16
	adcs x8, x8, x2
	umulh x2, x1, x17
	adcs x9, x9, x2
	umulh x2, x1, x24
	adcs x10, x10, x2
	umulh x2, x1, x25
	adcs x11, x11, x2
	adc x12, x12, x7
	ldr x1, [x19, #56]
	mul x2, x1, x3
	adds x15, x15, x2
	mul x2, x1, x4
	adcs x21, x21, x2
	mul x2, x1, x5
	adcs x22, x22, x2
	mul x2, x1, x6
	adcs x23, x23, x2
	mul x2, x1, x16
	adcs x8, x8, x2
	mul x2, x1, x17
	adcs x9, x9, x2
	mul x2, x1, x24
	adcs x10, x10, x2
	mul x2, x1, x25
	adcs x11, x11, x2
	ldr x2, [x27, #64]
	mul x2, x1, x2
	adcs x12, x12, x2
	ldr x2, [x27, #64]
	umulh x2, x1, x2
	adc x13, x2, x7
	umulh x2, x1, x3
	adds x21, x21, x2
	umulh x2, x1, x4
	adcs x22, x22, x2
	umulh x2, x1, x5
	adcs x23, x23, x2
	umulh x2, x1, x6
	adcs x8, x8, x2
	umulh x2, x1, x16
	adcs x9, x9, x2
	umulh x2, x1, x17
	adcs x10, x10, x2
	umulh x2, x1, x24
	adcs x11, x11, x2
	umulh x2, x1, x25
	adcs x12, x12, x2
	adc x13, x13, x7
	lsl x2, x14, #9
	extr x14, x15, x14, #55
	lsr x15, x15, #55
	adds x11, x11, x2
	adcs x12, x12, x14
	adc x13, x13, x15
	ldr x1, [x19, #64]
	mul x2, x1, x3
	adds x21, x21, x2
	mul x2, x1, x4
	adcs x22, x22, x2
	mul x2, x1, x5
	adcs x23, x23, x2
	mul x2, x1, x6
	adcs x8, x8, x2
	mul x2, x1, x16
	adcs x9, x9, x2
	mul x2, x1, x17
	adcs x10, x10, x2
	mul x2, x1, x24
	adcs x11, x11, x2
	mul x2, x1, x25
	adcs x12, x12, x2
	ldr x2, [x27, #64]
	mul x2, x1, x2
	adcs x13, x13, x2
	umulh x2, x1, x3
	adds x22, x22, x2
	umulh x2, x1, x4
	adcs x23, x23, x2
	umulh x2, x1, x5
	adcs x8, x8, x2
	umulh x2, x1, x6
	adcs x9, x9, x2
	umulh x2, x1, x16
	adcs x10, x10, x2
	umulh x2, x1, x17
	adcs x11, x11, x2
	umulh x2, x1, x24
	adcs x12, x12, x2
	umulh x2, x1, x25
	adcs x13, x13, x2
	lsl x2, x21, #9
	lsr x14, x21, #55
	adds x13, x13, x2
	adc x14, x14, x7
	lsr x1, x14, #9
	movz x2, #511, lsl #0
	and x14, x14, x2
	adds x22, x22, x1
	adcs x23, x23, x7
	adcs x8, x8, x7
	adcs x9, x9, x7
	adcs x10, x10, x7
	adcs x11, x11, x7
	adcs x12, x12, x7
	adcs x13, x13, x7
	adc x14, x14, x7
	str x22, [x30, #0]
	str x23, [x30, #8]
	str x8, [x30, #16]
	str x9, [x30, #24]
	str x10, [x30, #32]
	str x11, [x30, #40]
	str x12, [x30, #48]
	str x13, [x30, #56]
	str x14, [x30, #64]
	umov x21, v16.d[0]
	umov x22, v16.d[1]
	umov x23, v17.d[0]
	umov x24, v17.d[1]
	umov x25, v18.d[0]
	umov x26, v18.d[1]
	umov x27, v19.d[0]
	umov x19, v19.d[1]
	umov x30, v20.d[0]
	ret
	.p2align 6
.globl vg_p521_sqr_mod_p
.p2align 4
vg_p521_sqr_mod_p:
	add w1, w1, #0
	add w2, w2, #0
	add w3, w3, #0
	mov v16.d[0], x21
	mov v16.d[1], x22
	mov v17.d[0], x23
	mov v17.d[1], x24
	mov v18.d[0], x25
	mov v18.d[1], x26
	mov v19.d[0], x27
	mov v19.d[1], x19
	mov v20.d[0], x30
	add x30, x0, x1
	add x19, x0, x2
	add x3, x0, x3
	ldr x1, [x19, #8]
	ldr x3, [x19, #16]
	extr x4, x3, x1, #63
	ldr x1, [x19, #24]
	extr x5, x1, x3, #63
	ldr x3, [x19, #32]
	extr x6, x3, x1, #63
	ldr x1, [x19, #40]
	extr x16, x1, x3, #63
	ldr x3, [x19, #48]
	extr x17, x3, x1, #63
	ldr x1, [x19, #56]
	extr x24, x1, x3, #63
	ldr x3, [x19, #64]
	extr x25, x3, x1, #63
	movz x7, #0, lsl #0
	ldr x1, [x19, #0]
	ldr x3, [x19, #8]
	lsl x3, x3, #1
	mul x8, x1, x1
	mul x9, x1, x3
	mul x10, x1, x4
	mul x11, x1, x5
	mul x12, x1, x6
	mul x13, x1, x16
	mul x14, x1, x17
	mul x15, x1, x24
	mul x21, x1, x25
	umulh x2, x1, x1
	adds x9, x9, x2
	umulh x2, x1, x3
	adcs x10, x10, x2
	umulh x2, x1, x4
	adcs x11, x11, x2
	umulh x2, x1, x5
	adcs x12, x12, x2
	umulh x2, x1, x6
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x17
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x22, x2, x7
	ldr x1, [x19, #8]
	ldr x3, [x19, #16]
	lsl x3, x3, #1
	mul x2, x1, x1
	adds x10, x10, x2
	mul x2, x1, x3
	adcs x11, x11, x2
	mul x2, x1, x5
	adcs x12, x12, x2
	mul x2, x1, x6
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x17
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x22, x22, x2
	umulh x2, x1, x25
	adc x4, x2, x7
	umulh x2, x1, x1
	adds x11, x11, x2
	umulh x2, x1, x3
	adcs x12, x12, x2
	umulh x2, x1, x5
	adcs x13, x13, x2
	umulh x2, x1, x6
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x17
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x22, x22, x2
	adc x4, x4, x7
	ldr x1, [x19, #16]
	ldr x3, [x19, #24]
	lsl x3, x3, #1
	mul x2, x1, x1
	adds x12, x12, x2
	mul x2, x1, x3
	adcs x13, x13, x2
	mul x2, x1, x6
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x17
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x22, x22, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x2, x7
	umulh x2, x1, x1
	adds x13, x13, x2
	umulh x2, x1, x3
	adcs x14, x14, x2
	umulh x2, x1, x6
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x17
	adcs x22, x22, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	adc x5, x5, x7
	ldr x1, [x19, #24]
	ldr x3, [x19, #32]
	lsl x3, x3, #1
	mul x2, x1, x1
	adds x14, x14, x2
	mul x2, x1, x3
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x17
	adcs x22, x22, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x2, x7
	umulh x2, x1, x1
	adds x15, x15, x2
	umulh x2, x1, x3
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x22, x22, x2
	umulh x2, x1, x17
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	adc x6, x6, x7
	ldr x1, [x19, #32]
	ldr x3, [x19, #40]
	lsl x3, x3, #1
	mul x2, x1, x1
	adds x21, x21, x2
	mul x2, x1, x3
	adcs x22, x22, x2
	mul x2, x1, x17
	adcs x4, x4, x2
	mul x2, x1, x24
	adcs x5, x5, x2
	mul x2, x1, x25
	adcs x6, x6, x2
	umulh x2, x1, x25
	adc x16, x2, x7
	umulh x2, x1, x1
	adds x22, x22, x2
	umulh x2, x1, x3
	adcs x4, x4, x2
	umulh x2, x1, x17
	adcs x5, x5, x2
	umulh x2, x1, x24
	adcs x6, x6, x2
	adc x16, x16, x7
	ldr x1, [x19, #40]
	ldr x3, [x19, #48]
	lsl x3, x3, #1
	mul x2, x1, x1
	adds x4, x4, x2
	mul x2, x1, x3
	adcs x5, x5, x2
	mul x2, x1, x24
	adcs x6, x6, x2
	mul x2, x1, x25
	adcs x16, x16, x2
	umulh x2, x1, x25
	adc x17, x2, x7
	umulh x2, x1, x1
	adds x5, x5, x2
	umulh x2, x1, x3
	adcs x6, x6, x2
	umulh x2, x1, x24
	adcs x16, x16, x2
	adc x17, x17, x7
	ldr x1, [x19, #48]
	ldr x3, [x19, #56]
	lsl x3, x3, #1
	mul x2, x1, x1
	adds x6, x6, x2
	mul x2, x1, x3
	adcs x16, x16, x2
	mul x2, x1, x25
	adcs x17, x17, x2
	umulh x2, x1, x25
	adc x24, x2, x7
	umulh x2, x1, x1
	adds x16, x16, x2
	umulh x2, x1, x3
	adcs x17, x17, x2
	adc x24, x24, x7
	ldr x1, [x19, #56]
	ldr x3, [x19, #64]
	lsl x3, x3, #1
	mul x2, x1, x1
	adds x17, x17, x2
	mul x2, x1, x3
	adcs x24, x24, x2
	umulh x2, x1, x3
	adc x25, x2, x7
	umulh x2, x1, x1
	adds x24, x24, x2
	adc x25, x25, x7
	ldr x1, [x19, #64]
	mul x2, x1, x1
	add x25, x25, x2
	lsl x2, x8, #9
	adds x21, x21, x2
	extr x8, x9, x8, #55
	extr x9, x10, x9, #55
	extr x10, x11, x10, #55
	extr x11, x12, x11, #55
	extr x12, x13, x12, #55
	extr x13, x14, x13, #55
	extr x14, x15, x14, #55
	extr x15, x21, x15, #55
	lsr x21, x21, #55
	adcs x8, x22, x8
	adcs x9, x4, x9
	adcs x10, x5, x10
	adcs x11, x6, x11
	adcs x12, x16, x12
	adcs x13, x17, x13
	adcs x14, x24, x14
	adcs x15, x25, x15
	adc x21, x21, x7
	lsr x1, x21, #9
	movz x2, #511, lsl #0
	and x21, x21, x2
	adds x8, x8, x1
	adcs x9, x9, x7
	adcs x10, x10, x7
	adcs x11, x11, x7
	adcs x12, x12, x7
	adcs x13, x13, x7
	adcs x14, x14, x7
	adcs x15, x15, x7
	adc x21, x21, x7
	str x8, [x30, #0]
	str x9, [x30, #8]
	str x10, [x30, #16]
	str x11, [x30, #24]
	str x12, [x30, #32]
	str x13, [x30, #40]
	str x14, [x30, #48]
	str x15, [x30, #56]
	str x21, [x30, #64]
	umov x21, v16.d[0]
	umov x22, v16.d[1]
	umov x23, v17.d[0]
	umov x24, v17.d[1]
	umov x25, v18.d[0]
	umov x26, v18.d[1]
	umov x27, v19.d[0]
	umov x19, v19.d[1]
	umov x30, v20.d[0]
	ret
	.p2align 6
.globl vg_p521_setup
.p2align 4
vg_p521_setup:
	add x17, x3, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2296]
	add x17, x3, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2304]
	add x17, x3, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2312]
	add x17, x3, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2320]
	add x17, x3, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2328]
	add x17, x3, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2336]
	add x17, x3, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2344]
	add x17, x3, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2352]
	ldr x5, [x3, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2360]
	add x17, x1, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2368]
	add x17, x1, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2376]
	add x17, x1, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2384]
	add x17, x1, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2392]
	add x17, x1, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2400]
	add x17, x1, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2408]
	add x17, x1, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2416]
	add x17, x1, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2424]
	ldr x5, [x1, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2432]
	add x17, x2, #58
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2440]
	add x17, x2, #50
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2448]
	add x17, x2, #42
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2456]
	add x17, x2, #34
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2464]
	add x17, x2, #26
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2472]
	add x17, x2, #18
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2480]
	add x17, x2, #10
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2488]
	add x17, x2, #2
	ldr x5, [x17, #0]
	rev x5, x5
	str x5, [x0, #2496]
	ldr x5, [x2, #0]
	rev x5, x5
	lsr x5, x5, #48
	str x5, [x0, #2504]
	movn x1, #0, lsl #48
	str x1, [x0, #64]
	str x1, [x0, #72]
	str x1, [x0, #80]
	str x1, [x0, #88]
	str x1, [x0, #96]
	str x1, [x0, #104]
	str x1, [x0, #112]
	str x1, [x0, #120]
	str x1, [x0, #176]
	str x1, [x0, #184]
	str x1, [x0, #192]
	str x1, [x0, #504]
	str x1, [x0, #512]
	str x1, [x0, #520]
	str x1, [x0, #528]
	str x1, [x0, #536]
	str x1, [x0, #544]
	str x1, [x0, #552]
	movz x1, #511, lsl #0
	str x1, [x0, #128]
	str x1, [x0, #200]
	str x1, [x0, #560]
	movz x1, #25609, lsl #0
	movk x1, #37176, lsl #16
	movk x1, #46878, lsl #32
	movk x1, #47983, lsl #48
	str x1, [x0, #136]
	movz x1, #18350, lsl #0
	movk x1, #35228, lsl #16
	movk x1, #51640, lsl #32
	movk x1, #15285, lsl #48
	str x1, [x0, #144]
	movz x1, #42448, lsl #0
	movk x1, #63241, lsl #16
	movk x1, #328, lsl #32
	movk x1, #32716, lsl #48
	str x1, [x0, #152]
	movz x1, #38507, lsl #0
	movk x1, #48943, lsl #16
	movk x1, #34691, lsl #32
	movk x1, #20870, lsl #48
	str x1, [x0, #160]
	movn x1, #5, lsl #0
	str x1, [x0, #168]
	movz x1, #0, lsl #48
	str x1, [x0, #280]
	str x1, [x0, #288]
	str x1, [x0, #296]
	str x1, [x0, #304]
	str x1, [x0, #312]
	str x1, [x0, #320]
	str x1, [x0, #328]
	str x1, [x0, #336]
	str x1, [x0, #344]
	str x1, [x0, #360]
	str x1, [x0, #368]
	str x1, [x0, #376]
	str x1, [x0, #384]
	str x1, [x0, #392]
	str x1, [x0, #400]
	str x1, [x0, #408]
	str x1, [x0, #416]
	str x1, [x0, #432]
	str x1, [x0, #440]
	str x1, [x0, #448]
	str x1, [x0, #456]
	str x1, [x0, #464]
	str x1, [x0, #472]
	str x1, [x0, #480]
	str x1, [x0, #488]
	str x1, [x0, #896]
	str x1, [x0, #904]
	str x1, [x0, #912]
	str x1, [x0, #920]
	str x1, [x0, #1072]
	str x1, [x0, #1080]
	str x1, [x0, #1088]
	str x1, [x0, #1096]
	str x1, [x0, #1104]
	str x1, [x0, #1112]
	str x1, [x0, #1120]
	str x1, [x0, #1128]
	str x1, [x0, #1136]
	str x1, [x0, #1152]
	str x1, [x0, #1160]
	str x1, [x0, #1168]
	str x1, [x0, #1176]
	str x1, [x0, #1184]
	str x1, [x0, #1192]
	str x1, [x0, #1200]
	str x1, [x0, #1208]
	str x1, [x0, #1216]
	str x1, [x0, #1224]
	str x1, [x0, #1232]
	str x1, [x0, #1240]
	str x1, [x0, #1248]
	str x1, [x0, #1256]
	str x1, [x0, #1264]
	str x1, [x0, #1272]
	str x1, [x0, #1280]
	movz x1, #1, lsl #0
	str x1, [x0, #352]
	movz x1, #128, lsl #48
	str x1, [x0, #424]
	str x1, [x0, #1144]
	movn x1, #384, lsl #48
	str x1, [x0, #496]
	movz x1, #25479, lsl #0
	movk x1, #44632, lsl #16
	movk x1, #25935, lsl #32
	movk x1, #32788, lsl #48
	str x1, [x0, #568]
	movz x1, #43039, lsl #0
	movk x1, #59957, lsl #16
	movk x1, #41615, lsl #32
	movk x1, #30967, lsl #48
	str x1, [x0, #576]
	movz x1, #38426, lsl #0
	movk x1, #50206, lsl #16
	movk x1, #47599, lsl #32
	movk x1, #33690, lsl #48
	str x1, [x0, #584]
	movz x1, #55519, lsl #0
	movk x1, #24221, lsl #16
	movk x1, #10592, lsl #32
	movk x1, #48523, lsl #48
	str x1, [x0, #592]
	movz x1, #16201, lsl #0
	movk x1, #43254, lsl #16
	movk x1, #3228, lsl #32
	movk x1, #61611, lsl #48
	str x1, [x0, #600]
	movz x1, #30852, lsl #0
	movk x1, #51399, lsl #16
	movk x1, #23108, lsl #32
	movk x1, #63964, lsl #48
	str x1, [x0, #608]
	movz x1, #55690, lsl #0
	movk x1, #11724, lsl #16
	movk x1, #27961, lsl #32
	movk x1, #30545, lsl #48
	str x1, [x0, #616]
	movz x1, #17056, lsl #0
	movk x1, #53339, lsl #16
	movk x1, #19728, lsl #32
	movk x1, #4041, lsl #48
	str x1, [x0, #624]
	movz x1, #77, lsl #0
	str x1, [x0, #632]
	movz x1, #49409, lsl #0
	movk x1, #33197, lsl #16
	movk x1, #41315, lsl #32
	movk x1, #45873, lsl #48
	str x1, [x0, #640]
	movz x1, #29406, lsl #0
	movk x1, #6369, lsl #16
	movk x1, #48959, lsl #32
	movk x1, #19964, lsl #48
	str x1, [x0, #648]
	movz x1, #46369, lsl #0
	movk x1, #57538, lsl #16
	movk x1, #42073, lsl #32
	movk x1, #28441, lsl #48
	str x1, [x0, #656]
	movz x1, #32724, lsl #0
	movk x1, #37841, lsl #16
	movk x1, #3808, lsl #32
	movk x1, #38015, lsl #48
	str x1, [x0, #664]
	movz x1, #62380, lsl #0
	movk x1, #15351, lsl #16
	movk x1, #42415, lsl #32
	movk x1, #56656, lsl #48
	str x1, [x0, #672]
	movz x1, #42654, lsl #0
	movk x1, #45109, lsl #16
	movk x1, #5207, lsl #32
	movk x1, #37116, lsl #48
	str x1, [x0, #680]
	movz x1, #40922, lsl #0
	movk x1, #40066, lsl #16
	movk x1, #12864, lsl #32
	movk x1, #8526, lsl #48
	str x1, [x0, #688]
	movz x1, #51930, lsl #0
	movk x1, #45841, lsl #16
	movk x1, #8037, lsl #32
	movk x1, #59087, lsl #48
	str x1, [x0, #696]
	movz x1, #116, lsl #0
	str x1, [x0, #704]
	movz x1, #9870, lsl #0
	movk x1, #23198, lsl #16
	movk x1, #3658, lsl #32
	movk x1, #10310, lsl #48
	str x1, [x0, #712]
	movz x1, #59571, lsl #0
	movk x1, #15183, lsl #16
	movk x1, #24394, lsl #32
	movk x1, #8260, lsl #48
	str x1, [x0, #720]
	movz x1, #14689, lsl #0
	movk x1, #17233, lsl #16
	movk x1, #40504, lsl #32
	movk x1, #45210, lsl #48
	str x1, [x0, #728]
	movz x1, #54915, lsl #0
	movk x1, #32927, lsl #16
	movk x1, #43100, lsl #32
	movk x1, #8290, lsl #48
	str x1, [x0, #736]
	movz x1, #31251, lsl #0
	movk x1, #19631, lsl #16
	movk x1, #63289, lsl #32
	movk x1, #5707, lsl #48
	str x1, [x0, #744]
	movz x1, #40755, lsl #0
	movk x1, #35731, lsl #16
	movk x1, #55262, lsl #32
	movk x1, #13323, lsl #48
	str x1, [x0, #752]
	movz x1, #52642, lsl #0
	movk x1, #9387, lsl #16
	movk x1, #31394, lsl #32
	movk x1, #60620, lsl #48
	str x1, [x0, #760]
	movz x1, #16013, lsl #0
	movk x1, #55830, lsl #16
	movk x1, #17711, lsl #32
	movk x1, #558, lsl #48
	str x1, [x0, #768]
	movz x1, #480, lsl #0
	str x1, [x0, #776]
	movz x1, #56580, lsl #0
	movk x1, #53013, lsl #16
	movk x1, #53325, lsl #32
	movk x1, #4988, lsl #48
	str x1, [x0, #784]
	movz x1, #32419, lsl #0
	movk x1, #58708, lsl #16
	movk x1, #47836, lsl #32
	movk x1, #63239, lsl #48
	str x1, [x0, #792]
	movz x1, #29695, lsl #0
	movk x1, #31045, lsl #16
	movk x1, #36152, lsl #32
	movk x1, #4775, lsl #48
	str x1, [x0, #800]
	movz x1, #24070, lsl #0
	movk x1, #22519, lsl #16
	movk x1, #7925, lsl #32
	movk x1, #54130, lsl #48
	str x1, [x0, #808]
	movz x1, #51163, lsl #0
	movk x1, #11849, lsl #16
	movk x1, #9176, lsl #32
	movk x1, #56686, lsl #48
	str x1, [x0, #816]
	movz x1, #28222, lsl #0
	movk x1, #46965, lsl #16
	movk x1, #53570, lsl #32
	movk x1, #53235, lsl #48
	str x1, [x0, #824]
	movz x1, #26556, lsl #0
	movk x1, #43237, lsl #16
	movk x1, #28001, lsl #32
	movk x1, #23500, lsl #48
	str x1, [x0, #832]
	movz x1, #3397, lsl #0
	movk x1, #18733, lsl #16
	movk x1, #977, lsl #32
	movk x1, #11662, lsl #48
	str x1, [x0, #840]
	movz x1, #61, lsl #0
	str x1, [x0, #848]
	movz x1, #64384, lsl #48
	str x1, [x0, #856]
	movz x1, #25549, lsl #0
	movk x1, #28855, lsl #16
	movk x1, #18468, lsl #32
	movk x1, #10402, lsl #48
	str x1, [x0, #864]
	movz x1, #12764, lsl #0
	movk x1, #9147, lsl #16
	movk x1, #9499, lsl #32
	movk x1, #6114, lsl #48
	str x1, [x0, #872]
	movz x1, #31533, lsl #0
	movk x1, #23428, lsl #16
	movk x1, #6655, lsl #32
	movk x1, #51776, lsl #48
	str x1, [x0, #880]
	movz x1, #26676, lsl #0
	movk x1, #15904, lsl #16
	movk x1, #15548, lsl #32
	movk x1, #727, lsl #48
	str x1, [x0, #888]
	movn x1, #0, lsl #48
	str x1, [x0, #3232]
	ret
	.p2align 6
.globl vg_ecdh_p521
.p2align 4
vg_ecdh_p521:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v25.2d, x30
	bl vg_p521_ecdh_start
	umov x30, v25.d[0]
	bl vg_p521_ecdh_table58
	ldr x1, [x0, #2296]
	str x1, [x0, #5392]
	ldr x1, [x0, #2304]
	str x1, [x0, #5400]
	ldr x1, [x0, #2312]
	str x1, [x0, #5408]
	ldr x1, [x0, #2320]
	str x1, [x0, #5416]
	ldr x1, [x0, #2328]
	str x1, [x0, #5424]
	ldr x1, [x0, #2336]
	str x1, [x0, #5432]
	ldr x1, [x0, #2344]
	str x1, [x0, #5440]
	ldr x1, [x0, #2352]
	str x1, [x0, #5448]
	ldr x1, [x0, #2360]
	str x1, [x0, #5456]
	ldr x1, [x0, #136]
	str x1, [x0, #5464]
	ldr x1, [x0, #144]
	str x1, [x0, #5472]
	ldr x1, [x0, #152]
	str x1, [x0, #5480]
	ldr x1, [x0, #160]
	str x1, [x0, #5488]
	ldr x1, [x0, #168]
	str x1, [x0, #5496]
	ldr x1, [x0, #176]
	str x1, [x0, #5504]
	ldr x1, [x0, #184]
	str x1, [x0, #5512]
	ldr x1, [x0, #192]
	str x1, [x0, #5520]
	ldr x1, [x0, #200]
	str x1, [x0, #5528]
	add x0, x0, #2048
	add x0, x0, #2048
	str x26, [x0, #5328]
	str x27, [x0, #5336]
	mov v30.d[1], x20
	movz x16, #16, lsl #0
	mov v26.d[0], x16
	bl vg_p521_tback58
	add x27, x0, #1296
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1368
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	subs x10, x10, x1
	sbcs x11, x11, x2
	sbcs x12, x12, x3
	sbcs x13, x13, x4
	sbcs x14, x14, x5
	sbcs x15, x15, x6
	sbcs x19, x19, x7
	sbcs x20, x20, x8
	sbcs x21, x21, x9
	movz x17, #1, lsl #0
	and x16, x1, x17
	subs x16, x16, x17
	csel x1, x1, x10, hs
	csel x2, x2, x11, hs
	csel x3, x3, x12, hs
	csel x4, x4, x13, hs
	csel x5, x5, x14, hs
	csel x6, x6, x15, hs
	csel x7, x7, x19, hs
	csel x8, x8, x20, hs
	csel x9, x9, x21, hs
	extr x9, x9, x8, #9
	extr x8, x8, x7, #9
	extr x7, x7, x6, #9
	extr x6, x6, x5, #9
	extr x5, x5, x4, #9
	extr x4, x4, x3, #9
	extr x3, x3, x2, #9
	extr x2, x2, x1, #9
	lsl x1, x1, #55
	add x27, x0, #1080
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1872
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #288
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	add x27, x0, #1944
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #360
	stp x1, x2, [x27, #0]
	stp x3, x4, [x27, #16]
	stp x5, x6, [x27, #32]
	stp x7, x8, [x27, #48]
	str x9, [x27, #64]
	movz x16, #0, lsl #0
	movz x17, #1, lsl #0
	str x17, [x0, #432]
	str x16, [x0, #440]
	str x16, [x0, #448]
	str x16, [x0, #456]
	str x16, [x0, #464]
	str x16, [x0, #472]
	str x16, [x0, #480]
	str x16, [x0, #488]
	str x16, [x0, #496]
	movz x16, #104, lsl #0
	mov v30.d[0], x16
20:
	bl vg_p521_ecdh_digit58
	bl vg_p521_dbl58
	bl vg_p521_dbl58
	bl vg_p521_dbl58
	bl vg_p521_dbl58
	bl vg_p521_dbl58
	bl vg_p521_madd58
	umov x16, v30.d[0]
	sub x16, x16, #1
	mov v30.d[0], x16
	cbnz x16, 20b
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_sqr58
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1152
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #1296
	lsl x16, x1, #55
	str x16, [x27, #0]
	lsr x16, x1, #9
	str x16, [x27, #8]
	lsl x16, x3, #43
	str x16, [x27, #16]
	lsr x16, x3, #21
	str x16, [x27, #24]
	lsl x16, x5, #31
	str x16, [x27, #32]
	lsr x16, x5, #33
	str x16, [x27, #40]
	lsl x16, x7, #19
	str x16, [x27, #48]
	lsr x16, x7, #45
	str x16, [x27, #56]
	lsl x16, x9, #62
	lsr x16, x16, #55
	str x16, [x27, #64]
	lsr x16, x9, #2
	str x16, [x27, #72]
	lsl x16, x2, #49
	str x16, [x27, #80]
	lsr x16, x2, #15
	str x16, [x27, #88]
	lsl x16, x4, #37
	str x16, [x27, #96]
	lsr x16, x4, #27
	str x16, [x27, #104]
	lsl x16, x6, #25
	str x16, [x27, #112]
	lsr x16, x6, #39
	str x16, [x27, #120]
	lsl x16, x8, #13
	str x16, [x27, #128]
	lsr x16, x8, #51
	str x16, [x27, #136]
	umov x20, v30.d[1]
	ldr x26, [x0, #5328]
	ldr x27, [x0, #5336]
	sub x0, x0, #2048
	sub x0, x0, #2048
	ldr x8, [x0, #5248]
	ldr x9, [x0, #5256]
	ldr x10, [x0, #5264]
	ldr x11, [x0, #5272]
	ldr x12, [x0, #5280]
	ldr x13, [x0, #5288]
	ldr x14, [x0, #5296]
	ldr x15, [x0, #5304]
	ldr x21, [x0, #5312]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5320]
	adds x8, x8, x2
	ldr x2, [x0, #5328]
	adcs x9, x9, x2
	ldr x2, [x0, #5336]
	adcs x10, x10, x2
	ldr x2, [x0, #5344]
	adcs x11, x11, x2
	ldr x2, [x0, #5352]
	adcs x12, x12, x2
	ldr x2, [x0, #5360]
	adcs x13, x13, x2
	ldr x2, [x0, #5368]
	adcs x14, x14, x2
	ldr x2, [x0, #5376]
	adcs x15, x15, x2
	ldr x2, [x0, #5384]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1072]
	str x9, [x0, #1080]
	str x10, [x0, #1088]
	str x11, [x0, #1096]
	str x12, [x0, #1104]
	str x13, [x0, #1112]
	str x14, [x0, #1120]
	str x15, [x0, #1128]
	str x21, [x0, #1136]
	ldr x8, [x0, #5392]
	ldr x9, [x0, #5400]
	ldr x10, [x0, #5408]
	ldr x11, [x0, #5416]
	ldr x12, [x0, #5424]
	ldr x13, [x0, #5432]
	ldr x14, [x0, #5440]
	ldr x15, [x0, #5448]
	ldr x21, [x0, #5456]
	movz x7, #0, lsl #0
	ldr x2, [x0, #5464]
	adds x8, x8, x2
	ldr x2, [x0, #5472]
	adcs x9, x9, x2
	ldr x2, [x0, #5480]
	adcs x10, x10, x2
	ldr x2, [x0, #5488]
	adcs x11, x11, x2
	ldr x2, [x0, #5496]
	adcs x12, x12, x2
	ldr x2, [x0, #5504]
	adcs x13, x13, x2
	ldr x2, [x0, #5512]
	adcs x14, x14, x2
	ldr x2, [x0, #5520]
	adcs x15, x15, x2
	ldr x2, [x0, #5528]
	adcs x21, x21, x2
	movz x2, #1, lsl #0
	subs x1, x7, x2
	movz x2, #511, lsl #0
	subs x8, x8, x1
	sbcs x9, x9, x1
	sbcs x10, x10, x1
	sbcs x11, x11, x1
	sbcs x12, x12, x1
	sbcs x13, x13, x1
	sbcs x14, x14, x1
	sbcs x15, x15, x1
	sbcs x21, x21, x2
	sbcs x1, x7, x7
	and x2, x1, x2
	adds x8, x8, x1
	adcs x9, x9, x1
	adcs x10, x10, x1
	adcs x11, x11, x1
	adcs x12, x12, x1
	adcs x13, x13, x1
	adcs x14, x14, x1
	adcs x15, x15, x1
	adcs x21, x21, x2
	str x8, [x0, #1216]
	str x9, [x0, #1224]
	str x10, [x0, #1232]
	str x11, [x0, #1240]
	str x12, [x0, #1248]
	str x13, [x0, #1256]
	str x14, [x0, #1264]
	str x15, [x0, #1272]
	str x21, [x0, #1280]
	dup v25.2d, x30
	bl vg_p521_ecdh_finish
	umov x30, v25.d[0]
	add x9, x30, #0
	bl vg_clear_regs
	add x30, x9, #0
	add w0, w0, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
.globl vg_clear_regs
.p2align 4
vg_clear_regs:
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v2.2d, #0
	movi v3.2d, #0
	movi v4.2d, #0
	movi v5.2d, #0
	movi v6.2d, #0
	movi v7.2d, #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v18.2d, #0
	movi v19.2d, #0
	movi v20.2d, #0
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v24.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	ret
	.p2align 6
.globl vg_p521_madd58
.p2align 4
vg_p521_madd58:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[0], x30
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_sqr58
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl vg_p521_mul58
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #936
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_mul58
	add x27, x0, #576
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #1008
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #576
	bl vg_p521_mul58
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #432
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #432
	bl vg_p521_mul58
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #648
	bl vg_p521_sqr58
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #296]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #304]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #312]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #320]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #328]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #336]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #344]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #352]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #504
	bl vg_p521_mul58
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #288
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	bl vg_p521_mul58
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	lsl x10, x10, #1
	lsl x11, x11, #1
	lsl x12, x12, #1
	lsl x13, x13, #1
	lsl x14, x14, #1
	lsl x15, x15, #1
	lsl x19, x19, #1
	lsl x20, x20, #1
	lsl x21, x21, #1
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	sub x16, x16, x10
	str x16, [x0, #864]
	sub x16, x23, x2
	sub x16, x16, x11
	str x16, [x0, #872]
	sub x16, x23, x3
	sub x16, x16, x12
	str x16, [x0, #880]
	sub x16, x23, x4
	sub x16, x16, x13
	str x16, [x0, #888]
	sub x16, x23, x5
	sub x16, x16, x14
	str x16, [x0, #896]
	sub x16, x23, x6
	sub x16, x16, x15
	str x16, [x0, #904]
	sub x16, x23, x7
	sub x16, x16, x19
	str x16, [x0, #912]
	sub x16, x23, x8
	sub x16, x16, x20
	str x16, [x0, #920]
	sub x16, x23, x9
	sub x16, x16, x21
	str x16, [x0, #928]
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #288
	bl vg_p521_sqr58_add
	add x27, x0, #504
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	add x27, x0, #360
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	add x27, x0, #504
	bl vg_p521_mul58
	add x27, x0, #504
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #15, lsl #0
	movk x22, #8191, lsl #48
	movn x23, #7, lsl #0
	movk x23, #8191, lsl #48
	sub x16, x22, x1
	str x16, [x0, #864]
	sub x16, x23, x2
	str x16, [x0, #872]
	sub x16, x23, x3
	str x16, [x0, #880]
	sub x16, x23, x4
	str x16, [x0, #888]
	sub x16, x23, x5
	str x16, [x0, #896]
	sub x16, x23, x6
	str x16, [x0, #904]
	sub x16, x23, x7
	str x16, [x0, #912]
	sub x16, x23, x8
	str x16, [x0, #920]
	sub x16, x23, x9
	str x16, [x0, #928]
	add x27, x0, #648
	ldp x10, x11, [x27, #0]
	ldp x12, x13, [x27, #16]
	ldp x14, x15, [x27, #32]
	ldp x19, x20, [x27, #48]
	ldr x21, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #288]
	add x10, x10, x22
	sub x10, x10, x16
	ldr x16, [x0, #296]
	add x11, x11, x23
	sub x11, x11, x16
	ldr x16, [x0, #304]
	add x12, x12, x23
	sub x12, x12, x16
	ldr x16, [x0, #312]
	add x13, x13, x23
	sub x13, x13, x16
	ldr x16, [x0, #320]
	add x14, x14, x23
	sub x14, x14, x16
	ldr x16, [x0, #328]
	add x15, x15, x23
	sub x15, x15, x16
	ldr x16, [x0, #336]
	add x19, x19, x23
	sub x19, x19, x16
	ldr x16, [x0, #344]
	add x20, x20, x23
	sub x20, x20, x16
	ldr x16, [x0, #352]
	add x21, x21, x23
	sub x21, x21, x16
	add x27, x0, #576
	ldp x1, x2, [x27, #0]
	ldp x3, x4, [x27, #16]
	ldp x5, x6, [x27, #32]
	ldp x7, x8, [x27, #48]
	ldr x9, [x27, #64]
	movn x22, #7, lsl #0
	movk x22, #4095, lsl #48
	movn x23, #3, lsl #0
	movk x23, #4095, lsl #48
	ldr x16, [x0, #360]
	add x1, x1, x22
	sub x1, x1, x16
	ldr x16, [x0, #368]
	add x2, x2, x23
	sub x2, x2, x16
	ldr x16, [x0, #376]
	add x3, x3, x23
	sub x3, x3, x16
	ldr x16, [x0, #384]
	add x4, x4, x23
	sub x4, x4, x16
	ldr x16, [x0, #392]
	add x5, x5, x23
	sub x5, x5, x16
	ldr x16, [x0, #400]
	add x6, x6, x23
	sub x6, x6, x16
	ldr x16, [x0, #408]
	add x7, x7, x23
	sub x7, x7, x16
	ldr x16, [x0, #416]
	add x8, x8, x23
	sub x8, x8, x16
	ldr x16, [x0, #424]
	add x9, x9, x23
	sub x9, x9, x16
	add x27, x0, #360
	bl vg_p521_mul58_add
	umov x30, v31.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
