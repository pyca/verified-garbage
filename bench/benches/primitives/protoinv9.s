.p2align 6
.global pz_inv9
pz_inv9:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	bl pz_vg_inv9
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pz_chk521
pz_chk521:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	bl pz_vg_p521_check_point
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6
.global pz_mulp521
pz_mulp521:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	bl pz_vg_p521_mul_mod_p
	ldr x1, [sp, #104]
	subs x1, x1, #1
	str x1, [sp, #104]
	b.ne 1b
	ldp x19, x20, [sp, #16]
	ldp x21, x22, [sp, #32]
	ldp x23, x24, [sp, #48]
	ldp x25, x26, [sp, #64]
	ldp x27, x28, [sp, #80]
	ldp x29, x30, [sp], #112
	ret
.p2align 6

pz_vg_inv9:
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
	str x2, [x0, #5032]
	ldr x2, [x0, #5736]
	str x2, [x0, #5040]
	ldr x2, [x0, #5744]
	str x2, [x0, #5048]
	ldr x2, [x0, #5752]
	str x2, [x0, #5056]
	ldr x2, [x0, #5760]
	str x2, [x0, #5064]
	ldr x2, [x0, #5768]
	str x2, [x0, #5072]
	ldr x2, [x0, #5776]
	str x2, [x0, #5080]
	ldr x2, [x0, #5784]
	str x2, [x0, #5088]
	ldr x2, [x0, #5792]
	str x2, [x0, #5096]
	str x12, [x0, #5104]
	ldr x2, [x0, #5800]
	str x2, [x0, #5112]
	ldr x2, [x0, #5808]
	str x2, [x0, #5120]
	ldr x2, [x0, #5816]
	str x2, [x0, #5128]
	ldr x2, [x0, #5824]
	str x2, [x0, #5136]
	ldr x2, [x0, #5832]
	str x2, [x0, #5144]
	ldr x2, [x0, #5840]
	str x2, [x0, #5152]
	ldr x2, [x0, #5848]
	str x2, [x0, #5160]
	ldr x2, [x0, #5856]
	str x2, [x0, #5168]
	ldr x2, [x0, #5864]
	str x2, [x0, #5176]
	str x12, [x0, #5184]
	str x12, [x0, #5192]
	str x12, [x0, #5200]
	str x12, [x0, #5208]
	str x12, [x0, #5216]
	str x12, [x0, #5224]
	str x12, [x0, #5232]
	str x12, [x0, #5240]
	str x12, [x0, #5248]
	str x12, [x0, #5256]
	str x12, [x0, #5264]
	ldr x2, [x0, #5872]
	str x2, [x0, #5272]
	ldr x2, [x0, #5880]
	str x2, [x0, #5280]
	ldr x2, [x0, #5888]
	str x2, [x0, #5288]
	ldr x2, [x0, #5896]
	str x2, [x0, #5296]
	ldr x2, [x0, #5904]
	str x2, [x0, #5304]
	ldr x2, [x0, #5912]
	str x2, [x0, #5312]
	ldr x2, [x0, #5920]
	str x2, [x0, #5320]
	ldr x2, [x0, #5928]
	str x2, [x0, #5328]
	ldr x2, [x0, #5936]
	str x2, [x0, #5336]
	str x12, [x0, #5344]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #5032]
	ldr x3, [x0, #5112]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl pz_vg_divsteps59
	umov x30, v31.d[0]
	movz x12, #0, lsl #0
	movz x2, #5032, lsl #0
	add x2, x2, x0
	movz x3, #5112, lsl #0
	add x3, x3, x0
	movz x8, #5512, lsl #0
	add x8, x8, x0
	movz x9, #10, lsl #0
	mov v31.d[0], x30
	bl pz_vg_inv_lin
	umov x30, v31.d[0]
	ldr x2, [x0, #5512]
	ldr x3, [x0, #5520]
	extr x8, x3, x2, #59
	str x8, [x0, #5352]
	ldr x2, [x0, #5520]
	ldr x3, [x0, #5528]
	extr x8, x3, x2, #59
	str x8, [x0, #5360]
	ldr x2, [x0, #5528]
	ldr x3, [x0, #5536]
	extr x8, x3, x2, #59
	str x8, [x0, #5368]
	ldr x2, [x0, #5536]
	ldr x3, [x0, #5544]
	extr x8, x3, x2, #59
	str x8, [x0, #5376]
	ldr x2, [x0, #5544]
	ldr x3, [x0, #5552]
	extr x8, x3, x2, #59
	str x8, [x0, #5384]
	ldr x2, [x0, #5552]
	ldr x3, [x0, #5560]
	extr x8, x3, x2, #59
	str x8, [x0, #5392]
	ldr x2, [x0, #5560]
	ldr x3, [x0, #5568]
	extr x8, x3, x2, #59
	str x8, [x0, #5400]
	ldr x2, [x0, #5568]
	ldr x3, [x0, #5576]
	extr x8, x3, x2, #59
	str x8, [x0, #5408]
	ldr x2, [x0, #5576]
	ldr x3, [x0, #5584]
	extr x8, x3, x2, #59
	str x8, [x0, #5416]
	ldr x3, [x0, #5584]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #5424]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	movz x2, #5032, lsl #0
	add x2, x2, x0
	movz x3, #5112, lsl #0
	add x3, x3, x0
	movz x8, #5512, lsl #0
	add x8, x8, x0
	movz x9, #10, lsl #0
	mov v31.d[0], x30
	bl pz_vg_inv_lin
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #5512]
	ldr x3, [x0, #5520]
	extr x8, x3, x2, #59
	str x8, [x0, #5432]
	ldr x2, [x0, #5520]
	ldr x3, [x0, #5528]
	extr x8, x3, x2, #59
	str x8, [x0, #5440]
	ldr x2, [x0, #5528]
	ldr x3, [x0, #5536]
	extr x8, x3, x2, #59
	str x8, [x0, #5448]
	ldr x2, [x0, #5536]
	ldr x3, [x0, #5544]
	extr x8, x3, x2, #59
	str x8, [x0, #5456]
	ldr x2, [x0, #5544]
	ldr x3, [x0, #5552]
	extr x8, x3, x2, #59
	str x8, [x0, #5464]
	ldr x2, [x0, #5552]
	ldr x3, [x0, #5560]
	extr x8, x3, x2, #59
	str x8, [x0, #5472]
	ldr x2, [x0, #5560]
	ldr x3, [x0, #5568]
	extr x8, x3, x2, #59
	str x8, [x0, #5480]
	ldr x2, [x0, #5568]
	ldr x3, [x0, #5576]
	extr x8, x3, x2, #59
	str x8, [x0, #5488]
	ldr x2, [x0, #5576]
	ldr x3, [x0, #5584]
	extr x8, x3, x2, #59
	str x8, [x0, #5496]
	ldr x3, [x0, #5584]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #5504]
	ldr x2, [x0, #5352]
	str x2, [x0, #5032]
	ldr x2, [x0, #5360]
	str x2, [x0, #5040]
	ldr x2, [x0, #5368]
	str x2, [x0, #5048]
	ldr x2, [x0, #5376]
	str x2, [x0, #5056]
	ldr x2, [x0, #5384]
	str x2, [x0, #5064]
	ldr x2, [x0, #5392]
	str x2, [x0, #5072]
	ldr x2, [x0, #5400]
	str x2, [x0, #5080]
	ldr x2, [x0, #5408]
	str x2, [x0, #5088]
	ldr x2, [x0, #5416]
	str x2, [x0, #5096]
	ldr x2, [x0, #5424]
	str x2, [x0, #5104]
	ldr x2, [x0, #5432]
	str x2, [x0, #5112]
	ldr x2, [x0, #5440]
	str x2, [x0, #5120]
	ldr x2, [x0, #5448]
	str x2, [x0, #5128]
	ldr x2, [x0, #5456]
	str x2, [x0, #5136]
	ldr x2, [x0, #5464]
	str x2, [x0, #5144]
	ldr x2, [x0, #5472]
	str x2, [x0, #5152]
	ldr x2, [x0, #5480]
	str x2, [x0, #5160]
	ldr x2, [x0, #5488]
	str x2, [x0, #5168]
	ldr x2, [x0, #5496]
	str x2, [x0, #5176]
	ldr x2, [x0, #5504]
	str x2, [x0, #5184]
	movz x2, #5192, lsl #0
	add x2, x2, x0
	movz x3, #5272, lsl #0
	add x3, x3, x0
	movz x8, #5512, lsl #0
	add x8, x8, x0
	movz x9, #10, lsl #0
	mov v31.d[0], x30
	bl pz_vg_inv_lin
	umov x30, v31.d[0]
	ldr x2, [x0, #5512]
	ldr x17, [x0, #5944]
	mul x16, x2, x17
	ldr x3, [x0, #5584]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #5592]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5728]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5512]
	ldr x2, [x0, #5736]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5520]
	ldr x2, [x0, #5744]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5528]
	ldr x2, [x0, #5752]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5536]
	ldr x2, [x0, #5760]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5544]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5544]
	ldr x2, [x0, #5768]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5552]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5552]
	ldr x2, [x0, #5776]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5560]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5560]
	ldr x2, [x0, #5784]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5568]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5568]
	ldr x2, [x0, #5792]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5576]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	adds x3, x3, x10
	str x3, [x0, #5584]
	ldr x3, [x0, #5592]
	adcs x3, x3, x12
	str x3, [x0, #5592]
	ldr x2, [x0, #5520]
	str x2, [x0, #5352]
	ldr x2, [x0, #5528]
	str x2, [x0, #5360]
	ldr x2, [x0, #5536]
	str x2, [x0, #5368]
	ldr x2, [x0, #5544]
	str x2, [x0, #5376]
	ldr x2, [x0, #5552]
	str x2, [x0, #5384]
	ldr x2, [x0, #5560]
	str x2, [x0, #5392]
	ldr x2, [x0, #5568]
	str x2, [x0, #5400]
	ldr x2, [x0, #5576]
	str x2, [x0, #5408]
	ldr x2, [x0, #5584]
	str x2, [x0, #5416]
	ldr x2, [x0, #5592]
	str x2, [x0, #5424]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	movz x2, #5192, lsl #0
	add x2, x2, x0
	movz x3, #5272, lsl #0
	add x3, x3, x0
	movz x8, #5512, lsl #0
	add x8, x8, x0
	movz x9, #10, lsl #0
	mov v31.d[0], x30
	bl pz_vg_inv_lin
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #5512]
	ldr x17, [x0, #5944]
	mul x16, x2, x17
	ldr x3, [x0, #5584]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #5592]
	movz x10, #0, lsl #0
	ldr x2, [x0, #5728]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5512]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5512]
	ldr x2, [x0, #5736]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5520]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5520]
	ldr x2, [x0, #5744]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5528]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5528]
	ldr x2, [x0, #5752]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5536]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5536]
	ldr x2, [x0, #5760]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5544]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5544]
	ldr x2, [x0, #5768]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5552]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5552]
	ldr x2, [x0, #5776]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5560]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5560]
	ldr x2, [x0, #5784]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5568]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5568]
	ldr x2, [x0, #5792]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #5576]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #5576]
	ldr x3, [x0, #5584]
	adds x3, x3, x10
	str x3, [x0, #5584]
	ldr x3, [x0, #5592]
	adcs x3, x3, x12
	str x3, [x0, #5592]
	ldr x2, [x0, #5520]
	str x2, [x0, #5272]
	ldr x2, [x0, #5528]
	str x2, [x0, #5280]
	ldr x2, [x0, #5536]
	str x2, [x0, #5288]
	ldr x2, [x0, #5544]
	str x2, [x0, #5296]
	ldr x2, [x0, #5552]
	str x2, [x0, #5304]
	ldr x2, [x0, #5560]
	str x2, [x0, #5312]
	ldr x2, [x0, #5568]
	str x2, [x0, #5320]
	ldr x2, [x0, #5576]
	str x2, [x0, #5328]
	ldr x2, [x0, #5584]
	str x2, [x0, #5336]
	ldr x2, [x0, #5592]
	str x2, [x0, #5344]
	ldr x2, [x0, #5352]
	str x2, [x0, #5192]
	ldr x2, [x0, #5360]
	str x2, [x0, #5200]
	ldr x2, [x0, #5368]
	str x2, [x0, #5208]
	ldr x2, [x0, #5376]
	str x2, [x0, #5216]
	ldr x2, [x0, #5384]
	str x2, [x0, #5224]
	ldr x2, [x0, #5392]
	str x2, [x0, #5232]
	ldr x2, [x0, #5400]
	str x2, [x0, #5240]
	ldr x2, [x0, #5408]
	str x2, [x0, #5248]
	ldr x2, [x0, #5416]
	str x2, [x0, #5256]
	ldr x2, [x0, #5424]
	str x2, [x0, #5264]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #5264]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #5192]
	ldr x2, [x0, #5728]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #5192]
	ldr x3, [x0, #5200]
	ldr x2, [x0, #5736]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5200]
	ldr x3, [x0, #5208]
	ldr x2, [x0, #5744]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5208]
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5752]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5760]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5768]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5776]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5784]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5792]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5192]
	ldr x2, [x0, #5728]
	subs x3, x3, x2
	str x3, [x0, #5192]
	ldr x3, [x0, #5200]
	ldr x2, [x0, #5736]
	sbcs x3, x3, x2
	str x3, [x0, #5200]
	ldr x3, [x0, #5208]
	ldr x2, [x0, #5744]
	sbcs x3, x3, x2
	str x3, [x0, #5208]
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5752]
	sbcs x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5760]
	sbcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5768]
	sbcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5776]
	sbcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5784]
	sbcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5792]
	sbcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #5264]
	ldr x3, [x0, #5264]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #5192]
	ldr x2, [x0, #5728]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #5192]
	ldr x3, [x0, #5200]
	ldr x2, [x0, #5736]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5200]
	ldr x3, [x0, #5208]
	ldr x2, [x0, #5744]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5208]
	ldr x3, [x0, #5216]
	ldr x2, [x0, #5752]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5216]
	ldr x3, [x0, #5224]
	ldr x2, [x0, #5760]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5224]
	ldr x3, [x0, #5232]
	ldr x2, [x0, #5768]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5232]
	ldr x3, [x0, #5240]
	ldr x2, [x0, #5776]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5240]
	ldr x3, [x0, #5248]
	ldr x2, [x0, #5784]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5248]
	ldr x3, [x0, #5256]
	ldr x2, [x0, #5792]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #5256]
	ldr x3, [x0, #5264]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #5264]
	str x12, [x0, #5112]
	str x12, [x0, #5120]
	str x12, [x0, #5128]
	str x12, [x0, #5136]
	str x12, [x0, #5144]
	str x12, [x0, #5152]
	str x12, [x0, #5160]
	str x12, [x0, #5168]
	str x12, [x0, #5176]
	movz x7, #0, lsl #0
	ldr x8, [x0, #5112]
	ldr x9, [x0, #5120]
	ldr x10, [x0, #5128]
	ldr x11, [x0, #5136]
	ldr x12, [x0, #5144]
	ldr x13, [x0, #5152]
	ldr x14, [x0, #5160]
	ldr x15, [x0, #5168]
	ldr x21, [x0, #5176]
	ldr x2, [x0, #5192]
	subs x8, x8, x2
	ldr x2, [x0, #5200]
	sbcs x9, x9, x2
	ldr x2, [x0, #5208]
	sbcs x10, x10, x2
	ldr x2, [x0, #5216]
	sbcs x11, x11, x2
	ldr x2, [x0, #5224]
	sbcs x12, x12, x2
	ldr x2, [x0, #5232]
	sbcs x13, x13, x2
	ldr x2, [x0, #5240]
	sbcs x14, x14, x2
	ldr x2, [x0, #5248]
	sbcs x15, x15, x2
	ldr x2, [x0, #5256]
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
	ldr x3, [x0, #5104]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #5192]
	ldr x2, [x0, #2152]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2152]
	ldr x1, [x0, #5200]
	ldr x2, [x0, #2160]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2160]
	ldr x1, [x0, #5208]
	ldr x2, [x0, #2168]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2168]
	ldr x1, [x0, #5216]
	ldr x2, [x0, #2176]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2176]
	ldr x1, [x0, #5224]
	ldr x2, [x0, #2184]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2184]
	ldr x1, [x0, #5232]
	ldr x2, [x0, #2192]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2192]
	ldr x1, [x0, #5240]
	ldr x2, [x0, #2200]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2200]
	ldr x1, [x0, #5248]
	ldr x2, [x0, #2208]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2208]
	ldr x1, [x0, #5256]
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
	ret
	.p2align 6
.p2align 6

pz_vg_divsteps59:
	movz x13, #0, lsl #0
	sub x1, x13, x1
	sub x1, x1, #1
	movz x13, #32767, lsl #0
	and x8, x2, x13
	and x9, x3, x13
	movz x16, #32768, lsl #16
	add x8, x8, x16
	movz x16, #32768, lsl #32
	add x9, x9, x16
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	lsl x10, x10, #17
	lsr x10, x10, #48
	sub x10, x10, x17
	mul x13, x2, x8
	madd x13, x3, x11, x13
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x13, #15
	lsr x3, x16, #15
	orr x4, x8, x8
	orr x5, x11, x11
	orr x6, x10, x10
	orr x7, x9, x9
	movz x13, #32767, lsl #0
	and x8, x2, x13
	and x9, x3, x13
	movz x16, #32768, lsl #16
	add x8, x8, x16
	movz x16, #32768, lsl #32
	add x9, x9, x16
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	lsl x10, x10, #17
	lsr x10, x10, #48
	sub x10, x10, x17
	mul x13, x2, x8
	madd x13, x3, x11, x13
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x13, #15
	lsr x3, x16, #15
	mul x13, x8, x4
	madd x13, x11, x6, x13
	mul x16, x10, x4
	madd x6, x9, x6, x16
	mul x17, x8, x5
	madd x17, x11, x7, x17
	mul x16, x10, x5
	madd x7, x9, x7, x16
	orr x4, x13, x13
	orr x5, x17, x17
	movz x13, #32767, lsl #0
	and x8, x2, x13
	and x9, x3, x13
	movz x16, #32768, lsl #16
	add x8, x8, x16
	movz x16, #32768, lsl #32
	add x9, x9, x16
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	add x8, x8, x13
	add x10, x10, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x8, x8, x17
	lsr x9, x10, #47
	sub x9, x9, x17
	lsl x10, x10, #17
	lsr x10, x10, #48
	sub x10, x10, x17
	mul x13, x2, x8
	madd x13, x3, x11, x13
	mul x16, x2, x10
	madd x16, x3, x9, x16
	lsr x2, x13, #15
	lsr x3, x16, #15
	mul x13, x8, x4
	madd x13, x11, x6, x13
	mul x16, x10, x4
	madd x6, x9, x6, x16
	mul x17, x8, x5
	madd x17, x11, x7, x17
	mul x16, x10, x5
	madd x7, x9, x7, x16
	orr x4, x13, x13
	orr x5, x17, x17
	movz x13, #32767, lsl #0
	and x8, x2, x13
	and x9, x3, x13
	movz x16, #32768, lsl #16
	add x8, x8, x16
	movz x16, #32768, lsl #32
	add x9, x9, x16
	movz x12, #1, lsl #0
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x10, x9, x8
	sub x11, x9, x8
	tst x9, x12
	csel x10, x10, x9, ne
	ccmp x1, #0, #0, ne
	csel x10, x11, x10, mi
	add x16, x9, x9
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	add x9, x10, x8
	sub x11, x10, x8
	tst x10, x12
	csel x9, x9, x10, ne
	ccmp x1, #0, #0, ne
	csel x9, x11, x9, mi
	add x16, x10, x10
	add x8, x8, x8
	csel x8, x16, x8, mi
	add x13, x1, #4
	sub x1, x1, #2
	csneg x1, x1, x13, pl
	add x12, x12, x12
	movz x13, #16384, lsl #16
	movk x13, #8192, lsl #32
	movk x13, #8192, lsl #48
	movz x17, #16384, lsl #0
	add x8, x8, x13
	add x9, x9, x13
	lsr x11, x8, #47
	sub x11, x11, x17
	lsl x8, x8, #17
	lsr x8, x8, #48
	sub x8, x8, x17
	lsr x10, x9, #47
	sub x10, x10, x17
	lsl x9, x9, #17
	lsr x9, x9, #48
	sub x9, x9, x17
	mul x13, x8, x4
	madd x13, x11, x6, x13
	mul x16, x9, x4
	madd x6, x10, x6, x16
	mul x17, x8, x5
	madd x17, x11, x7, x17
	mul x16, x9, x5
	madd x7, x10, x7, x16
	orr x4, x13, x13
	orr x5, x17, x17
	movz x13, #0, lsl #0
	sub x1, x13, x1
	sub x1, x1, #1
	ret
	.p2align 6
.p2align 6

pz_vg_inv_lin:
	lsr x10, x4, #63
	sub x10, x12, x10
	lsr x11, x5, #63
	sub x11, x12, x11
	movz x13, #0, lsl #0
20:
	ldr x14, [x2, #0]
	ldr x15, [x3, #0]
	mul x16, x4, x14
	umulh x17, x4, x14
	and x14, x14, x10
	sub x17, x17, x14
	mul x14, x5, x15
	adds x16, x16, x14
	umulh x14, x5, x15
	and x15, x15, x11
	sub x14, x14, x15
	adc x17, x17, x14
	lsr x14, x13, #63
	sub x17, x17, x14
	adds x16, x16, x13
	adc x13, x17, x12
	str x16, [x8, #0]
	add x2, x2, #8
	add x3, x3, #8
	add x8, x8, #8
	sub x9, x9, #1
	cbnz x9, 20b
	ret
	.p2align 6
.p2align 6

pz_vg_p521_check_point:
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
	bl pz_vg_p521_mul_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2656, lsl #0
	movz x3, #2872, lsl #0
	bl pz_vg_p521_mul_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2728, lsl #0
	movz x2, #2584, lsl #0
	movz x3, #2584, lsl #0
	bl pz_vg_p521_sqr_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #2512, lsl #0
	bl pz_vg_p521_sqr_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3088, lsl #0
	movz x2, #3016, lsl #0
	movz x3, #2512, lsl #0
	bl pz_vg_p521_prod_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #3016, lsl #0
	movz x2, #496, lsl #0
	movz x3, #2512, lsl #0
	bl pz_vg_p521_prod_mod_p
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
	ret
	.p2align 6
.p2align 6

pz_vg_p521_mul_mod_p:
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
	mov v19.d[1], x28
	mov v20.d[0], x30
	add x30, x0, x1
	add x28, x0, x2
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
	ldr x1, [x28, #0]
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
	ldr x1, [x28, #8]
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
	ldr x1, [x28, #16]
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
	ldr x1, [x28, #24]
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
	ldr x1, [x28, #32]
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
	ldr x1, [x28, #40]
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
	ldr x1, [x28, #48]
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
	ldr x1, [x28, #56]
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
	ldr x1, [x28, #64]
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
	umov x28, v19.d[1]
	umov x30, v20.d[0]
	ret
	.p2align 6
.p2align 6

pz_vg_p521_sqr_mod_p:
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
	mov v19.d[1], x28
	mov v20.d[0], x30
	add x30, x0, x1
	add x28, x0, x2
	add x3, x0, x3
	ldr x1, [x28, #8]
	ldr x3, [x28, #16]
	extr x4, x3, x1, #63
	ldr x1, [x28, #24]
	extr x5, x1, x3, #63
	ldr x3, [x28, #32]
	extr x6, x3, x1, #63
	ldr x1, [x28, #40]
	extr x16, x1, x3, #63
	ldr x3, [x28, #48]
	extr x17, x3, x1, #63
	ldr x1, [x28, #56]
	extr x24, x1, x3, #63
	ldr x3, [x28, #64]
	extr x25, x3, x1, #63
	movz x7, #0, lsl #0
	ldr x1, [x28, #0]
	ldr x3, [x28, #8]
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
	ldr x1, [x28, #8]
	ldr x3, [x28, #16]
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
	ldr x1, [x28, #16]
	ldr x3, [x28, #24]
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
	ldr x1, [x28, #24]
	ldr x3, [x28, #32]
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
	ldr x1, [x28, #32]
	ldr x3, [x28, #40]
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
	ldr x1, [x28, #40]
	ldr x3, [x28, #48]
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
	ldr x1, [x28, #48]
	ldr x3, [x28, #56]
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
	ldr x1, [x28, #56]
	ldr x3, [x28, #64]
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
	ldr x1, [x28, #64]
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
	umov x28, v19.d[1]
	umov x30, v20.d[0]
	ret
	.p2align 6
.p2align 6

pz_vg_p521_prod_mod_p:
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
	mov v19.d[1], x28
	mov v20.d[0], x30
	add x30, x0, x1
	add x28, x0, x2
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
	ldr x1, [x28, #0]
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
	ldr x1, [x28, #8]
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
	ldr x1, [x28, #16]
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
	ldr x1, [x28, #24]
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
	ldr x1, [x28, #32]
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
	ldr x1, [x28, #40]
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
	ldr x1, [x28, #48]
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
	ldr x1, [x28, #56]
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
	ldr x1, [x28, #64]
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
	umov x28, v19.d[1]
	umov x30, v20.d[0]
	ret
	.p2align 6
