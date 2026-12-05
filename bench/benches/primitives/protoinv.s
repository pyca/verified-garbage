.p2align 6
.global pz_inv6
pz_inv6:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	bl pz_vg_inv6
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
.global pz_chk384
pz_chk384:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	bl pz_vg_p384_check_point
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
.global pz_mulp384
pz_mulp384:
	stp x29, x30, [sp, #-112]!
	stp x19, x20, [sp, #16]
	stp x21, x22, [sp, #32]
	stp x23, x24, [sp, #48]
	stp x25, x26, [sp, #64]
	stp x27, x28, [sp, #80]
	stp x0, x1, [sp, #96]
1:
	ldr x0, [sp, #96]
	bl pz_vg_p384_mul_mod_p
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

pz_vg_inv6:
	str x19, [x0, #3808]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #15, lsl #0
	ldr x2, [x0, #3816]
	str x2, [x0, #3376]
	ldr x2, [x0, #3824]
	str x2, [x0, #3384]
	ldr x2, [x0, #3832]
	str x2, [x0, #3392]
	ldr x2, [x0, #3840]
	str x2, [x0, #3400]
	ldr x2, [x0, #3848]
	str x2, [x0, #3408]
	ldr x2, [x0, #3856]
	str x2, [x0, #3416]
	str x12, [x0, #3424]
	ldr x2, [x0, #3864]
	str x2, [x0, #3432]
	ldr x2, [x0, #3872]
	str x2, [x0, #3440]
	ldr x2, [x0, #3880]
	str x2, [x0, #3448]
	ldr x2, [x0, #3888]
	str x2, [x0, #3456]
	ldr x2, [x0, #3896]
	str x2, [x0, #3464]
	ldr x2, [x0, #3904]
	str x2, [x0, #3472]
	str x12, [x0, #3480]
	str x12, [x0, #3488]
	str x12, [x0, #3496]
	str x12, [x0, #3504]
	str x12, [x0, #3512]
	str x12, [x0, #3520]
	str x12, [x0, #3528]
	str x12, [x0, #3536]
	ldr x2, [x0, #3912]
	str x2, [x0, #3544]
	ldr x2, [x0, #3920]
	str x2, [x0, #3552]
	ldr x2, [x0, #3928]
	str x2, [x0, #3560]
	ldr x2, [x0, #3936]
	str x2, [x0, #3568]
	ldr x2, [x0, #3944]
	str x2, [x0, #3576]
	ldr x2, [x0, #3952]
	str x2, [x0, #3584]
	str x12, [x0, #3592]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #3376]
	ldr x3, [x0, #3432]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl pz_vg_divsteps59
	umov x30, v31.d[0]
	movz x12, #0, lsl #0
	add x2, x0, #3376
	add x3, x0, #3432
	add x8, x0, #3712
	movz x9, #7, lsl #0
	mov v31.d[0], x30
	bl pz_vg_inv_lin
	umov x30, v31.d[0]
	ldr x2, [x0, #3712]
	ldr x3, [x0, #3720]
	extr x8, x3, x2, #59
	str x8, [x0, #3600]
	ldr x2, [x0, #3720]
	ldr x3, [x0, #3728]
	extr x8, x3, x2, #59
	str x8, [x0, #3608]
	ldr x2, [x0, #3728]
	ldr x3, [x0, #3736]
	extr x8, x3, x2, #59
	str x8, [x0, #3616]
	ldr x2, [x0, #3736]
	ldr x3, [x0, #3744]
	extr x8, x3, x2, #59
	str x8, [x0, #3624]
	ldr x2, [x0, #3744]
	ldr x3, [x0, #3752]
	extr x8, x3, x2, #59
	str x8, [x0, #3632]
	ldr x2, [x0, #3752]
	ldr x3, [x0, #3760]
	extr x8, x3, x2, #59
	str x8, [x0, #3640]
	ldr x3, [x0, #3760]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3648]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	add x2, x0, #3376
	add x3, x0, #3432
	add x8, x0, #3712
	movz x9, #7, lsl #0
	mov v31.d[0], x30
	bl pz_vg_inv_lin
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #3712]
	ldr x3, [x0, #3720]
	extr x8, x3, x2, #59
	str x8, [x0, #3656]
	ldr x2, [x0, #3720]
	ldr x3, [x0, #3728]
	extr x8, x3, x2, #59
	str x8, [x0, #3664]
	ldr x2, [x0, #3728]
	ldr x3, [x0, #3736]
	extr x8, x3, x2, #59
	str x8, [x0, #3672]
	ldr x2, [x0, #3736]
	ldr x3, [x0, #3744]
	extr x8, x3, x2, #59
	str x8, [x0, #3680]
	ldr x2, [x0, #3744]
	ldr x3, [x0, #3752]
	extr x8, x3, x2, #59
	str x8, [x0, #3688]
	ldr x2, [x0, #3752]
	ldr x3, [x0, #3760]
	extr x8, x3, x2, #59
	str x8, [x0, #3696]
	ldr x3, [x0, #3760]
	lsr x9, x3, #63
	sub x9, x12, x9
	extr x8, x9, x3, #59
	str x8, [x0, #3704]
	ldr x2, [x0, #3600]
	str x2, [x0, #3376]
	ldr x2, [x0, #3608]
	str x2, [x0, #3384]
	ldr x2, [x0, #3616]
	str x2, [x0, #3392]
	ldr x2, [x0, #3624]
	str x2, [x0, #3400]
	ldr x2, [x0, #3632]
	str x2, [x0, #3408]
	ldr x2, [x0, #3640]
	str x2, [x0, #3416]
	ldr x2, [x0, #3648]
	str x2, [x0, #3424]
	ldr x2, [x0, #3656]
	str x2, [x0, #3432]
	ldr x2, [x0, #3664]
	str x2, [x0, #3440]
	ldr x2, [x0, #3672]
	str x2, [x0, #3448]
	ldr x2, [x0, #3680]
	str x2, [x0, #3456]
	ldr x2, [x0, #3688]
	str x2, [x0, #3464]
	ldr x2, [x0, #3696]
	str x2, [x0, #3472]
	ldr x2, [x0, #3704]
	str x2, [x0, #3480]
	add x2, x0, #3488
	add x3, x0, #3544
	add x8, x0, #3712
	movz x9, #7, lsl #0
	mov v31.d[0], x30
	bl pz_vg_inv_lin
	umov x30, v31.d[0]
	ldr x2, [x0, #3712]
	ldr x17, [x0, #3960]
	mul x16, x2, x17
	ldr x3, [x0, #3760]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3768]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3816]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3712]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3712]
	ldr x2, [x0, #3824]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3720]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3720]
	ldr x2, [x0, #3832]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3728]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3728]
	ldr x2, [x0, #3840]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3736]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3736]
	ldr x2, [x0, #3848]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3744]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3744]
	ldr x2, [x0, #3856]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3752]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	adds x3, x3, x10
	str x3, [x0, #3760]
	ldr x3, [x0, #3768]
	adcs x3, x3, x12
	str x3, [x0, #3768]
	ldr x2, [x0, #3720]
	str x2, [x0, #3600]
	ldr x2, [x0, #3728]
	str x2, [x0, #3608]
	ldr x2, [x0, #3736]
	str x2, [x0, #3616]
	ldr x2, [x0, #3744]
	str x2, [x0, #3624]
	ldr x2, [x0, #3752]
	str x2, [x0, #3632]
	ldr x2, [x0, #3760]
	str x2, [x0, #3640]
	ldr x2, [x0, #3768]
	str x2, [x0, #3648]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	add x2, x0, #3488
	add x3, x0, #3544
	add x8, x0, #3712
	movz x9, #7, lsl #0
	mov v31.d[0], x30
	bl pz_vg_inv_lin
	umov x30, v31.d[0]
	orr x16, x4, x4
	orr x17, x5, x5
	orr x4, x6, x6
	orr x5, x7, x7
	orr x6, x16, x16
	orr x7, x17, x17
	ldr x2, [x0, #3712]
	ldr x17, [x0, #3960]
	mul x16, x2, x17
	ldr x3, [x0, #3760]
	lsr x9, x3, #63
	sub x9, x12, x9
	str x9, [x0, #3768]
	movz x10, #0, lsl #0
	ldr x2, [x0, #3816]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3712]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3712]
	ldr x2, [x0, #3824]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3720]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3720]
	ldr x2, [x0, #3832]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3728]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3728]
	ldr x2, [x0, #3840]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3736]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3736]
	ldr x2, [x0, #3848]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3744]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3744]
	ldr x2, [x0, #3856]
	mul x8, x16, x2
	umulh x9, x16, x2
	adds x8, x8, x10
	adc x9, x9, x12
	ldr x3, [x0, #3752]
	adds x3, x3, x8
	adc x10, x9, x12
	str x3, [x0, #3752]
	ldr x3, [x0, #3760]
	adds x3, x3, x10
	str x3, [x0, #3760]
	ldr x3, [x0, #3768]
	adcs x3, x3, x12
	str x3, [x0, #3768]
	ldr x2, [x0, #3720]
	str x2, [x0, #3544]
	ldr x2, [x0, #3728]
	str x2, [x0, #3552]
	ldr x2, [x0, #3736]
	str x2, [x0, #3560]
	ldr x2, [x0, #3744]
	str x2, [x0, #3568]
	ldr x2, [x0, #3752]
	str x2, [x0, #3576]
	ldr x2, [x0, #3760]
	str x2, [x0, #3584]
	ldr x2, [x0, #3768]
	str x2, [x0, #3592]
	ldr x2, [x0, #3600]
	str x2, [x0, #3488]
	ldr x2, [x0, #3608]
	str x2, [x0, #3496]
	ldr x2, [x0, #3616]
	str x2, [x0, #3504]
	ldr x2, [x0, #3624]
	str x2, [x0, #3512]
	ldr x2, [x0, #3632]
	str x2, [x0, #3520]
	ldr x2, [x0, #3640]
	str x2, [x0, #3528]
	ldr x2, [x0, #3648]
	str x2, [x0, #3536]
	cbnz x19, 20b
	movz x12, #0, lsl #0
	ldr x3, [x0, #3536]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #3488]
	ldr x2, [x0, #3816]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #3488]
	ldr x3, [x0, #3496]
	ldr x2, [x0, #3824]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3496]
	ldr x3, [x0, #3504]
	ldr x2, [x0, #3832]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3504]
	ldr x3, [x0, #3512]
	ldr x2, [x0, #3840]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3512]
	ldr x3, [x0, #3520]
	ldr x2, [x0, #3848]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3520]
	ldr x3, [x0, #3528]
	ldr x2, [x0, #3856]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3528]
	ldr x3, [x0, #3536]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #3536]
	ldr x3, [x0, #3488]
	ldr x2, [x0, #3816]
	subs x3, x3, x2
	str x3, [x0, #3488]
	ldr x3, [x0, #3496]
	ldr x2, [x0, #3824]
	sbcs x3, x3, x2
	str x3, [x0, #3496]
	ldr x3, [x0, #3504]
	ldr x2, [x0, #3832]
	sbcs x3, x3, x2
	str x3, [x0, #3504]
	ldr x3, [x0, #3512]
	ldr x2, [x0, #3840]
	sbcs x3, x3, x2
	str x3, [x0, #3512]
	ldr x3, [x0, #3520]
	ldr x2, [x0, #3848]
	sbcs x3, x3, x2
	str x3, [x0, #3520]
	ldr x3, [x0, #3528]
	ldr x2, [x0, #3856]
	sbcs x3, x3, x2
	str x3, [x0, #3528]
	ldr x3, [x0, #3536]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #3536]
	ldr x3, [x0, #3536]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #3488]
	ldr x2, [x0, #3816]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #3488]
	ldr x3, [x0, #3496]
	ldr x2, [x0, #3824]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3496]
	ldr x3, [x0, #3504]
	ldr x2, [x0, #3832]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3504]
	ldr x3, [x0, #3512]
	ldr x2, [x0, #3840]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3512]
	ldr x3, [x0, #3520]
	ldr x2, [x0, #3848]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3520]
	ldr x3, [x0, #3528]
	ldr x2, [x0, #3856]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #3528]
	ldr x3, [x0, #3536]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #3536]
	str x12, [x0, #3432]
	str x12, [x0, #3440]
	str x12, [x0, #3448]
	str x12, [x0, #3456]
	str x12, [x0, #3464]
	str x12, [x0, #3472]
	movz x7, #0, lsl #0
	ldr x8, [x0, #3432]
	ldr x9, [x0, #3440]
	ldr x10, [x0, #3448]
	ldr x11, [x0, #3456]
	ldr x12, [x0, #3464]
	ldr x13, [x0, #3472]
	ldr x2, [x0, #3488]
	subs x8, x8, x2
	ldr x2, [x0, #3496]
	sbcs x9, x9, x2
	ldr x2, [x0, #3504]
	sbcs x10, x10, x2
	ldr x2, [x0, #3512]
	sbcs x11, x11, x2
	ldr x2, [x0, #3520]
	sbcs x12, x12, x2
	ldr x2, [x0, #3528]
	sbcs x13, x13, x2
	sbc x17, x7, x7
	ldr x2, [x0, #3816]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #3824]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #3832]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #3840]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #3848]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #3856]
	and x2, x2, x17
	adcs x13, x13, x2
	str x8, [x0, #1456]
	str x9, [x0, #1464]
	str x10, [x0, #1472]
	str x11, [x0, #1480]
	str x12, [x0, #1488]
	str x13, [x0, #1496]
	movz x12, #0, lsl #0
	ldr x3, [x0, #3424]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #3488]
	ldr x2, [x0, #1456]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1456]
	ldr x1, [x0, #3496]
	ldr x2, [x0, #1464]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1464]
	ldr x1, [x0, #3504]
	ldr x2, [x0, #1472]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1472]
	ldr x1, [x0, #3512]
	ldr x2, [x0, #1480]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1480]
	ldr x1, [x0, #3520]
	ldr x2, [x0, #1488]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1488]
	ldr x1, [x0, #3528]
	ldr x2, [x0, #1496]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1496]
	ldr x19, [x0, #3808]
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

pz_vg_p384_check_point:
	movz x7, #0, lsl #0
	ldr x1, [x0, #1648]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #1656]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #1664]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #1672]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #1680]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #1688]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1792]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #1800]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #1808]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #1816]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	ldr x1, [x0, #1824]
	ldr x2, [x0, #96]
	sbcs x16, x1, x2
	ldr x1, [x0, #1832]
	ldr x2, [x0, #104]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	mov v29.d[0], x30
	movz x1, #1696, lsl #0
	movz x2, #1648, lsl #0
	movz x3, #1936, lsl #0
	bl pz_vg_p384_mul_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1744, lsl #0
	movz x2, #1792, lsl #0
	movz x3, #1936, lsl #0
	bl pz_vg_p384_mul_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #1840, lsl #0
	movz x2, #1744, lsl #0
	movz x3, #1744, lsl #0
	bl pz_vg_p384_sqr_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2032, lsl #0
	movz x2, #1696, lsl #0
	movz x3, #1696, lsl #0
	bl pz_vg_p384_sqr_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2080, lsl #0
	movz x2, #2032, lsl #0
	movz x3, #1696, lsl #0
	bl pz_vg_p384_mul_mod_p
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2032, lsl #0
	movz x2, #352, lsl #0
	movz x3, #1696, lsl #0
	bl pz_vg_p384_mul_mod_p
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2080]
	ldr x9, [x0, #2088]
	ldr x10, [x0, #2096]
	ldr x11, [x0, #2104]
	ldr x12, [x0, #2112]
	ldr x13, [x0, #2120]
	ldr x2, [x0, #2032]
	adds x8, x8, x2
	ldr x2, [x0, #2040]
	adcs x9, x9, x2
	ldr x2, [x0, #2048]
	adcs x10, x10, x2
	ldr x2, [x0, #2056]
	adcs x11, x11, x2
	ldr x2, [x0, #2064]
	adcs x12, x12, x2
	ldr x2, [x0, #2072]
	adcs x13, x13, x2
	adc x14, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	ldr x2, [x0, #96]
	sbcs x6, x12, x2
	ldr x2, [x0, #104]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #1888]
	str x9, [x0, #1896]
	str x10, [x0, #1904]
	str x11, [x0, #1912]
	str x12, [x0, #1920]
	str x13, [x0, #1928]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1888]
	ldr x9, [x0, #1896]
	ldr x10, [x0, #1904]
	ldr x11, [x0, #1912]
	ldr x12, [x0, #1920]
	ldr x13, [x0, #1928]
	ldr x2, [x0, #1984]
	adds x8, x8, x2
	ldr x2, [x0, #1992]
	adcs x9, x9, x2
	ldr x2, [x0, #2000]
	adcs x10, x10, x2
	ldr x2, [x0, #2008]
	adcs x11, x11, x2
	ldr x2, [x0, #2016]
	adcs x12, x12, x2
	ldr x2, [x0, #2024]
	adcs x13, x13, x2
	adc x14, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	ldr x2, [x0, #96]
	sbcs x6, x12, x2
	ldr x2, [x0, #104]
	sbcs x16, x13, x2
	sbcs x2, x14, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	csel x12, x6, x12, hs
	csel x13, x16, x13, hs
	str x8, [x0, #2080]
	str x9, [x0, #2088]
	str x10, [x0, #2096]
	str x11, [x0, #2104]
	str x12, [x0, #2112]
	str x13, [x0, #2120]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1840]
	ldr x9, [x0, #1848]
	ldr x10, [x0, #1856]
	ldr x11, [x0, #1864]
	ldr x12, [x0, #1872]
	ldr x13, [x0, #1880]
	ldr x2, [x0, #2080]
	subs x8, x8, x2
	ldr x2, [x0, #2088]
	sbcs x9, x9, x2
	ldr x2, [x0, #2096]
	sbcs x10, x10, x2
	ldr x2, [x0, #2104]
	sbcs x11, x11, x2
	ldr x2, [x0, #2112]
	sbcs x12, x12, x2
	ldr x2, [x0, #2120]
	sbcs x13, x13, x2
	sbc x17, x7, x7
	ldr x2, [x0, #64]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #72]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #80]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #88]
	and x2, x2, x17
	adcs x11, x11, x2
	ldr x2, [x0, #96]
	and x2, x2, x17
	adcs x12, x12, x2
	ldr x2, [x0, #104]
	and x2, x2, x17
	adcs x13, x13, x2
	str x8, [x0, #2032]
	str x9, [x0, #2040]
	str x10, [x0, #2048]
	str x11, [x0, #2056]
	str x12, [x0, #2064]
	str x13, [x0, #2072]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2032]
	ldr x2, [x0, #2040]
	orr x1, x1, x2
	ldr x2, [x0, #2048]
	orr x1, x1, x2
	ldr x2, [x0, #2056]
	orr x1, x1, x2
	ldr x2, [x0, #2064]
	orr x1, x1, x2
	ldr x2, [x0, #2072]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #2176]
	and x1, x1, x2
	str x1, [x0, #2176]
	ldr x3, [x0, #2176]
	ldr x1, [x0, #448]
	ldr x2, [x0, #1696]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1888]
	ldr x1, [x0, #456]
	ldr x2, [x0, #1704]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1896]
	ldr x1, [x0, #464]
	ldr x2, [x0, #1712]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1904]
	ldr x1, [x0, #472]
	ldr x2, [x0, #1720]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1912]
	ldr x1, [x0, #480]
	ldr x2, [x0, #1728]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1920]
	ldr x1, [x0, #488]
	ldr x2, [x0, #1736]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1928]
	ldr x1, [x0, #496]
	ldr x2, [x0, #1744]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2128]
	ldr x1, [x0, #504]
	ldr x2, [x0, #1752]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2136]
	ldr x1, [x0, #512]
	ldr x2, [x0, #1760]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2144]
	ldr x1, [x0, #520]
	ldr x2, [x0, #1768]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2152]
	ldr x1, [x0, #528]
	ldr x2, [x0, #1776]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2160]
	ldr x1, [x0, #536]
	ldr x2, [x0, #1784]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #2168]
	ret
	.p2align 6
.p2align 6

pz_vg_p384_mul_mod_p:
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
	add x28, x0, x1
	add x27, x0, x2
	add x3, x0, x3
	movz x7, #0, lsl #0
	ldr x8, [x3, #0]
	ldr x9, [x3, #8]
	ldr x10, [x3, #16]
	ldr x16, [x3, #24]
	ldr x24, [x3, #32]
	ldr x25, [x3, #40]
	ldr x1, [x27, #0]
	mul x17, x1, x8
	mul x22, x1, x9
	mul x23, x1, x10
	mul x11, x1, x16
	mul x12, x1, x24
	mul x13, x1, x25
	umulh x2, x1, x8
	adds x22, x22, x2
	umulh x2, x1, x9
	adcs x23, x23, x2
	umulh x2, x1, x10
	adcs x11, x11, x2
	umulh x2, x1, x16
	adcs x12, x12, x2
	umulh x2, x1, x24
	adcs x13, x13, x2
	umulh x2, x1, x25
	adc x14, x2, x7
	ldr x1, [x27, #8]
	mul x2, x1, x8
	adds x22, x22, x2
	mul x2, x1, x9
	adcs x23, x23, x2
	mul x2, x1, x10
	adcs x11, x11, x2
	mul x2, x1, x16
	adcs x12, x12, x2
	mul x2, x1, x24
	adcs x13, x13, x2
	mul x2, x1, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x1, x8
	adds x23, x23, x2
	umulh x2, x1, x9
	adcs x11, x11, x2
	umulh x2, x1, x10
	adcs x12, x12, x2
	umulh x2, x1, x16
	adcs x13, x13, x2
	umulh x2, x1, x24
	adcs x14, x14, x2
	umulh x2, x1, x25
	adc x15, x15, x2
	ldr x1, [x27, #16]
	mul x2, x1, x8
	adds x23, x23, x2
	mul x2, x1, x9
	adcs x11, x11, x2
	mul x2, x1, x10
	adcs x12, x12, x2
	mul x2, x1, x16
	adcs x13, x13, x2
	mul x2, x1, x24
	adcs x14, x14, x2
	mul x2, x1, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x1, x8
	adds x11, x11, x2
	umulh x2, x1, x9
	adcs x12, x12, x2
	umulh x2, x1, x10
	adcs x13, x13, x2
	umulh x2, x1, x16
	adcs x14, x14, x2
	umulh x2, x1, x24
	adcs x15, x15, x2
	umulh x2, x1, x25
	adc x21, x21, x2
	ldr x1, [x27, #24]
	mul x2, x1, x8
	adds x11, x11, x2
	mul x2, x1, x9
	adcs x12, x12, x2
	mul x2, x1, x10
	adcs x13, x13, x2
	mul x2, x1, x16
	adcs x14, x14, x2
	mul x2, x1, x24
	adcs x15, x15, x2
	mul x2, x1, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x1, x8
	adds x12, x12, x2
	umulh x2, x1, x9
	adcs x13, x13, x2
	umulh x2, x1, x10
	adcs x14, x14, x2
	umulh x2, x1, x16
	adcs x15, x15, x2
	umulh x2, x1, x24
	adcs x21, x21, x2
	umulh x2, x1, x25
	adc x4, x4, x2
	ldr x1, [x27, #32]
	mul x2, x1, x8
	adds x12, x12, x2
	mul x2, x1, x9
	adcs x13, x13, x2
	mul x2, x1, x10
	adcs x14, x14, x2
	mul x2, x1, x16
	adcs x15, x15, x2
	mul x2, x1, x24
	adcs x21, x21, x2
	mul x2, x1, x25
	adcs x4, x4, x2
	adc x5, x7, x7
	umulh x2, x1, x8
	adds x13, x13, x2
	umulh x2, x1, x9
	adcs x14, x14, x2
	umulh x2, x1, x10
	adcs x15, x15, x2
	umulh x2, x1, x16
	adcs x21, x21, x2
	umulh x2, x1, x24
	adcs x4, x4, x2
	umulh x2, x1, x25
	adc x5, x5, x2
	ldr x1, [x27, #40]
	mul x2, x1, x8
	adds x13, x13, x2
	mul x2, x1, x9
	adcs x14, x14, x2
	mul x2, x1, x10
	adcs x15, x15, x2
	mul x2, x1, x16
	adcs x21, x21, x2
	mul x2, x1, x24
	adcs x4, x4, x2
	mul x2, x1, x25
	adcs x5, x5, x2
	adc x6, x7, x7
	umulh x2, x1, x8
	adds x14, x14, x2
	umulh x2, x1, x9
	adcs x15, x15, x2
	umulh x2, x1, x10
	adcs x21, x21, x2
	umulh x2, x1, x16
	adcs x4, x4, x2
	umulh x2, x1, x24
	adcs x5, x5, x2
	umulh x2, x1, x25
	adc x6, x6, x2
	lsl x8, x17, #32
	extr x1, x22, x17, #32
	adds x8, x17, x8
	adc x1, x22, x1
	add x9, x1, x17
	lsl x17, x8, #32
	extr x1, x9, x8, #32
	lsr x2, x9, #32
	adds x3, x9, x17
	adcs x16, x8, x1
	adcs x24, x9, x2
	adc x25, x7, x7
	subs x17, x8, x17
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x23, x23, x16
	sbcs x11, x11, x24
	sbcs x12, x12, x25
	sbcs x13, x13, x7
	sbcs x8, x8, x7
	sbc x9, x9, x7
	lsl x10, x23, #32
	extr x1, x11, x23, #32
	adds x10, x23, x10
	adc x1, x11, x1
	add x22, x1, x23
	lsl x23, x10, #32
	extr x1, x22, x10, #32
	lsr x2, x22, #32
	adds x3, x22, x23
	adcs x16, x10, x1
	adcs x24, x22, x2
	adc x25, x7, x7
	subs x23, x10, x23
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x12, x12, x16
	sbcs x13, x13, x24
	sbcs x8, x8, x25
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbc x22, x22, x7
	lsl x11, x12, #32
	extr x1, x13, x12, #32
	adds x11, x12, x11
	adc x1, x13, x1
	add x12, x1, x12
	lsl x13, x11, #32
	extr x1, x12, x11, #32
	lsr x2, x12, #32
	adds x3, x12, x13
	adcs x16, x11, x1
	adcs x24, x12, x2
	adc x25, x7, x7
	subs x13, x11, x13
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x8, x8, x16
	sbcs x9, x9, x24
	sbcs x10, x10, x25
	sbcs x22, x22, x7
	sbcs x11, x11, x7
	sbc x12, x12, x7
	adds x8, x8, x14
	adcs x9, x9, x15
	adcs x10, x10, x21
	adcs x22, x22, x4
	adcs x11, x11, x5
	adcs x12, x12, x6
	adc x13, x7, x7
	sub x26, x7, #1
	lsr x23, x26, #32
	lsl x24, x26, #32
	sub x25, x26, #1
	subs x1, x8, x23
	sbcs x3, x9, x24
	sbcs x4, x10, x25
	sbcs x5, x22, x26
	sbcs x6, x11, x26
	sbcs x16, x12, x26
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x22, x5, x22, hs
	csel x11, x6, x11, hs
	csel x12, x16, x12, hs
	str x8, [x28, #0]
	str x9, [x28, #8]
	str x10, [x28, #16]
	str x22, [x28, #24]
	str x11, [x28, #32]
	str x12, [x28, #40]
	umov x21, v16.d[0]
	umov x22, v16.d[1]
	umov x23, v17.d[0]
	umov x24, v17.d[1]
	umov x25, v18.d[0]
	umov x26, v18.d[1]
	umov x27, v19.d[0]
	umov x28, v19.d[1]
	ret
	.p2align 6
.p2align 6

pz_vg_p384_sqr_mod_p:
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
	add x28, x0, x1
	add x27, x0, x2
	add x3, x0, x3
	movz x7, #0, lsl #0
	ldr x8, [x27, #0]
	ldr x9, [x27, #8]
	ldr x10, [x27, #16]
	ldr x16, [x27, #24]
	ldr x24, [x27, #32]
	ldr x25, [x27, #40]
	mul x22, x8, x9
	mul x23, x8, x10
	mul x11, x8, x16
	mul x12, x8, x24
	mul x13, x8, x25
	umulh x2, x8, x9
	adds x23, x23, x2
	umulh x2, x8, x10
	adcs x11, x11, x2
	umulh x2, x8, x16
	adcs x12, x12, x2
	umulh x2, x8, x24
	adcs x13, x13, x2
	umulh x2, x8, x25
	adc x14, x2, x7
	mul x2, x9, x10
	adds x11, x11, x2
	mul x2, x9, x16
	adcs x12, x12, x2
	mul x2, x9, x24
	adcs x13, x13, x2
	mul x2, x9, x25
	adcs x14, x14, x2
	adc x15, x7, x7
	umulh x2, x9, x10
	adds x12, x12, x2
	umulh x2, x9, x16
	adcs x13, x13, x2
	umulh x2, x9, x24
	adcs x14, x14, x2
	umulh x2, x9, x25
	adc x15, x15, x2
	mul x2, x10, x16
	adds x13, x13, x2
	mul x2, x10, x24
	adcs x14, x14, x2
	mul x2, x10, x25
	adcs x15, x15, x2
	adc x21, x7, x7
	umulh x2, x10, x16
	adds x14, x14, x2
	umulh x2, x10, x24
	adcs x15, x15, x2
	umulh x2, x10, x25
	adc x21, x21, x2
	mul x2, x16, x24
	adds x15, x15, x2
	mul x2, x16, x25
	adcs x21, x21, x2
	adc x4, x7, x7
	umulh x2, x16, x24
	adds x21, x21, x2
	umulh x2, x16, x25
	adc x4, x4, x2
	mul x2, x24, x25
	adds x4, x4, x2
	umulh x2, x24, x25
	adc x5, x2, x7
	adds x22, x22, x22
	adcs x23, x23, x23
	adcs x11, x11, x11
	adcs x12, x12, x12
	adcs x13, x13, x13
	adcs x14, x14, x14
	adcs x15, x15, x15
	adcs x21, x21, x21
	adcs x4, x4, x4
	adcs x5, x5, x5
	adc x6, x7, x7
	mul x17, x8, x8
	umulh x2, x8, x8
	adds x22, x22, x2
	mul x2, x9, x9
	adcs x23, x23, x2
	umulh x2, x9, x9
	adcs x11, x11, x2
	mul x2, x10, x10
	adcs x12, x12, x2
	umulh x2, x10, x10
	adcs x13, x13, x2
	mul x2, x16, x16
	adcs x14, x14, x2
	umulh x2, x16, x16
	adcs x15, x15, x2
	mul x2, x24, x24
	adcs x21, x21, x2
	umulh x2, x24, x24
	adcs x4, x4, x2
	mul x2, x25, x25
	adcs x5, x5, x2
	umulh x2, x25, x25
	adc x6, x6, x2
	lsl x8, x17, #32
	extr x1, x22, x17, #32
	adds x8, x17, x8
	adc x1, x22, x1
	add x9, x1, x17
	lsl x17, x8, #32
	extr x1, x9, x8, #32
	lsr x2, x9, #32
	adds x3, x9, x17
	adcs x16, x8, x1
	adcs x24, x9, x2
	adc x25, x7, x7
	subs x17, x8, x17
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x23, x23, x16
	sbcs x11, x11, x24
	sbcs x12, x12, x25
	sbcs x13, x13, x7
	sbcs x8, x8, x7
	sbc x9, x9, x7
	lsl x10, x23, #32
	extr x1, x11, x23, #32
	adds x10, x23, x10
	adc x1, x11, x1
	add x22, x1, x23
	lsl x23, x10, #32
	extr x1, x22, x10, #32
	lsr x2, x22, #32
	adds x3, x22, x23
	adcs x16, x10, x1
	adcs x24, x22, x2
	adc x25, x7, x7
	subs x23, x10, x23
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x12, x12, x16
	sbcs x13, x13, x24
	sbcs x8, x8, x25
	sbcs x9, x9, x7
	sbcs x10, x10, x7
	sbc x22, x22, x7
	lsl x11, x12, #32
	extr x1, x13, x12, #32
	adds x11, x12, x11
	adc x1, x13, x1
	add x12, x1, x12
	lsl x13, x11, #32
	extr x1, x12, x11, #32
	lsr x2, x12, #32
	adds x3, x12, x13
	adcs x16, x11, x1
	adcs x24, x12, x2
	adc x25, x7, x7
	subs x13, x11, x13
	sbcs x3, x3, x1
	sbcs x16, x16, x2
	sbcs x24, x24, x7
	sbc x25, x25, x7
	subs x8, x8, x16
	sbcs x9, x9, x24
	sbcs x10, x10, x25
	sbcs x22, x22, x7
	sbcs x11, x11, x7
	sbc x12, x12, x7
	adds x8, x8, x14
	adcs x9, x9, x15
	adcs x10, x10, x21
	adcs x22, x22, x4
	adcs x11, x11, x5
	adcs x12, x12, x6
	adc x13, x7, x7
	sub x26, x7, #1
	lsr x23, x26, #32
	lsl x24, x26, #32
	sub x25, x26, #1
	subs x1, x8, x23
	sbcs x3, x9, x24
	sbcs x4, x10, x25
	sbcs x5, x22, x26
	sbcs x6, x11, x26
	sbcs x16, x12, x26
	sbcs x2, x13, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x22, x5, x22, hs
	csel x11, x6, x11, hs
	csel x12, x16, x12, hs
	str x8, [x28, #0]
	str x9, [x28, #8]
	str x10, [x28, #16]
	str x22, [x28, #24]
	str x11, [x28, #32]
	str x12, [x28, #40]
	umov x21, v16.d[0]
	umov x22, v16.d[1]
	umov x23, v17.d[0]
	umov x24, v17.d[1]
	umov x25, v18.d[0]
	umov x26, v18.d[1]
	umov x27, v19.d[0]
	umov x28, v19.d[1]
	ret
	.p2align 6
