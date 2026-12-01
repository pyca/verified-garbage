// The functions of `src/internal/vg_p224_window.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p224_window:
	ldr x1, [x0, #1280]
	str x1, [x0, #2848]
	ldr x1, [x0, #1288]
	str x1, [x0, #2856]
	ldr x1, [x0, #1296]
	str x1, [x0, #2864]
	ldr x1, [x0, #1304]
	str x1, [x0, #2872]
	ldr x1, [x0, #1440]
	str x1, [x0, #2880]
	ldr x1, [x0, #1448]
	str x1, [x0, #2888]
	ldr x1, [x0, #1456]
	str x1, [x0, #2896]
	ldr x1, [x0, #1464]
	str x1, [x0, #2904]
	ldr x1, [x0, #224]
	str x1, [x0, #2912]
	ldr x1, [x0, #232]
	str x1, [x0, #2920]
	ldr x1, [x0, #240]
	str x1, [x0, #2928]
	ldr x1, [x0, #248]
	str x1, [x0, #2936]
	ldr x1, [x0, #1280]
	str x1, [x0, #704]
	ldr x1, [x0, #1288]
	str x1, [x0, #712]
	ldr x1, [x0, #1296]
	str x1, [x0, #720]
	ldr x1, [x0, #1304]
	str x1, [x0, #728]
	ldr x1, [x0, #1440]
	str x1, [x0, #736]
	ldr x1, [x0, #1448]
	str x1, [x0, #744]
	ldr x1, [x0, #1456]
	str x1, [x0, #752]
	ldr x1, [x0, #1464]
	str x1, [x0, #760]
	ldr x1, [x0, #224]
	str x1, [x0, #768]
	ldr x1, [x0, #232]
	str x1, [x0, #776]
	ldr x1, [x0, #240]
	str x1, [x0, #784]
	ldr x1, [x0, #248]
	str x1, [x0, #792]
	movz x19, #7, lsl #0
20:
	sub x19, x19, #1
	ldr x1, [x0, #1280]
	str x1, [x0, #512]
	ldr x1, [x0, #1288]
	str x1, [x0, #520]
	ldr x1, [x0, #1296]
	str x1, [x0, #528]
	ldr x1, [x0, #1304]
	str x1, [x0, #536]
	ldr x1, [x0, #1440]
	str x1, [x0, #544]
	ldr x1, [x0, #1448]
	str x1, [x0, #552]
	ldr x1, [x0, #1456]
	str x1, [x0, #560]
	ldr x1, [x0, #1464]
	str x1, [x0, #568]
	ldr x1, [x0, #224]
	str x1, [x0, #576]
	ldr x1, [x0, #232]
	str x1, [x0, #584]
	ldr x1, [x0, #240]
	str x1, [x0, #592]
	ldr x1, [x0, #248]
	str x1, [x0, #600]
	mov v29.d[0], x30
	bl {vg_p224_proj_add}
	umov x30, v29.d[0]
	ldr x1, [x0, #608]
	str x1, [x0, #704]
	ldr x1, [x0, #616]
	str x1, [x0, #712]
	ldr x1, [x0, #624]
	str x1, [x0, #720]
	ldr x1, [x0, #632]
	str x1, [x0, #728]
	ldr x1, [x0, #640]
	str x1, [x0, #736]
	ldr x1, [x0, #648]
	str x1, [x0, #744]
	ldr x1, [x0, #656]
	str x1, [x0, #752]
	ldr x1, [x0, #664]
	str x1, [x0, #760]
	ldr x1, [x0, #672]
	str x1, [x0, #768]
	ldr x1, [x0, #680]
	str x1, [x0, #776]
	ldr x1, [x0, #688]
	str x1, [x0, #784]
	ldr x1, [x0, #696]
	str x1, [x0, #792]
	sub x2, x19, #6
	cbz x2, 21f
	sub x2, x19, #5
	cbz x2, 23f
	sub x2, x19, #4
	cbz x2, 25f
	sub x2, x19, #3
	cbz x2, 27f
	sub x2, x19, #2
	cbz x2, 29f
	sub x2, x19, #1
	cbz x2, 211f
	ldr x1, [x0, #608]
	str x1, [x0, #3520]
	ldr x1, [x0, #616]
	str x1, [x0, #3528]
	ldr x1, [x0, #624]
	str x1, [x0, #3536]
	ldr x1, [x0, #632]
	str x1, [x0, #3544]
	ldr x1, [x0, #640]
	str x1, [x0, #3552]
	ldr x1, [x0, #648]
	str x1, [x0, #3560]
	ldr x1, [x0, #656]
	str x1, [x0, #3568]
	ldr x1, [x0, #664]
	str x1, [x0, #3576]
	ldr x1, [x0, #672]
	str x1, [x0, #3584]
	ldr x1, [x0, #680]
	str x1, [x0, #3592]
	ldr x1, [x0, #688]
	str x1, [x0, #3600]
	ldr x1, [x0, #696]
	str x1, [x0, #3608]
	b 212f
211:
	ldr x1, [x0, #608]
	str x1, [x0, #3424]
	ldr x1, [x0, #616]
	str x1, [x0, #3432]
	ldr x1, [x0, #624]
	str x1, [x0, #3440]
	ldr x1, [x0, #632]
	str x1, [x0, #3448]
	ldr x1, [x0, #640]
	str x1, [x0, #3456]
	ldr x1, [x0, #648]
	str x1, [x0, #3464]
	ldr x1, [x0, #656]
	str x1, [x0, #3472]
	ldr x1, [x0, #664]
	str x1, [x0, #3480]
	ldr x1, [x0, #672]
	str x1, [x0, #3488]
	ldr x1, [x0, #680]
	str x1, [x0, #3496]
	ldr x1, [x0, #688]
	str x1, [x0, #3504]
	ldr x1, [x0, #696]
	str x1, [x0, #3512]
212:
	b 210f
29:
	ldr x1, [x0, #608]
	str x1, [x0, #3328]
	ldr x1, [x0, #616]
	str x1, [x0, #3336]
	ldr x1, [x0, #624]
	str x1, [x0, #3344]
	ldr x1, [x0, #632]
	str x1, [x0, #3352]
	ldr x1, [x0, #640]
	str x1, [x0, #3360]
	ldr x1, [x0, #648]
	str x1, [x0, #3368]
	ldr x1, [x0, #656]
	str x1, [x0, #3376]
	ldr x1, [x0, #664]
	str x1, [x0, #3384]
	ldr x1, [x0, #672]
	str x1, [x0, #3392]
	ldr x1, [x0, #680]
	str x1, [x0, #3400]
	ldr x1, [x0, #688]
	str x1, [x0, #3408]
	ldr x1, [x0, #696]
	str x1, [x0, #3416]
210:
	b 28f
27:
	ldr x1, [x0, #608]
	str x1, [x0, #3232]
	ldr x1, [x0, #616]
	str x1, [x0, #3240]
	ldr x1, [x0, #624]
	str x1, [x0, #3248]
	ldr x1, [x0, #632]
	str x1, [x0, #3256]
	ldr x1, [x0, #640]
	str x1, [x0, #3264]
	ldr x1, [x0, #648]
	str x1, [x0, #3272]
	ldr x1, [x0, #656]
	str x1, [x0, #3280]
	ldr x1, [x0, #664]
	str x1, [x0, #3288]
	ldr x1, [x0, #672]
	str x1, [x0, #3296]
	ldr x1, [x0, #680]
	str x1, [x0, #3304]
	ldr x1, [x0, #688]
	str x1, [x0, #3312]
	ldr x1, [x0, #696]
	str x1, [x0, #3320]
28:
	b 26f
25:
	ldr x1, [x0, #608]
	str x1, [x0, #3136]
	ldr x1, [x0, #616]
	str x1, [x0, #3144]
	ldr x1, [x0, #624]
	str x1, [x0, #3152]
	ldr x1, [x0, #632]
	str x1, [x0, #3160]
	ldr x1, [x0, #640]
	str x1, [x0, #3168]
	ldr x1, [x0, #648]
	str x1, [x0, #3176]
	ldr x1, [x0, #656]
	str x1, [x0, #3184]
	ldr x1, [x0, #664]
	str x1, [x0, #3192]
	ldr x1, [x0, #672]
	str x1, [x0, #3200]
	ldr x1, [x0, #680]
	str x1, [x0, #3208]
	ldr x1, [x0, #688]
	str x1, [x0, #3216]
	ldr x1, [x0, #696]
	str x1, [x0, #3224]
26:
	b 24f
23:
	ldr x1, [x0, #608]
	str x1, [x0, #3040]
	ldr x1, [x0, #616]
	str x1, [x0, #3048]
	ldr x1, [x0, #624]
	str x1, [x0, #3056]
	ldr x1, [x0, #632]
	str x1, [x0, #3064]
	ldr x1, [x0, #640]
	str x1, [x0, #3072]
	ldr x1, [x0, #648]
	str x1, [x0, #3080]
	ldr x1, [x0, #656]
	str x1, [x0, #3088]
	ldr x1, [x0, #664]
	str x1, [x0, #3096]
	ldr x1, [x0, #672]
	str x1, [x0, #3104]
	ldr x1, [x0, #680]
	str x1, [x0, #3112]
	ldr x1, [x0, #688]
	str x1, [x0, #3120]
	ldr x1, [x0, #696]
	str x1, [x0, #3128]
24:
	b 22f
21:
	ldr x1, [x0, #608]
	str x1, [x0, #2944]
	ldr x1, [x0, #616]
	str x1, [x0, #2952]
	ldr x1, [x0, #624]
	str x1, [x0, #2960]
	ldr x1, [x0, #632]
	str x1, [x0, #2968]
	ldr x1, [x0, #640]
	str x1, [x0, #2976]
	ldr x1, [x0, #648]
	str x1, [x0, #2984]
	ldr x1, [x0, #656]
	str x1, [x0, #2992]
	ldr x1, [x0, #664]
	str x1, [x0, #3000]
	ldr x1, [x0, #672]
	str x1, [x0, #3008]
	ldr x1, [x0, #680]
	str x1, [x0, #3016]
	ldr x1, [x0, #688]
	str x1, [x0, #3024]
	ldr x1, [x0, #696]
	str x1, [x0, #3032]
22:
	cbnz x19, 20b
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #512]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #520]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #528]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #536]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #544]
	movz x1, #65535, lsl #0
	movk x1, #65535, lsl #16
	movk x1, #65535, lsl #32
	movk x1, #65535, lsl #48
	str x1, [x0, #552]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #560]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #568]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #576]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #584]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #592]
	movz x1, #0, lsl #0
	movk x1, #0, lsl #16
	movk x1, #0, lsl #32
	movk x1, #0, lsl #48
	str x1, [x0, #600]
	movz x19, #65, lsl #0
213:
	sub x19, x19, #1
	mov v31.d[0], x30
	add x14, x0, #512
	add x15, x0, #576
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #704]
	str x13, [x0, #712]
	str x8, [x0, #720]
	str x9, [x0, #728]
	add x14, x0, #576
	add x15, x0, #576
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #544
	add x15, x0, #800
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #736]
	str x13, [x0, #744]
	str x8, [x0, #752]
	str x9, [x0, #760]
	movz x7, #0, lsl #0
	ldr x8, [x0, #576]
	ldr x9, [x0, #584]
	ldr x10, [x0, #592]
	ldr x11, [x0, #600]
	ldr x2, [x0, #160]
	adds x8, x8, x2
	ldr x2, [x0, #168]
	adcs x9, x9, x2
	ldr x2, [x0, #176]
	adcs x10, x10, x2
	ldr x2, [x0, #184]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #768]
	str x9, [x0, #776]
	str x10, [x0, #784]
	str x11, [x0, #792]
	umov x30, v31.d[0]
	movz x2, #2, lsl #32
	add x19, x19, x2
214:
	mov v31.d[0], x30
	add x14, x0, #768
	add x15, x0, #768
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #736
	add x15, x0, #736
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #832]
	adds x8, x8, x2
	ldr x2, [x0, #840]
	adcs x9, x9, x2
	ldr x2, [x0, #848]
	adcs x10, x10, x2
	ldr x2, [x0, #856]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	add x14, x0, #704
	add x15, x0, #832
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	movz x7, #0, lsl #0
	ldr x8, [x0, #704]
	ldr x9, [x0, #712]
	ldr x10, [x0, #720]
	ldr x11, [x0, #728]
	ldr x2, [x0, #800]
	subs x8, x8, x2
	ldr x2, [x0, #808]
	sbcs x9, x9, x2
	ldr x2, [x0, #816]
	sbcs x10, x10, x2
	ldr x2, [x0, #824]
	sbcs x11, x11, x2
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
	str x8, [x0, #896]
	str x9, [x0, #904]
	str x10, [x0, #912]
	str x11, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #704]
	ldr x9, [x0, #712]
	ldr x10, [x0, #720]
	ldr x11, [x0, #728]
	ldr x2, [x0, #800]
	adds x8, x8, x2
	ldr x2, [x0, #808]
	adcs x9, x9, x2
	ldr x2, [x0, #816]
	adcs x10, x10, x2
	ldr x2, [x0, #824]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	add x14, x0, #896
	add x15, x0, #608
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #896]
	str x13, [x0, #904]
	str x8, [x0, #912]
	str x9, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #896]
	ldr x9, [x0, #904]
	ldr x10, [x0, #912]
	ldr x11, [x0, #920]
	ldr x2, [x0, #896]
	adds x8, x8, x2
	ldr x2, [x0, #904]
	adcs x9, x9, x2
	ldr x2, [x0, #912]
	adcs x10, x10, x2
	ldr x2, [x0, #920]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #896]
	adds x8, x8, x2
	ldr x2, [x0, #904]
	adcs x9, x9, x2
	ldr x2, [x0, #912]
	adcs x10, x10, x2
	ldr x2, [x0, #920]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #896]
	str x9, [x0, #904]
	str x10, [x0, #912]
	str x11, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #864]
	ldr x9, [x0, #872]
	ldr x10, [x0, #880]
	ldr x11, [x0, #888]
	ldr x2, [x0, #864]
	adds x8, x8, x2
	ldr x2, [x0, #872]
	adcs x9, x9, x2
	ldr x2, [x0, #880]
	adcs x10, x10, x2
	ldr x2, [x0, #888]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	add x14, x0, #736
	add x15, x0, #768
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #672]
	str x13, [x0, #680]
	str x8, [x0, #688]
	str x9, [x0, #696]
	movz x7, #0, lsl #0
	ldr x8, [x0, #672]
	ldr x9, [x0, #680]
	ldr x10, [x0, #688]
	ldr x11, [x0, #696]
	ldr x2, [x0, #672]
	adds x8, x8, x2
	ldr x2, [x0, #680]
	adcs x9, x9, x2
	ldr x2, [x0, #688]
	adcs x10, x10, x2
	ldr x2, [x0, #696]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #672]
	str x9, [x0, #680]
	str x10, [x0, #688]
	str x11, [x0, #696]
	add x14, x0, #896
	add x15, x0, #896
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #608]
	str x13, [x0, #616]
	str x8, [x0, #624]
	str x9, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #864]
	subs x8, x8, x2
	ldr x2, [x0, #872]
	sbcs x9, x9, x2
	ldr x2, [x0, #880]
	sbcs x10, x10, x2
	ldr x2, [x0, #888]
	sbcs x11, x11, x2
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
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #864]
	subs x8, x8, x2
	ldr x2, [x0, #872]
	sbcs x9, x9, x2
	ldr x2, [x0, #880]
	sbcs x10, x10, x2
	ldr x2, [x0, #888]
	sbcs x11, x11, x2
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
	str x8, [x0, #608]
	str x9, [x0, #616]
	str x10, [x0, #624]
	str x11, [x0, #632]
	movz x7, #0, lsl #0
	ldr x8, [x0, #864]
	ldr x9, [x0, #872]
	ldr x10, [x0, #880]
	ldr x11, [x0, #888]
	ldr x2, [x0, #608]
	subs x8, x8, x2
	ldr x2, [x0, #616]
	sbcs x9, x9, x2
	ldr x2, [x0, #624]
	sbcs x10, x10, x2
	ldr x2, [x0, #632]
	sbcs x11, x11, x2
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	add x14, x0, #896
	add x15, x0, #640
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #640]
	str x13, [x0, #648]
	str x8, [x0, #656]
	str x9, [x0, #664]
	add x14, x0, #832
	add x15, x0, #832
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #832]
	adds x8, x8, x2
	ldr x2, [x0, #840]
	adcs x9, x9, x2
	ldr x2, [x0, #848]
	adcs x10, x10, x2
	ldr x2, [x0, #856]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #640]
	ldr x9, [x0, #648]
	ldr x10, [x0, #656]
	ldr x11, [x0, #664]
	ldr x2, [x0, #832]
	subs x8, x8, x2
	ldr x2, [x0, #840]
	sbcs x9, x9, x2
	ldr x2, [x0, #848]
	sbcs x10, x10, x2
	ldr x2, [x0, #856]
	sbcs x11, x11, x2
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
	str x8, [x0, #640]
	str x9, [x0, #648]
	str x10, [x0, #656]
	str x11, [x0, #664]
	umov x30, v31.d[0]
	mov v31.d[0], x30
	add x14, x0, #672
	add x15, x0, #672
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #640
	add x15, x0, #640
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #832]
	adds x8, x8, x2
	ldr x2, [x0, #840]
	adcs x9, x9, x2
	ldr x2, [x0, #848]
	adcs x10, x10, x2
	ldr x2, [x0, #856]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	add x14, x0, #608
	add x15, x0, #832
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #864]
	str x13, [x0, #872]
	str x8, [x0, #880]
	str x9, [x0, #888]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #800]
	subs x8, x8, x2
	ldr x2, [x0, #808]
	sbcs x9, x9, x2
	ldr x2, [x0, #816]
	sbcs x10, x10, x2
	ldr x2, [x0, #824]
	sbcs x11, x11, x2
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
	str x8, [x0, #896]
	str x9, [x0, #904]
	str x10, [x0, #912]
	str x11, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #608]
	ldr x9, [x0, #616]
	ldr x10, [x0, #624]
	ldr x11, [x0, #632]
	ldr x2, [x0, #800]
	adds x8, x8, x2
	ldr x2, [x0, #808]
	adcs x9, x9, x2
	ldr x2, [x0, #816]
	adcs x10, x10, x2
	ldr x2, [x0, #824]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #704]
	str x9, [x0, #712]
	str x10, [x0, #720]
	str x11, [x0, #728]
	add x14, x0, #896
	add x15, x0, #704
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #896]
	str x13, [x0, #904]
	str x8, [x0, #912]
	str x9, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #896]
	ldr x9, [x0, #904]
	ldr x10, [x0, #912]
	ldr x11, [x0, #920]
	ldr x2, [x0, #896]
	adds x8, x8, x2
	ldr x2, [x0, #904]
	adcs x9, x9, x2
	ldr x2, [x0, #912]
	adcs x10, x10, x2
	ldr x2, [x0, #920]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #704]
	str x9, [x0, #712]
	str x10, [x0, #720]
	str x11, [x0, #728]
	movz x7, #0, lsl #0
	ldr x8, [x0, #704]
	ldr x9, [x0, #712]
	ldr x10, [x0, #720]
	ldr x11, [x0, #728]
	ldr x2, [x0, #896]
	adds x8, x8, x2
	ldr x2, [x0, #904]
	adcs x9, x9, x2
	ldr x2, [x0, #912]
	adcs x10, x10, x2
	ldr x2, [x0, #920]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #896]
	str x9, [x0, #904]
	str x10, [x0, #912]
	str x11, [x0, #920]
	movz x7, #0, lsl #0
	ldr x8, [x0, #864]
	ldr x9, [x0, #872]
	ldr x10, [x0, #880]
	ldr x11, [x0, #888]
	ldr x2, [x0, #864]
	adds x8, x8, x2
	ldr x2, [x0, #872]
	adcs x9, x9, x2
	ldr x2, [x0, #880]
	adcs x10, x10, x2
	ldr x2, [x0, #888]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #864]
	str x9, [x0, #872]
	str x10, [x0, #880]
	str x11, [x0, #888]
	add x14, x0, #640
	add x15, x0, #672
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #768]
	str x13, [x0, #776]
	str x8, [x0, #784]
	str x9, [x0, #792]
	movz x7, #0, lsl #0
	ldr x8, [x0, #768]
	ldr x9, [x0, #776]
	ldr x10, [x0, #784]
	ldr x11, [x0, #792]
	ldr x2, [x0, #768]
	adds x8, x8, x2
	ldr x2, [x0, #776]
	adcs x9, x9, x2
	ldr x2, [x0, #784]
	adcs x10, x10, x2
	ldr x2, [x0, #792]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #768]
	str x9, [x0, #776]
	str x10, [x0, #784]
	str x11, [x0, #792]
	add x14, x0, #896
	add x15, x0, #896
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #704]
	str x13, [x0, #712]
	str x8, [x0, #720]
	str x9, [x0, #728]
	movz x7, #0, lsl #0
	ldr x8, [x0, #704]
	ldr x9, [x0, #712]
	ldr x10, [x0, #720]
	ldr x11, [x0, #728]
	ldr x2, [x0, #864]
	subs x8, x8, x2
	ldr x2, [x0, #872]
	sbcs x9, x9, x2
	ldr x2, [x0, #880]
	sbcs x10, x10, x2
	ldr x2, [x0, #888]
	sbcs x11, x11, x2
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
	str x8, [x0, #704]
	str x9, [x0, #712]
	str x10, [x0, #720]
	str x11, [x0, #728]
	movz x7, #0, lsl #0
	ldr x8, [x0, #704]
	ldr x9, [x0, #712]
	ldr x10, [x0, #720]
	ldr x11, [x0, #728]
	ldr x2, [x0, #864]
	subs x8, x8, x2
	ldr x2, [x0, #872]
	sbcs x9, x9, x2
	ldr x2, [x0, #880]
	sbcs x10, x10, x2
	ldr x2, [x0, #888]
	sbcs x11, x11, x2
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
	str x8, [x0, #704]
	str x9, [x0, #712]
	str x10, [x0, #720]
	str x11, [x0, #728]
	movz x7, #0, lsl #0
	ldr x8, [x0, #864]
	ldr x9, [x0, #872]
	ldr x10, [x0, #880]
	ldr x11, [x0, #888]
	ldr x2, [x0, #704]
	subs x8, x8, x2
	ldr x2, [x0, #712]
	sbcs x9, x9, x2
	ldr x2, [x0, #720]
	sbcs x10, x10, x2
	ldr x2, [x0, #728]
	sbcs x11, x11, x2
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
	str x8, [x0, #736]
	str x9, [x0, #744]
	str x10, [x0, #752]
	str x11, [x0, #760]
	add x14, x0, #896
	add x15, x0, #736
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #736]
	str x13, [x0, #744]
	str x8, [x0, #752]
	str x9, [x0, #760]
	add x14, x0, #832
	add x15, x0, #832
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #832]
	str x13, [x0, #840]
	str x8, [x0, #848]
	str x9, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #832]
	ldr x9, [x0, #840]
	ldr x10, [x0, #848]
	ldr x11, [x0, #856]
	ldr x2, [x0, #832]
	adds x8, x8, x2
	ldr x2, [x0, #840]
	adcs x9, x9, x2
	ldr x2, [x0, #848]
	adcs x10, x10, x2
	ldr x2, [x0, #856]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #832]
	str x9, [x0, #840]
	str x10, [x0, #848]
	str x11, [x0, #856]
	movz x7, #0, lsl #0
	ldr x8, [x0, #736]
	ldr x9, [x0, #744]
	ldr x10, [x0, #752]
	ldr x11, [x0, #760]
	ldr x2, [x0, #832]
	subs x8, x8, x2
	ldr x2, [x0, #840]
	sbcs x9, x9, x2
	ldr x2, [x0, #848]
	sbcs x10, x10, x2
	ldr x2, [x0, #856]
	sbcs x11, x11, x2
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
	str x8, [x0, #736]
	str x9, [x0, #744]
	str x10, [x0, #752]
	str x11, [x0, #760]
	umov x30, v31.d[0]
	movz x2, #1, lsl #32
	sub x19, x19, x2
	lsr x2, x19, #32
	cbnz x2, 214b
	mov v31.d[0], x30
	add x14, x0, #704
	add x15, x0, #768
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #512]
	str x13, [x0, #520]
	str x8, [x0, #528]
	str x9, [x0, #536]
	add x14, x0, #768
	add x15, x0, #768
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #800]
	str x13, [x0, #808]
	str x8, [x0, #816]
	str x9, [x0, #824]
	add x14, x0, #800
	add x15, x0, #768
	bl {vg_p224_mul4_mod_p}
	str x12, [x0, #576]
	str x13, [x0, #584]
	str x8, [x0, #592]
	str x9, [x0, #600]
	movz x7, #0, lsl #0
	ldr x8, [x0, #736]
	ldr x9, [x0, #744]
	ldr x10, [x0, #752]
	ldr x11, [x0, #760]
	ldr x2, [x0, #160]
	adds x8, x8, x2
	ldr x2, [x0, #168]
	adcs x9, x9, x2
	ldr x2, [x0, #176]
	adcs x10, x10, x2
	ldr x2, [x0, #184]
	adcs x11, x11, x2
	adc x12, x7, x7
	ldr x2, [x0, #64]
	subs x1, x8, x2
	ldr x2, [x0, #72]
	sbcs x3, x9, x2
	ldr x2, [x0, #80]
	sbcs x4, x10, x2
	ldr x2, [x0, #88]
	sbcs x5, x11, x2
	sbcs x2, x12, x7
	csel x8, x1, x8, hs
	csel x9, x3, x9, hs
	csel x10, x4, x10, hs
	csel x11, x5, x11, hs
	str x8, [x0, #544]
	str x9, [x0, #552]
	str x10, [x0, #560]
	str x11, [x0, #568]
	umov x30, v31.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #768]
	ldr x2, [x0, #776]
	orr x1, x1, x2
	ldr x2, [x0, #784]
	orr x1, x1, x2
	ldr x2, [x0, #792]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x9, [x0, #544]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #0
	movk x4, #0, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #65535, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #544]
	ldr x9, [x0, #552]
	bic x9, x9, x2, ror #0
	movz x4, #65535, lsl #0
	movk x4, #65535, lsl #16
	movk x4, #65535, lsl #32
	movk x4, #65535, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #552]
	ldr x9, [x0, #560]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #0
	movk x4, #0, lsl #16
	movk x4, #0, lsl #32
	movk x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #560]
	ldr x9, [x0, #568]
	bic x9, x9, x2, ror #0
	movz x4, #0, lsl #0
	movk x4, #0, lsl #16
	movk x4, #0, lsl #32
	movk x4, #0, lsl #48
	and x4, x4, x2
	orr x4, x4, x9
	str x4, [x0, #568]
	lsl x16, x19, #2
	add x16, x0, x16
	ldrb w2, [x16, #1827]
	add x2, x2, x2
	ldrb w4, [x16, #1826]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1825]
	add x2, x2, x4
	add x2, x2, x2
	ldrb w4, [x16, #1824]
	add x2, x2, x4
	sub x3, x2, #8
	lsr x4, x3, #63
	movz x9, #0, lsl #0
	sub x4, x9, x4
	eor x2, x3, x4
	sub x2, x2, x4
	sub x3, x2, #1
	lsr x3, x3, #63
	sub x5, x2, #2
	lsr x5, x5, #63
	sub x6, x2, #3
	lsr x6, x6, #63
	sub x7, x2, #4
	lsr x7, x7, #63
	sub x8, x2, #5
	lsr x8, x8, #63
	sub x10, x2, #6
	lsr x10, x10, #63
	sub x11, x2, #7
	lsr x11, x11, #63
	sub x12, x2, #8
	lsr x12, x12, #63
	sub x1, x9, x3
	sub x3, x3, x5
	sub x5, x5, x6
	sub x6, x6, x7
	sub x7, x7, x8
	sub x8, x8, x10
	sub x10, x10, x11
	sub x11, x11, x12
	sub x12, x12, #1
	movz x4, #0, lsl #0
	ldr x9, [x0, #2848]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #2944]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3040]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3136]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3232]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3328]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3424]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3520]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #704]
	movz x4, #0, lsl #0
	ldr x9, [x0, #2856]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #2952]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3048]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3144]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3240]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3336]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3432]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3528]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #712]
	movz x4, #0, lsl #0
	ldr x9, [x0, #2864]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #2960]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3056]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3152]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3248]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3344]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3440]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3536]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #720]
	movz x4, #0, lsl #0
	ldr x9, [x0, #2872]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #2968]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3064]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3160]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3256]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3352]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3448]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3544]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #728]
	movz x4, #0, lsl #0
	movz x9, #0, lsl #0
	movk x9, #0, lsl #16
	movk x9, #65535, lsl #32
	movk x9, #65535, lsl #48
	and x4, x9, x1
	ldr x9, [x0, #2880]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #2976]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3072]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3168]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3264]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3360]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3456]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3552]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #736]
	movz x4, #0, lsl #0
	movz x9, #65535, lsl #0
	movk x9, #65535, lsl #16
	movk x9, #65535, lsl #32
	movk x9, #65535, lsl #48
	and x4, x9, x1
	ldr x9, [x0, #2888]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #2984]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3080]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3176]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3272]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3368]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3464]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3560]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #744]
	movz x4, #0, lsl #0
	movz x9, #0, lsl #0
	movk x9, #0, lsl #16
	movk x9, #0, lsl #32
	movk x9, #0, lsl #48
	and x4, x9, x1
	ldr x9, [x0, #2896]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #2992]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3088]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3184]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3280]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3376]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3472]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3568]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #752]
	movz x4, #0, lsl #0
	movz x9, #0, lsl #0
	movk x9, #0, lsl #16
	movk x9, #0, lsl #32
	movk x9, #0, lsl #48
	and x4, x9, x1
	ldr x9, [x0, #2904]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #3000]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3096]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3192]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3288]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3384]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3480]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3576]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #760]
	movz x4, #0, lsl #0
	ldr x9, [x0, #2912]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #3008]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3104]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3200]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3296]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3392]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3488]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3584]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #768]
	movz x4, #0, lsl #0
	ldr x9, [x0, #2920]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #3016]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3112]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3208]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3304]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3400]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3496]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3592]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #776]
	movz x4, #0, lsl #0
	ldr x9, [x0, #2928]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #3024]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3120]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3216]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3312]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3408]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3504]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3600]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #784]
	movz x4, #0, lsl #0
	ldr x9, [x0, #2936]
	and x2, x9, x3
	orr x4, x4, x2
	ldr x9, [x0, #3032]
	and x2, x9, x5
	orr x4, x4, x2
	ldr x9, [x0, #3128]
	and x2, x9, x6
	orr x4, x4, x2
	ldr x9, [x0, #3224]
	and x2, x9, x7
	orr x4, x4, x2
	ldr x9, [x0, #3320]
	and x2, x9, x8
	orr x4, x4, x2
	ldr x9, [x0, #3416]
	and x2, x9, x10
	orr x4, x4, x2
	ldr x9, [x0, #3512]
	and x2, x9, x11
	orr x4, x4, x2
	ldr x9, [x0, #3608]
	and x2, x9, x12
	orr x4, x4, x2
	str x4, [x0, #792]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #736]
	subs x8, x8, x2
	ldr x2, [x0, #744]
	sbcs x9, x9, x2
	ldr x2, [x0, #752]
	sbcs x10, x10, x2
	ldr x2, [x0, #760]
	sbcs x11, x11, x2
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
	str x8, [x0, #1024]
	str x9, [x0, #1032]
	str x10, [x0, #1040]
	str x11, [x0, #1048]
	lsl x16, x19, #2
	add x16, x0, x16
	ldrb w3, [x16, #1827]
	sub x3, x3, #1
	ldr x1, [x0, #736]
	ldr x2, [x0, #1024]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #736]
	ldr x1, [x0, #744]
	ldr x2, [x0, #1032]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #744]
	ldr x1, [x0, #752]
	ldr x2, [x0, #1040]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #752]
	ldr x1, [x0, #760]
	ldr x2, [x0, #1048]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #760]
	mov v29.d[0], x30
	bl {vg_p224_proj_add}
	umov x30, v29.d[0]
	ldr x1, [x0, #608]
	str x1, [x0, #512]
	ldr x1, [x0, #616]
	str x1, [x0, #520]
	ldr x1, [x0, #624]
	str x1, [x0, #528]
	ldr x1, [x0, #632]
	str x1, [x0, #536]
	ldr x1, [x0, #640]
	str x1, [x0, #544]
	ldr x1, [x0, #648]
	str x1, [x0, #552]
	ldr x1, [x0, #656]
	str x1, [x0, #560]
	ldr x1, [x0, #664]
	str x1, [x0, #568]
	ldr x1, [x0, #672]
	str x1, [x0, #576]
	ldr x1, [x0, #680]
	str x1, [x0, #584]
	ldr x1, [x0, #688]
	str x1, [x0, #592]
	ldr x1, [x0, #696]
	str x1, [x0, #600]
	cbnz x19, 213b
	ret
	.p2align 6
