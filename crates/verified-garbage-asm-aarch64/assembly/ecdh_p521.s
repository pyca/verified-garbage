// The functions of `src/ecdh_p521.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p521_neon:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v25.2d, x30
	bl {vg_p521_ecdh_start}
	umov x30, v25.d[0]
	bl {vg_p521_ecdh_table58}
	ldr x1, [x0, #2296]
	str x1, [x0, #4600]
	ldr x1, [x0, #2304]
	str x1, [x0, #4608]
	ldr x1, [x0, #2312]
	str x1, [x0, #4616]
	ldr x1, [x0, #2320]
	str x1, [x0, #4624]
	ldr x1, [x0, #2328]
	str x1, [x0, #4632]
	ldr x1, [x0, #2336]
	str x1, [x0, #4640]
	ldr x1, [x0, #2344]
	str x1, [x0, #4648]
	ldr x1, [x0, #2352]
	str x1, [x0, #4656]
	ldr x1, [x0, #2360]
	str x1, [x0, #4664]
	ldr x1, [x0, #136]
	str x1, [x0, #4672]
	ldr x1, [x0, #144]
	str x1, [x0, #4680]
	ldr x1, [x0, #152]
	str x1, [x0, #4688]
	ldr x1, [x0, #160]
	str x1, [x0, #4696]
	ldr x1, [x0, #168]
	str x1, [x0, #4704]
	ldr x1, [x0, #176]
	str x1, [x0, #4712]
	ldr x1, [x0, #184]
	str x1, [x0, #4720]
	ldr x1, [x0, #192]
	str x1, [x0, #4728]
	ldr x1, [x0, #200]
	str x1, [x0, #4736]
	add x0, x0, #3304
	str x26, [x0, #4824]
	str x27, [x0, #4832]
	mov v30.d[1], x20
	movz x16, #16, lsl #0
	mov v26.d[0], x16
	bl {vg_p521_tback58}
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
	add x27, x0, #2520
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
	add x27, x0, #2592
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
	bl {vg_p521_ecdh_digit58}
	bl {vg_p521_dbl58_neon}
	bl {vg_p521_dbl58_neon_tail}
	bl {vg_p521_dbl58_neon}
	bl {vg_p521_dbl58_neon_tail}
	bl {vg_p521_dbl58_neon}
	bl {vg_p521_dbl58_neon_tail}
	bl {vg_p521_dbl58_neon}
	bl {vg_p521_dbl58_neon_tail}
	bl {vg_p521_dbl58_neon}
	bl {vg_p521_dbl58_neon_tail}
	bl {vg_p521_madd58_neon_head}
	bl {vg_p521_madd58_neon}
	bl {vg_p521_madd58_neon_tail}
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
	bl {vg_p521_sqr58}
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
	ldr x26, [x0, #4824]
	ldr x27, [x0, #4832]
	sub x0, x0, #3304
	ldr x8, [x0, #4456]
	ldr x9, [x0, #4464]
	ldr x10, [x0, #4472]
	ldr x11, [x0, #4480]
	ldr x12, [x0, #4488]
	ldr x13, [x0, #4496]
	ldr x14, [x0, #4504]
	ldr x15, [x0, #4512]
	ldr x21, [x0, #4520]
	movz x7, #0, lsl #0
	ldr x2, [x0, #4528]
	adds x8, x8, x2
	ldr x2, [x0, #4536]
	adcs x9, x9, x2
	ldr x2, [x0, #4544]
	adcs x10, x10, x2
	ldr x2, [x0, #4552]
	adcs x11, x11, x2
	ldr x2, [x0, #4560]
	adcs x12, x12, x2
	ldr x2, [x0, #4568]
	adcs x13, x13, x2
	ldr x2, [x0, #4576]
	adcs x14, x14, x2
	ldr x2, [x0, #4584]
	adcs x15, x15, x2
	ldr x2, [x0, #4592]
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
	ldr x8, [x0, #4600]
	ldr x9, [x0, #4608]
	ldr x10, [x0, #4616]
	ldr x11, [x0, #4624]
	ldr x12, [x0, #4632]
	ldr x13, [x0, #4640]
	ldr x14, [x0, #4648]
	ldr x15, [x0, #4656]
	ldr x21, [x0, #4664]
	movz x7, #0, lsl #0
	ldr x2, [x0, #4672]
	adds x8, x8, x2
	ldr x2, [x0, #4680]
	adcs x9, x9, x2
	ldr x2, [x0, #4688]
	adcs x10, x10, x2
	ldr x2, [x0, #4696]
	adcs x11, x11, x2
	ldr x2, [x0, #4704]
	adcs x12, x12, x2
	ldr x2, [x0, #4712]
	adcs x13, x13, x2
	ldr x2, [x0, #4720]
	adcs x14, x14, x2
	ldr x2, [x0, #4728]
	adcs x15, x15, x2
	ldr x2, [x0, #4736]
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
	bl {vg_p521_ecdh_finish}
	umov x30, v25.d[0]
	add x9, x30, #0
	bl {vg_clear_regs_hi}
	add x30, x9, #0
	add w0, w0, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_ecdh_p521:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v25.2d, x30
	bl {vg_p521_ecdh_start}
	umov x30, v25.d[0]
	bl {vg_p521_ecdh_table58}
	ldr x1, [x0, #2296]
	str x1, [x0, #4600]
	ldr x1, [x0, #2304]
	str x1, [x0, #4608]
	ldr x1, [x0, #2312]
	str x1, [x0, #4616]
	ldr x1, [x0, #2320]
	str x1, [x0, #4624]
	ldr x1, [x0, #2328]
	str x1, [x0, #4632]
	ldr x1, [x0, #2336]
	str x1, [x0, #4640]
	ldr x1, [x0, #2344]
	str x1, [x0, #4648]
	ldr x1, [x0, #2352]
	str x1, [x0, #4656]
	ldr x1, [x0, #2360]
	str x1, [x0, #4664]
	ldr x1, [x0, #136]
	str x1, [x0, #4672]
	ldr x1, [x0, #144]
	str x1, [x0, #4680]
	ldr x1, [x0, #152]
	str x1, [x0, #4688]
	ldr x1, [x0, #160]
	str x1, [x0, #4696]
	ldr x1, [x0, #168]
	str x1, [x0, #4704]
	ldr x1, [x0, #176]
	str x1, [x0, #4712]
	ldr x1, [x0, #184]
	str x1, [x0, #4720]
	ldr x1, [x0, #192]
	str x1, [x0, #4728]
	ldr x1, [x0, #200]
	str x1, [x0, #4736]
	add x0, x0, #3304
	str x26, [x0, #4824]
	str x27, [x0, #4832]
	mov v30.d[1], x20
	movz x16, #16, lsl #0
	mov v26.d[0], x16
	bl {vg_p521_tback58}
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
	add x27, x0, #2520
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
	add x27, x0, #2592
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
	bl {vg_p521_ecdh_digit58}
	bl {vg_p521_dbl58}
	bl {vg_p521_dbl58}
	bl {vg_p521_dbl58}
	bl {vg_p521_dbl58}
	bl {vg_p521_dbl58}
	bl {vg_p521_madd58}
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
	bl {vg_p521_sqr58}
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
	ldr x26, [x0, #4824]
	ldr x27, [x0, #4832]
	sub x0, x0, #3304
	ldr x8, [x0, #4456]
	ldr x9, [x0, #4464]
	ldr x10, [x0, #4472]
	ldr x11, [x0, #4480]
	ldr x12, [x0, #4488]
	ldr x13, [x0, #4496]
	ldr x14, [x0, #4504]
	ldr x15, [x0, #4512]
	ldr x21, [x0, #4520]
	movz x7, #0, lsl #0
	ldr x2, [x0, #4528]
	adds x8, x8, x2
	ldr x2, [x0, #4536]
	adcs x9, x9, x2
	ldr x2, [x0, #4544]
	adcs x10, x10, x2
	ldr x2, [x0, #4552]
	adcs x11, x11, x2
	ldr x2, [x0, #4560]
	adcs x12, x12, x2
	ldr x2, [x0, #4568]
	adcs x13, x13, x2
	ldr x2, [x0, #4576]
	adcs x14, x14, x2
	ldr x2, [x0, #4584]
	adcs x15, x15, x2
	ldr x2, [x0, #4592]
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
	ldr x8, [x0, #4600]
	ldr x9, [x0, #4608]
	ldr x10, [x0, #4616]
	ldr x11, [x0, #4624]
	ldr x12, [x0, #4632]
	ldr x13, [x0, #4640]
	ldr x14, [x0, #4648]
	ldr x15, [x0, #4656]
	ldr x21, [x0, #4664]
	movz x7, #0, lsl #0
	ldr x2, [x0, #4672]
	adds x8, x8, x2
	ldr x2, [x0, #4680]
	adcs x9, x9, x2
	ldr x2, [x0, #4688]
	adcs x10, x10, x2
	ldr x2, [x0, #4696]
	adcs x11, x11, x2
	ldr x2, [x0, #4704]
	adcs x12, x12, x2
	ldr x2, [x0, #4712]
	adcs x13, x13, x2
	ldr x2, [x0, #4720]
	adcs x14, x14, x2
	ldr x2, [x0, #4728]
	adcs x15, x15, x2
	ldr x2, [x0, #4736]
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
	bl {vg_p521_ecdh_finish}
	umov x30, v25.d[0]
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	add w0, w0, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
