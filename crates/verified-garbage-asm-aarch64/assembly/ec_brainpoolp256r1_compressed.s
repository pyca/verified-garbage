// The functions of `src/ec_brainpoolp256r1_compressed.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec_brainpoolp256r1_compress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x25, [x4, #48]
	str x30, [x4, #56]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp256r1_setup}
	ldr x30, [x0, #56]
	movz x1, #23404, lsl #0
	movk x1, #42566, lsl #16
	movk x1, #57211, lsl #32
	movk x1, #36094, lsl #48
	str x1, [x0, #1312]
	movz x1, #20301, lsl #0
	movk x1, #24909, lsl #16
	movk x1, #19494, lsl #32
	movk x1, #23758, lsl #48
	str x1, [x0, #1320]
	movz x1, #51207, lsl #0
	movk x1, #27418, lsl #16
	movk x1, #56013, lsl #32
	movk x1, #41452, lsl #48
	str x1, [x0, #1328]
	movz x1, #32680, lsl #0
	movk x1, #58773, lsl #16
	movk x1, #43553, lsl #32
	movk x1, #18199, lsl #48
	str x1, [x0, #1336]
	movz x1, #62319, lsl #0
	movk x1, #49344, lsl #16
	movk x1, #19826, lsl #32
	movk x1, #1490, lsl #48
	str x1, [x0, #1344]
	movz x1, #48985, lsl #0
	movk x1, #52305, lsl #16
	movk x1, #19017, lsl #32
	movk x1, #2755, lsl #48
	str x1, [x0, #1352]
	movz x1, #59865, lsl #0
	movk x1, #22514, lsl #16
	movk x1, #39059, lsl #32
	movk x1, #25802, lsl #48
	str x1, [x0, #1360]
	movz x1, #51518, lsl #0
	movk x1, #18083, lsl #16
	movk x1, #62838, lsl #32
	movk x1, #5684, lsl #48
	str x1, [x0, #1368]
	add x2, x6, #33
	ldr x5, [x2, #24]
	rev x5, x5
	str x5, [x0, #1216]
	ldr x5, [x2, #16]
	rev x5, x5
	str x5, [x0, #1224]
	ldr x5, [x2, #8]
	rev x5, x5
	str x5, [x0, #1232]
	ldr x5, [x2, #0]
	rev x5, x5
	str x5, [x0, #1240]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	movz x5, #4, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	mov v28.d[0], x30
	bl {vg_brainpoolp256r1_check_point}
	umov x30, v28.d[0]
	ldr x3, [x0, #1472]
	ldr x1, [x0, #1216]
	movz x2, #1, lsl #0
	and x1, x1, x2
	add x1, x1, #2
	and x1, x1, x3
	strb w1, [x20, #0]
	ldr x1, [x0, #1120]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #25
	str x1, [x17, #0]
	ldr x1, [x0, #1128]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #17
	str x1, [x17, #0]
	ldr x1, [x0, #1136]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #9
	str x1, [x17, #0]
	ldr x1, [x0, #1144]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #1
	str x1, [x17, #0]
	ldr x19, [x0, #0]
	ldr x20, [x0, #8]
	ldr x21, [x0, #16]
	ldr x22, [x0, #24]
	ldr x23, [x0, #32]
	ldr x24, [x0, #40]
	ldr x25, [x0, #48]
	ldr x30, [x0, #56]
	movz x1, #1, lsl #0
	and x0, x3, x1
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v27.2d, #0
	movi v28.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6

vg_ec_brainpoolp256r1_decompress_public_key:
	add x4, x2, #0
	add x6, x1, #0
	add x3, x1, #1
	add x1, x3, #0
	add x2, x3, #0
	str x19, [x4, #0]
	str x20, [x4, #8]
	str x21, [x4, #16]
	str x22, [x4, #24]
	str x23, [x4, #32]
	str x24, [x4, #40]
	str x25, [x4, #48]
	str x30, [x4, #56]
	add x20, x0, #0
	add x0, x4, #0
	bl {vg_brainpoolp256r1_setup}
	ldr x30, [x0, #56]
	movz x1, #23404, lsl #0
	movk x1, #42566, lsl #16
	movk x1, #57211, lsl #32
	movk x1, #36094, lsl #48
	str x1, [x0, #1312]
	movz x1, #20301, lsl #0
	movk x1, #24909, lsl #16
	movk x1, #19494, lsl #32
	movk x1, #23758, lsl #48
	str x1, [x0, #1320]
	movz x1, #51207, lsl #0
	movk x1, #27418, lsl #16
	movk x1, #56013, lsl #32
	movk x1, #41452, lsl #48
	str x1, [x0, #1328]
	movz x1, #32680, lsl #0
	movk x1, #58773, lsl #16
	movk x1, #43553, lsl #32
	movk x1, #18199, lsl #48
	str x1, [x0, #1336]
	movz x1, #62319, lsl #0
	movk x1, #49344, lsl #16
	movk x1, #19826, lsl #32
	movk x1, #1490, lsl #48
	str x1, [x0, #1344]
	movz x1, #48985, lsl #0
	movk x1, #52305, lsl #16
	movk x1, #19017, lsl #32
	movk x1, #2755, lsl #48
	str x1, [x0, #1352]
	movz x1, #59865, lsl #0
	movk x1, #22514, lsl #16
	movk x1, #39059, lsl #32
	movk x1, #25802, lsl #48
	str x1, [x0, #1360]
	movz x1, #51518, lsl #0
	movk x1, #18083, lsl #16
	movk x1, #62838, lsl #32
	movk x1, #5684, lsl #48
	str x1, [x0, #1368]
	movz x7, #0, lsl #0
	ldrb w1, [x6, #0]
	str x1, [x0, #1088]
	movz x5, #1, lsl #0
	orr x1, x1, x5
	movz x5, #3, lsl #0
	eor x1, x1, x5
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1120]
	ldr x2, [x0, #64]
	subs x16, x1, x2
	ldr x1, [x0, #1128]
	ldr x2, [x0, #72]
	sbcs x16, x1, x2
	ldr x1, [x0, #1136]
	ldr x2, [x0, #80]
	sbcs x16, x1, x2
	ldr x1, [x0, #1144]
	ldr x2, [x0, #88]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1152
	add x22, x0, #1120
	add x23, x0, #1312
	bl {vg_brainpoolp256r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1376
	add x22, x0, #1152
	add x23, x0, #1152
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #1408
	add x22, x0, #1376
	add x23, x0, #1152
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #1376
	add x22, x0, #256
	add x23, x0, #1152
	bl {vg_brainpoolp256r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1408]
	ldr x9, [x0, #1416]
	ldr x10, [x0, #1424]
	ldr x11, [x0, #1432]
	ldr x2, [x0, #1376]
	adds x8, x8, x2
	ldr x2, [x0, #1384]
	adcs x9, x9, x2
	ldr x2, [x0, #1392]
	adcs x10, x10, x2
	ldr x2, [x0, #1400]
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
	str x8, [x0, #1280]
	str x9, [x0, #1288]
	str x10, [x0, #1296]
	str x11, [x0, #1304]
	movz x7, #0, lsl #0
	ldr x8, [x0, #1280]
	ldr x9, [x0, #1288]
	ldr x10, [x0, #1296]
	ldr x11, [x0, #1304]
	ldr x2, [x0, #1344]
	adds x8, x8, x2
	ldr x2, [x0, #1352]
	adcs x9, x9, x2
	ldr x2, [x0, #1360]
	adcs x10, x10, x2
	ldr x2, [x0, #1368]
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
	str x8, [x0, #1408]
	str x9, [x0, #1416]
	str x10, [x0, #1424]
	str x11, [x0, #1432]
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	ldr x1, [x0, #1408]
	str x1, [x0, #512]
	ldr x1, [x0, #1416]
	str x1, [x0, #520]
	ldr x1, [x0, #1424]
	str x1, [x0, #528]
	ldr x1, [x0, #1432]
	str x1, [x0, #536]
	mov v29.d[0], x30
	movz x1, #768, lsl #0
	movz x2, #1408, lsl #0
	movz x3, #1408, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #544, lsl #0
	movz x2, #512, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #576, lsl #0
	movz x2, #544, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #608, lsl #0
	movz x2, #576, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #640, lsl #0
	movz x2, #608, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #672, lsl #0
	movz x2, #640, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #704, lsl #0
	movz x2, #672, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #736, lsl #0
	movz x2, #704, lsl #0
	movz x3, #768, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	ldr x1, [x0, #576]
	str x1, [x0, #992]
	ldr x1, [x0, #584]
	str x1, [x0, #1000]
	ldr x1, [x0, #592]
	str x1, [x0, #1008]
	ldr x1, [x0, #600]
	str x1, [x0, #1016]
	movz x19, #5, lsl #0
20:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 20b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
21:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 21b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
22:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 22b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #672, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
23:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 23b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
24:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 24b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
25:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 25b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #672, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
26:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 26b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #2, lsl #0
27:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 27b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
28:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 28b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
29:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 29b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
210:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 210b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
211:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 211b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
212:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 212b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #672, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #2, lsl #0
213:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 213b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
214:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 214b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
215:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 215b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
216:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 216b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #1, lsl #0
217:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 217b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
218:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 218b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
219:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 219b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
220:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 220b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
221:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 221b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #1, lsl #0
222:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 222b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #8, lsl #0
223:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 223b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #7, lsl #0
224:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 224b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
225:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 225b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
226:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 226b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
227:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 227b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #672, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #1, lsl #0
228:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 228b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
229:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 229b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
230:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 230b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
231:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 231b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #1, lsl #0
232:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 232b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
233:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 233b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #7, lsl #0
234:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 234b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
235:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 235b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
236:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 236b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
237:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 237b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #544, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
238:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 238b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #10, lsl #0
239:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 239b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
240:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 240b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #12, lsl #0
241:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 241b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #640, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #3, lsl #0
242:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 242b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #3, lsl #0
243:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 243b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #9, lsl #0
244:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 244b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #2, lsl #0
245:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 245b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #512, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #7, lsl #0
246:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 246b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #736, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
247:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 247b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #672, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #4, lsl #0
248:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 248b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #5, lsl #0
249:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 249b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #576, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #6, lsl #0
250:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 250b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #704, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #3, lsl #0
251:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 251b
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #608, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	movz x19, #1, lsl #0
252:
	sub x19, x19, #1
	mov v29.d[0], x30
	movz x1, #992, lsl #0
	movz x2, #992, lsl #0
	movz x3, #992, lsl #0
	bl {vg_brainpoolp256r1_mul_mod_p}
	umov x30, v29.d[0]
	cbnz x19, 252b
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1216
	add x22, x0, #992
	add x23, x0, #192
	bl {vg_brainpoolp256r1_prod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x8, [x0, #160]
	ldr x9, [x0, #168]
	ldr x10, [x0, #176]
	ldr x11, [x0, #184]
	ldr x2, [x0, #1216]
	subs x8, x8, x2
	ldr x2, [x0, #1224]
	sbcs x9, x9, x2
	ldr x2, [x0, #1232]
	sbcs x10, x10, x2
	ldr x2, [x0, #1240]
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
	str x8, [x0, #1248]
	str x9, [x0, #1256]
	str x10, [x0, #1264]
	str x11, [x0, #1272]
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1088]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1248]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1216]
	ldr x1, [x0, #1224]
	ldr x2, [x0, #1256]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1224]
	ldr x1, [x0, #1232]
	ldr x2, [x0, #1264]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1232]
	ldr x1, [x0, #1240]
	ldr x2, [x0, #1272]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1240]
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #1184
	add x22, x0, #1216
	add x23, x0, #1312
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #1376
	add x22, x0, #1184
	add x23, x0, #1184
	bl {vg_brainpoolp256r1_prod}
	movz x7, #0, lsl #0
	ldr x8, [x0, #1376]
	ldr x9, [x0, #1384]
	ldr x10, [x0, #1392]
	ldr x11, [x0, #1400]
	ldr x2, [x0, #1408]
	subs x8, x8, x2
	ldr x2, [x0, #1416]
	sbcs x9, x9, x2
	ldr x2, [x0, #1424]
	sbcs x10, x10, x2
	ldr x2, [x0, #1432]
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
	str x8, [x0, #1280]
	str x9, [x0, #1288]
	str x10, [x0, #1296]
	str x11, [x0, #1304]
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1280]
	ldr x2, [x0, #1288]
	orr x1, x1, x2
	ldr x2, [x0, #1296]
	orr x1, x1, x2
	ldr x2, [x0, #1304]
	orr x1, x1, x2
	movz x5, #1, lsl #0
	subs x16, x1, x5
	sbc x2, x7, x7
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1088]
	eor x2, x2, x1
	movz x1, #1, lsl #0
	and x2, x2, x1
	movz x7, #0, lsl #0
	sub x3, x7, x2
	movz x7, #0, lsl #0
	add x2, x3, #1
	sub x2, x7, x2
	ldr x1, [x0, #1472]
	and x1, x1, x2
	str x1, [x0, #1472]
	ldr x3, [x0, #1472]
	movz x1, #4, lsl #0
	and x1, x1, x3
	strb w1, [x20, #0]
	add x6, x20, #1
	ldr x1, [x0, #1120]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #24]
	ldr x1, [x0, #1128]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #16]
	ldr x1, [x0, #1136]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #8]
	ldr x1, [x0, #1144]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #0]
	ldr x1, [x0, #1216]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #56]
	ldr x1, [x0, #1224]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #48]
	ldr x1, [x0, #1232]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #40]
	ldr x1, [x0, #1240]
	and x1, x1, x3
	rev x1, x1
	str x1, [x6, #32]
	ldr x19, [x0, #0]
	ldr x20, [x0, #8]
	ldr x21, [x0, #16]
	ldr x22, [x0, #24]
	ldr x23, [x0, #32]
	ldr x24, [x0, #40]
	ldr x25, [x0, #48]
	ldr x30, [x0, #56]
	movz x1, #1, lsl #0
	and x0, x3, x1
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x4, #0, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movz x15, #0, lsl #0
	movz x16, #0, lsl #0
	movz x17, #0, lsl #0
	movi v16.2d, #0
	movi v17.2d, #0
	movi v27.2d, #0
	movi v29.2d, #0
	movi v30.2d, #0
	movi v31.2d, #0
	tst x1, x1
	add w0, w0, #0
	ret
	.p2align 6
