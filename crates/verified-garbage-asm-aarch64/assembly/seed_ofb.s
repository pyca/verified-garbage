// The functions of `src/seed_ofb.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_ofb:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #1456
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #1360]
	str x20, [x5, #1368]
	str x21, [x5, #1376]
	str x22, [x5, #1384]
	str x23, [x5, #1392]
	str x24, [x5, #1400]
	str x25, [x5, #1408]
	str x26, [x5, #1416]
	str x27, [x5, #1424]
	str x28, [x5, #1432]
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x0, #0]
	str x6, [x5, #1232]
	ldr x6, [x0, #8]
	str x6, [x5, #1240]
	ldr x6, [x0, #16]
	str x6, [x5, #1248]
	ldr x6, [x0, #24]
	str x6, [x5, #1256]
	ldr x6, [x0, #32]
	str x6, [x5, #1264]
	ldr x6, [x0, #40]
	str x6, [x5, #1272]
	ldr x6, [x0, #48]
	str x6, [x5, #1280]
	ldr x6, [x0, #56]
	str x6, [x5, #1288]
	ldr x6, [x0, #64]
	str x6, [x5, #1296]
	ldr x6, [x0, #72]
	str x6, [x5, #1304]
	ldr x6, [x0, #80]
	str x6, [x5, #1312]
	ldr x6, [x0, #88]
	str x6, [x5, #1320]
	ldr x6, [x0, #96]
	str x6, [x5, #1328]
	ldr x6, [x0, #104]
	str x6, [x5, #1336]
	ldr x6, [x0, #112]
	str x6, [x5, #1344]
	ldr x6, [x0, #120]
	str x6, [x5, #1352]
	ldr x6, [x25, #0]
	str x6, [x5, #976]
	ldr x6, [x25, #8]
	str x6, [x5, #984]
	cbz x24, 20f
21:
	add x21, x5, #1232
	movz x20, #8, lsl #0
	add x19, x30, #0
	bl {vg_seed_serial_crypt}
	add x30, x19, #0
	ldr x6, [x23, #0]
	ldr x7, [x5, #976]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x23, #8]
	ldr x7, [x5, #984]
	eor x6, x6, x7
	str x6, [x23, #8]
	add x23, x23, #16
	sub x24, x24, #1
	cbnz x24, 21b
20:
	ldr x6, [x5, #976]
	str x6, [x25, #0]
	ldr x6, [x5, #984]
	str x6, [x25, #8]
	ldr x19, [x5, #1360]
	ldr x20, [x5, #1368]
	ldr x21, [x5, #1376]
	ldr x22, [x5, #1384]
	ldr x23, [x5, #1392]
	ldr x24, [x5, #1400]
	ldr x25, [x5, #1408]
	ldr x26, [x5, #1416]
	ldr x27, [x5, #1424]
	ldr x28, [x5, #1432]
	add sp, sp, #1456
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1456
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #22, lsl #0
22:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 22b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #1456
	ldp x29, x30, [sp], #16
	ret
	.p2align 6

vg_seed_ofb_final:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #1456
	ldr xzr, [sp]
	add x4, sp, #0
	add x5, x4, #0
	str x19, [x5, #1360]
	str x20, [x5, #1368]
	str x21, [x5, #1376]
	str x22, [x5, #1384]
	str x23, [x5, #1392]
	str x24, [x5, #1400]
	str x25, [x5, #1408]
	str x26, [x5, #1416]
	str x27, [x5, #1424]
	str x28, [x5, #1432]
	add x25, x1, #0
	add x23, x2, #0
	add x24, x3, #0
	ldr x6, [x0, #0]
	str x6, [x5, #1232]
	ldr x6, [x0, #8]
	str x6, [x5, #1240]
	ldr x6, [x0, #16]
	str x6, [x5, #1248]
	ldr x6, [x0, #24]
	str x6, [x5, #1256]
	ldr x6, [x0, #32]
	str x6, [x5, #1264]
	ldr x6, [x0, #40]
	str x6, [x5, #1272]
	ldr x6, [x0, #48]
	str x6, [x5, #1280]
	ldr x6, [x0, #56]
	str x6, [x5, #1288]
	ldr x6, [x0, #64]
	str x6, [x5, #1296]
	ldr x6, [x0, #72]
	str x6, [x5, #1304]
	ldr x6, [x0, #80]
	str x6, [x5, #1312]
	ldr x6, [x0, #88]
	str x6, [x5, #1320]
	ldr x6, [x0, #96]
	str x6, [x5, #1328]
	ldr x6, [x0, #104]
	str x6, [x5, #1336]
	ldr x6, [x0, #112]
	str x6, [x5, #1344]
	ldr x6, [x0, #120]
	str x6, [x5, #1352]
	ldr x6, [x25, #0]
	str x6, [x5, #976]
	ldr x6, [x25, #8]
	str x6, [x5, #984]
	cbz x24, 20f
21:
	add x21, x5, #1232
	movz x20, #8, lsl #0
	add x19, x30, #0
	bl {vg_seed_serial_crypt}
	add x30, x19, #0
	lsr x8, x24, #4
	cbz x8, 22f
	ldr x6, [x23, #0]
	ldr x7, [x5, #976]
	eor x6, x6, x7
	str x6, [x23, #0]
	ldr x6, [x23, #8]
	ldr x7, [x5, #984]
	eor x6, x6, x7
	str x6, [x23, #8]
	add x23, x23, #16
	sub x24, x24, #16
	b 23f
22:
	add x9, x5, #976
24:
	ldrb w6, [x9, #0]
	ldrb w7, [x23, #0]
	eor x7, x7, x6
	strb w7, [x23, #0]
	add x9, x9, #1
	add x23, x23, #1
	sub x24, x24, #1
	cbnz x24, 24b
23:
	cbnz x24, 21b
20:
	ldr x6, [x5, #976]
	str x6, [x25, #0]
	ldr x6, [x5, #984]
	str x6, [x25, #8]
	ldr x19, [x5, #1360]
	ldr x20, [x5, #1368]
	ldr x21, [x5, #1376]
	ldr x22, [x5, #1384]
	ldr x23, [x5, #1392]
	ldr x24, [x5, #1400]
	ldr x25, [x5, #1408]
	ldr x26, [x5, #1416]
	ldr x27, [x5, #1424]
	ldr x28, [x5, #1432]
	add sp, sp, #1456
	add x9, x30, #0
	bl {vg_clear_regs}
	add x30, x9, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1456
	ldr xzr, [sp]
	movi v31.2d, #0
	add x9, sp, #0
	movz x10, #22, lsl #0
25:
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	str q31, [x9, #48]
	add x9, x9, #64
	sub x10, x10, #1
	cbnz x10, 25b
	str q31, [x9, #0]
	str q31, [x9, #16]
	str q31, [x9, #32]
	add sp, sp, #1456
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
