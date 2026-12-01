// The functions of `src/seed.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_expand_key:
	sub sp, sp, #976
	add x2, sp, #0
	add x5, x2, #0
	str x19, [x5, #896]
	str x20, [x5, #904]
	str x21, [x5, #912]
	str x22, [x5, #920]
	str x23, [x5, #928]
	str x24, [x5, #936]
	str x25, [x5, #944]
	str x26, [x5, #952]
	str x27, [x5, #960]
	str x28, [x5, #968]
	ldr w14, [x0, #0]
	rev w14, w14
	lsl x14, x14, #32
	ldr w3, [x0, #4]
	rev w3, w3
	orr x3, x3, x14
	ldr w14, [x0, #8]
	rev w14, w14
	lsl x14, x14, #32
	ldr w4, [x0, #12]
	rev w4, w4
	orr x4, x4, x14
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #31161, lsl #0
	movk w16, #40503, lsl #16
	sub w14, w14, w16
	str w14, [x5, #384]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #388]
	ror x3, x3, #8
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #62323, lsl #0
	movk w16, #15470, lsl #16
	sub w14, w14, w16
	str w14, [x5, #392]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #396]
	ror x4, x4, #56
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #59110, lsl #0
	movk w16, #30941, lsl #16
	sub w14, w14, w16
	str w14, [x5, #400]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #404]
	ror x3, x3, #8
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #52684, lsl #0
	movk w16, #61883, lsl #16
	sub w14, w14, w16
	str w14, [x5, #408]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #412]
	ror x4, x4, #56
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #39833, lsl #0
	movk w16, #58231, lsl #16
	sub w14, w14, w16
	str w14, [x5, #416]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #420]
	ror x3, x3, #8
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #14131, lsl #0
	movk w16, #50927, lsl #16
	sub w14, w14, w16
	str w14, [x5, #424]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #428]
	ror x4, x4, #56
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #28263, lsl #0
	movk w16, #36318, lsl #16
	sub w14, w14, w16
	str w14, [x5, #432]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #436]
	ror x3, x3, #8
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #56527, lsl #0
	movk w16, #7100, lsl #16
	sub w14, w14, w16
	str w14, [x5, #440]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #444]
	ror x4, x4, #56
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #47518, lsl #0
	movk w16, #14201, lsl #16
	sub w14, w14, w16
	str w14, [x5, #448]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #452]
	ror x3, x3, #8
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #29500, lsl #0
	movk w16, #28403, lsl #16
	sub w14, w14, w16
	str w14, [x5, #456]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #460]
	ror x4, x4, #56
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #59000, lsl #0
	movk w16, #56806, lsl #16
	sub w14, w14, w16
	str w14, [x5, #464]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #468]
	ror x3, x3, #8
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #52465, lsl #0
	movk w16, #48077, lsl #16
	sub w14, w14, w16
	str w14, [x5, #472]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #476]
	ror x4, x4, #56
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #39395, lsl #0
	movk w16, #30619, lsl #16
	sub w14, w14, w16
	str w14, [x5, #480]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #484]
	ror x3, x3, #8
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #13254, lsl #0
	movk w16, #61239, lsl #16
	sub w14, w14, w16
	str w14, [x5, #488]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #492]
	ror x4, x4, #56
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #26509, lsl #0
	movk w16, #56942, lsl #16
	sub w14, w14, w16
	str w14, [x5, #496]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #500]
	ror x3, x3, #8
	lsr x14, x3, #32
	lsr x15, x4, #32
	add w14, w14, w15
	movz w16, #53019, lsl #0
	movk w16, #48348, lsl #16
	sub w14, w14, w16
	str w14, [x5, #504]
	sub w14, w3, w4
	add w14, w14, w16
	str w14, [x5, #508]
	ror x4, x4, #56
	movz x3, #2, lsl #0
20:
	add x2, x30, #0
	bl {vg_seed_g16}
	add x30, x2, #0
	ldr w14, [x5, #384]
	str w14, [x1, #0]
	ldr w14, [x5, #388]
	str w14, [x1, #4]
	ldr w14, [x5, #392]
	str w14, [x1, #8]
	ldr w14, [x5, #396]
	str w14, [x1, #12]
	ldr w14, [x5, #400]
	str w14, [x1, #16]
	ldr w14, [x5, #404]
	str w14, [x1, #20]
	ldr w14, [x5, #408]
	str w14, [x1, #24]
	ldr w14, [x5, #412]
	str w14, [x1, #28]
	ldr w14, [x5, #416]
	str w14, [x1, #32]
	ldr w14, [x5, #420]
	str w14, [x1, #36]
	ldr w14, [x5, #424]
	str w14, [x1, #40]
	ldr w14, [x5, #428]
	str w14, [x1, #44]
	ldr w14, [x5, #432]
	str w14, [x1, #48]
	ldr w14, [x5, #436]
	str w14, [x1, #52]
	ldr w14, [x5, #440]
	str w14, [x1, #56]
	ldr w14, [x5, #444]
	str w14, [x1, #60]
	add x1, x1, #64
	sub x3, x3, #1
	cbnz x3, 21f
	b 22f
21:
	ldr w14, [x5, #448]
	str w14, [x5, #384]
	ldr w14, [x5, #452]
	str w14, [x5, #388]
	ldr w14, [x5, #456]
	str w14, [x5, #392]
	ldr w14, [x5, #460]
	str w14, [x5, #396]
	ldr w14, [x5, #464]
	str w14, [x5, #400]
	ldr w14, [x5, #468]
	str w14, [x5, #404]
	ldr w14, [x5, #472]
	str w14, [x5, #408]
	ldr w14, [x5, #476]
	str w14, [x5, #412]
	ldr w14, [x5, #480]
	str w14, [x5, #416]
	ldr w14, [x5, #484]
	str w14, [x5, #420]
	ldr w14, [x5, #488]
	str w14, [x5, #424]
	ldr w14, [x5, #492]
	str w14, [x5, #428]
	ldr w14, [x5, #496]
	str w14, [x5, #432]
	ldr w14, [x5, #500]
	str w14, [x5, #436]
	ldr w14, [x5, #504]
	str w14, [x5, #440]
	ldr w14, [x5, #508]
	str w14, [x5, #444]
22:
	cbnz x3, 20b
	ldr x19, [x5, #896]
	ldr x20, [x5, #904]
	ldr x21, [x5, #912]
	ldr x22, [x5, #920]
	ldr x23, [x5, #928]
	ldr x24, [x5, #936]
	ldr x25, [x5, #944]
	ldr x26, [x5, #952]
	ldr x27, [x5, #960]
	ldr x28, [x5, #968]
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	add sp, sp, #976
	movz x4, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x9, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	ret
	.p2align 6

vg_seed_ecb_encrypt:
	sub sp, sp, #1456
	add x3, sp, #0
	add x13, x2, #1
	lsr x13, x13, #3
	cbz x13, 20f
	movz x4, #0, lsl #0
	str x30, [sp, #-16]!
	bl {vg_seed_blocks}
	ldr x30, [sp], #16
	b 21f
20:
	add x5, x3, #0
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
	add x23, x1, #0
	add x24, x2, #0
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
	cbz x24, 22f
23:
	lsr x13, x24, #0
	cbnz x13, 24f
	add x16, x24, #0
	b 25f
24:
	movz x16, #1, lsl #0
25:
	add x14, x5, #0
	add x14, x14, #976
	add x15, x23, #0
	add x17, x16, #0
26:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 26b
	add x21, x5, #1232
	movz x20, #8, lsl #0
	add x19, x30, #0
	bl {vg_seed_serial_crypt}
	add x30, x19, #0
	lsr x13, x24, #0
	cbnz x13, 27f
	add x16, x24, #0
	b 28f
27:
	movz x16, #1, lsl #0
28:
	add x15, x5, #0
	add x15, x15, #976
	add x14, x23, #0
	add x17, x16, #0
29:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 29b
	add x23, x14, #0
	sub x24, x24, x16
	cbnz x24, 23b
22:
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
21:
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1024
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	add sp, sp, #1456
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v3.2d, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1472
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	add sp, sp, #1472
	ret
	.p2align 6

vg_seed_ecb_decrypt:
	sub sp, sp, #1456
	add x3, sp, #0
	add x13, x2, #1
	lsr x13, x13, #3
	cbz x13, 20f
	movz x4, #120, lsl #0
	str x30, [sp, #-16]!
	bl {vg_seed_blocks}
	ldr x30, [sp], #16
	b 21f
20:
	add x5, x3, #0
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
	add x23, x1, #0
	add x24, x2, #0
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
	cbz x24, 22f
23:
	lsr x13, x24, #0
	cbnz x13, 24f
	add x16, x24, #0
	b 25f
24:
	movz x16, #1, lsl #0
25:
	add x14, x5, #0
	add x14, x14, #976
	add x15, x23, #0
	add x17, x16, #0
26:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 26b
	add x21, x5, #1352
	movz x20, #0, lsl #0
	sub x20, x20, #8
	add x19, x30, #0
	bl {vg_seed_serial_crypt}
	add x30, x19, #0
	lsr x13, x24, #0
	cbnz x13, 27f
	add x16, x24, #0
	b 28f
27:
	movz x16, #1, lsl #0
28:
	add x15, x5, #0
	add x15, x15, #976
	add x14, x23, #0
	add x17, x16, #0
29:
	ldr x8, [x15, #0]
	str x8, [x14, #0]
	ldr x8, [x15, #8]
	str x8, [x14, #8]
	add x14, x14, #16
	add x15, x15, #16
	sub x17, x17, #1
	cbnz x17, 29b
	add x23, x14, #0
	sub x24, x24, x16
	cbnz x24, 23b
22:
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
21:
	movz x17, #0, lsl #0
	add x16, sp, #0
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #512
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	stp x17, x17, [x16, #432]
	stp x17, x17, [x16, #448]
	stp x17, x17, [x16, #464]
	stp x17, x17, [x16, #480]
	stp x17, x17, [x16, #496]
	add x16, sp, #1024
	stp x17, x17, [x16, #0]
	stp x17, x17, [x16, #16]
	stp x17, x17, [x16, #32]
	stp x17, x17, [x16, #48]
	stp x17, x17, [x16, #64]
	stp x17, x17, [x16, #80]
	stp x17, x17, [x16, #96]
	stp x17, x17, [x16, #112]
	stp x17, x17, [x16, #128]
	stp x17, x17, [x16, #144]
	stp x17, x17, [x16, #160]
	stp x17, x17, [x16, #176]
	stp x17, x17, [x16, #192]
	stp x17, x17, [x16, #208]
	stp x17, x17, [x16, #224]
	stp x17, x17, [x16, #240]
	stp x17, x17, [x16, #256]
	stp x17, x17, [x16, #272]
	stp x17, x17, [x16, #288]
	stp x17, x17, [x16, #304]
	stp x17, x17, [x16, #320]
	stp x17, x17, [x16, #336]
	stp x17, x17, [x16, #352]
	stp x17, x17, [x16, #368]
	stp x17, x17, [x16, #384]
	stp x17, x17, [x16, #400]
	stp x17, x17, [x16, #416]
	add sp, sp, #1456
	movz x1, #0, lsl #0
	movz x2, #0, lsl #0
	movz x3, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #0, lsl #0
	movz x8, #0, lsl #0
	movz x10, #0, lsl #0
	movz x11, #0, lsl #0
	movz x12, #0, lsl #0
	movz x13, #0, lsl #0
	movz x14, #0, lsl #0
	movi v0.2d, #0
	movi v1.2d, #0
	movi v3.2d, #0
	movz x0, #0, lsl #0
	sub sp, sp, #1472
	movi v31.2d, #0
	add x9, sp, #0
	str q31, [x9, #0]
	add sp, sp, #1472
	ret
	.p2align 6
