// The functions of `src/internal/vg_seed_blocks.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_blocks:
	add x5, x3, #0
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
	add x0, x0, x4
	lsr x14, x4, #6
	lsl x14, x14, #4
	movz x3, #8, lsl #0
	sub x3, x3, x14
	cbz x2, 20f
21:
	lsr x15, x2, #4
	cbnz x15, 22f
	add x15, x2, #0
	b 23f
22:
	movz x15, #16, lsl #0
23:
	add x16, x1, #0
	add x4, x5, #0
24:
	ldr w14, [x16, #0]
	rev w14, w14
	str w14, [x4, #640]
	ldr w14, [x16, #4]
	rev w14, w14
	str w14, [x4, #704]
	ldr w14, [x16, #8]
	rev w14, w14
	str w14, [x4, #768]
	ldr w14, [x16, #12]
	rev w14, w14
	str w14, [x4, #832]
	add x16, x16, #16
	add x4, x4, #4
	sub x15, x15, #1
	cbnz x15, 24b
	movz x4, #16, lsl #0
25:
	ldr w16, [x0, #0]
	ldr w17, [x0, #4]
	ldr w14, [x5, #768]
	eor w14, w14, w16
	str w14, [x5, #448]
	ldr w15, [x5, #832]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #384]
	ldr w14, [x5, #772]
	eor w14, w14, w16
	str w14, [x5, #452]
	ldr w15, [x5, #836]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #388]
	ldr w14, [x5, #776]
	eor w14, w14, w16
	str w14, [x5, #456]
	ldr w15, [x5, #840]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #392]
	ldr w14, [x5, #780]
	eor w14, w14, w16
	str w14, [x5, #460]
	ldr w15, [x5, #844]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #396]
	ldr w14, [x5, #784]
	eor w14, w14, w16
	str w14, [x5, #464]
	ldr w15, [x5, #848]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #400]
	ldr w14, [x5, #788]
	eor w14, w14, w16
	str w14, [x5, #468]
	ldr w15, [x5, #852]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #404]
	ldr w14, [x5, #792]
	eor w14, w14, w16
	str w14, [x5, #472]
	ldr w15, [x5, #856]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #408]
	ldr w14, [x5, #796]
	eor w14, w14, w16
	str w14, [x5, #476]
	ldr w15, [x5, #860]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #412]
	ldr w14, [x5, #800]
	eor w14, w14, w16
	str w14, [x5, #480]
	ldr w15, [x5, #864]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #416]
	ldr w14, [x5, #804]
	eor w14, w14, w16
	str w14, [x5, #484]
	ldr w15, [x5, #868]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #420]
	ldr w14, [x5, #808]
	eor w14, w14, w16
	str w14, [x5, #488]
	ldr w15, [x5, #872]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #424]
	ldr w14, [x5, #812]
	eor w14, w14, w16
	str w14, [x5, #492]
	ldr w15, [x5, #876]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #428]
	ldr w14, [x5, #816]
	eor w14, w14, w16
	str w14, [x5, #496]
	ldr w15, [x5, #880]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #432]
	ldr w14, [x5, #820]
	eor w14, w14, w16
	str w14, [x5, #500]
	ldr w15, [x5, #884]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #436]
	ldr w14, [x5, #824]
	eor w14, w14, w16
	str w14, [x5, #504]
	ldr w15, [x5, #888]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #440]
	ldr w14, [x5, #828]
	eor w14, w14, w16
	str w14, [x5, #508]
	ldr w15, [x5, #892]
	eor w14, w14, w15
	eor w14, w14, w17
	str w14, [x5, #444]
	ldr x6, [x5, #384]
	ldr x7, [x5, #392]
	ldr x8, [x5, #400]
	ldr x9, [x5, #408]
	ldr x10, [x5, #416]
	ldr x11, [x5, #424]
	ldr x12, [x5, #432]
	ldr x13, [x5, #440]
	movz x17, #21845, lsl #0
	movk x17, #21845, lsl #16
	movk x17, #21845, lsl #32
	movk x17, #21845, lsl #48
	movz x19, #13107, lsl #0
	movk x19, #13107, lsl #16
	movk x19, #13107, lsl #32
	movk x19, #13107, lsl #48
	movz x20, #3855, lsl #0
	movk x20, #3855, lsl #16
	movk x20, #3855, lsl #32
	movk x20, #3855, lsl #48
	eor x21, x10, x6, ror #4
	and x21, x21, x20
	eor x10, x10, x21
	eor x6, x6, x21, ror #60
	eor x21, x11, x7, ror #4
	and x21, x21, x20
	eor x11, x11, x21
	eor x7, x7, x21, ror #60
	eor x21, x12, x8, ror #4
	and x21, x21, x20
	eor x12, x12, x21
	eor x8, x8, x21, ror #60
	eor x21, x13, x9, ror #4
	and x21, x21, x20
	eor x13, x13, x21
	eor x9, x9, x21, ror #60
	eor x21, x8, x6, ror #2
	and x21, x21, x19
	eor x8, x8, x21
	eor x6, x6, x21, ror #62
	eor x21, x9, x7, ror #2
	and x21, x21, x19
	eor x9, x9, x21
	eor x7, x7, x21, ror #62
	eor x21, x12, x10, ror #2
	and x21, x21, x19
	eor x12, x12, x21
	eor x10, x10, x21, ror #62
	eor x21, x13, x11, ror #2
	and x21, x21, x19
	eor x13, x13, x21
	eor x11, x11, x21, ror #62
	eor x21, x7, x6, ror #1
	and x21, x21, x17
	eor x7, x7, x21
	eor x6, x6, x21, ror #63
	eor x21, x9, x8, ror #1
	and x21, x21, x17
	eor x9, x9, x21
	eor x8, x8, x21, ror #63
	eor x21, x11, x10, ror #1
	and x21, x21, x17
	eor x11, x11, x21
	eor x10, x10, x21, ror #63
	eor x21, x13, x12, ror #1
	and x21, x21, x17
	eor x13, x13, x21
	eor x12, x12, x21, ror #63
	add x14, x6, #0
	add x15, x7, #0
	add x16, x8, #0
	add x17, x9, #0
	add x19, x10, #0
	add x20, x11, #0
	add x23, x12, #0
	add x24, x13, #0
	add x6, x14, #0
	eor x6, x6, x15
	eor x6, x6, x17
	add x7, x16, #0
	eor x7, x7, x17
	eor x7, x7, x23
	eor x7, x7, x24
	add x8, x19, #0
	eor x8, x8, x20
	eor x8, x8, x24
	add x9, x15, #0
	eor x9, x9, x16
	eor x9, x9, x17
	eor x9, x9, x20
	add x10, x15, #0
	eor x10, x10, x16
	eor x10, x10, x19
	add x11, x17, #0
	eor x11, x11, x19
	add x12, x16, #0
	eor x12, x12, x17
	eor x12, x12, x19
	eor x12, x12, x20
	add x13, x19, #0
	eor x13, x13, x20
	eor x13, x13, x23
	movz x28, #0, lsl #0
	sub x28, x28, #1
	eor x8, x11, x8
	eor x14, x8, x7
	eor x15, x14, x12
	eor x6, x14, x6
	eor x9, x15, x9
	eor x9, x9, x13
	eor x16, x9, x8
	eor x17, x16, x6
	eor x11, x17, x11
	eor x19, x6, x13
	eor x20, x17, x10
	eor x21, x17, x15
	eor x22, x11, x13
	eor x23, x20, x22
	and x24, x20, x17
	eor x25, x16, x10
	eor x10, x9, x10
	eor x9, x20, x9
	and x26, x22, x15
	and x27, x25, x9
	eor x7, x25, x7
	eor x26, x27, x26
	str x17, [x5, #0]
	and x17, x23, x21
	eor x27, x27, x17
	eor x17, x21, x7
	str x20, [x5, #8]
	eor x20, x25, x11
	str x25, [x5, #16]
	and x25, x19, x7
	str x19, [x5, #24]
	and x19, x20, x17
	eor x25, x27, x25
	eor x27, x27, x19
	and x19, x6, x10
	str x7, [x5, #32]
	and x7, x13, x14
	eor x25, x25, x24
	eor x27, x27, x19
	eor x24, x24, x7
	eor x19, x26, x19
	eor x7, x22, x12
	eor x25, x25, x8
	eor x24, x24, x26
	and x26, x11, x12
	eor x24, x24, x7
	eor x19, x19, x26
	eor x26, x11, x14
	eor x19, x19, x26
	eor x27, x27, x16
	eor x16, x25, x27
	and x26, x24, x25
	eor x7, x27, x26
	eor x26, x19, x26
	and x26, x26, x16
	eor x24, x24, x19
	eor x26, x27, x26
	eor x25, x25, x26
	and x13, x26, x13
	eor x16, x7, x26
	and x27, x27, x16
	eor x25, x27, x25
	and x22, x25, x22
	eor x27, x7, x27
	and x7, x24, x7
	eor x19, x19, x7
	and x15, x25, x15
	and x27, x19, x27
	eor x27, x27, x24
	eor x24, x19, x27
	and x20, x24, x20
	eor x7, x19, x26
	and x10, x7, x10
	and x24, x24, x17
	and x23, x27, x23
	and x6, x7, x6
	eor x6, x6, x20
	and x21, x27, x21
	eor x27, x27, x25
	eor x7, x7, x27
	eor x20, x13, x20
	eor x25, x26, x25
	and x26, x26, x14
	eor x24, x24, x21
	eor x10, x24, x10
	and x9, x7, x9
	eor x24, x24, x9
	eor x24, x24, x26
	eor x15, x15, x26
	and x12, x25, x12
	and x25, x25, x11
	eor x24, x24, x12
	ldr x12, [x5, #16]
	and x7, x7, x12
	ldr x12, [x5, #32]
	and x12, x19, x12
	eor x7, x7, x23
	eor x21, x21, x12
	ldr x12, [x5, #8]
	and x12, x27, x12
	ldr x11, [x5, #24]
	and x19, x19, x11
	eor x12, x7, x12
	eor x21, x21, x15
	eor x20, x20, x12
	eor x12, x12, x19
	eor x12, x12, x28
	ldr x11, [x5, #0]
	and x27, x27, x11
	eor x8, x20, x25
	eor x24, x24, x27
	eor x6, x6, x7
	eor x6, x6, x21
	eor x6, x6, x28
	eor x11, x21, x12
	eor x9, x12, x9
	eor x9, x9, x28
	eor x15, x9, x15
	eor x9, x9, x8
	eor x19, x6, x19
	eor x19, x19, x28
	eor x19, x19, x22
	eor x9, x9, x10
	eor x9, x9, x28
	eor x15, x15, x27
	eor x19, x19, x23
	eor x10, x19, x13
	add x7, x12, #0
	str x9, [x5, #0]
	add x9, x24, #0
	ldr x12, [x5, #0]
	add x13, x15, #0
	add x14, x6, #0
	add x15, x7, #0
	add x16, x8, #0
	add x17, x9, #0
	add x19, x10, #0
	add x20, x11, #0
	add x23, x12, #0
	add x24, x13, #0
	movz x25, #255, lsl #0
	movk x25, #255, lsl #16
	movk x25, #255, lsl #32
	movk x25, #255, lsl #48
	movz x26, #65280, lsl #0
	movk x26, #65280, lsl #16
	movk x26, #65280, lsl #32
	movk x26, #65280, lsl #48
	and x6, x15, x26
	and x21, x16, x25
	eor x6, x6, x21
	and x21, x17, x26
	eor x6, x6, x21
	and x21, x19, x25
	eor x6, x6, x21
	and x21, x20, x25
	eor x6, x6, x21
	and x21, x23, x25
	eor x6, x6, x21
	and x7, x15, x26
	and x21, x16, x25
	eor x7, x7, x21
	eor x7, x7, x19
	and x21, x20, x26
	eor x7, x7, x21
	eor x7, x7, x23
	eor x7, x7, x24
	add x8, x14, #0
	and x21, x15, x25
	eor x8, x8, x21
	and x21, x16, x26
	eor x8, x8, x21
	and x21, x17, x26
	eor x8, x8, x21
	eor x8, x8, x19
	eor x8, x8, x23
	add x9, x14, #0
	and x21, x15, x26
	eor x9, x9, x21
	and x21, x16, x25
	eor x9, x9, x21
	and x21, x17, x26
	eor x9, x9, x21
	eor x9, x9, x19
	eor x9, x9, x20
	eor x9, x9, x23
	and x21, x24, x25
	eor x9, x9, x21
	and x10, x14, x25
	and x21, x16, x25
	eor x10, x10, x21
	eor x10, x10, x17
	and x21, x19, x25
	eor x10, x10, x21
	eor x10, x10, x23
	and x21, x24, x26
	eor x10, x10, x21
	and x11, x14, x25
	and x21, x15, x25
	eor x11, x11, x21
	eor x11, x11, x17
	and x21, x19, x26
	eor x11, x11, x21
	eor x11, x11, x20
	eor x11, x11, x23
	and x12, x14, x25
	and x21, x15, x26
	eor x12, x12, x21
	and x21, x16, x26
	eor x12, x12, x21
	and x21, x17, x26
	eor x12, x12, x21
	and x21, x19, x25
	eor x12, x12, x21
	and x21, x20, x25
	eor x12, x12, x21
	eor x12, x12, x23
	and x13, x15, x25
	eor x13, x13, x17
	and x21, x23, x25
	eor x13, x13, x21
	and x21, x24, x25
	eor x13, x13, x21
	movz x17, #21845, lsl #0
	movk x17, #21845, lsl #16
	movk x17, #21845, lsl #32
	movk x17, #21845, lsl #48
	movz x19, #13107, lsl #0
	movk x19, #13107, lsl #16
	movk x19, #13107, lsl #32
	movk x19, #13107, lsl #48
	movz x20, #3855, lsl #0
	movk x20, #3855, lsl #16
	movk x20, #3855, lsl #32
	movk x20, #3855, lsl #48
	eor x21, x10, x6, ror #4
	and x21, x21, x20
	eor x10, x10, x21
	eor x6, x6, x21, ror #60
	eor x21, x11, x7, ror #4
	and x21, x21, x20
	eor x11, x11, x21
	eor x7, x7, x21, ror #60
	eor x21, x12, x8, ror #4
	and x21, x21, x20
	eor x12, x12, x21
	eor x8, x8, x21, ror #60
	eor x21, x13, x9, ror #4
	and x21, x21, x20
	eor x13, x13, x21
	eor x9, x9, x21, ror #60
	eor x21, x8, x6, ror #2
	and x21, x21, x19
	eor x8, x8, x21
	eor x6, x6, x21, ror #62
	eor x21, x9, x7, ror #2
	and x21, x21, x19
	eor x9, x9, x21
	eor x7, x7, x21, ror #62
	eor x21, x12, x10, ror #2
	and x21, x21, x19
	eor x12, x12, x21
	eor x10, x10, x21, ror #62
	eor x21, x13, x11, ror #2
	and x21, x21, x19
	eor x13, x13, x21
	eor x11, x11, x21, ror #62
	eor x21, x7, x6, ror #1
	and x21, x21, x17
	eor x7, x7, x21
	eor x6, x6, x21, ror #63
	eor x21, x9, x8, ror #1
	and x21, x21, x17
	eor x9, x9, x21
	eor x8, x8, x21, ror #63
	eor x21, x11, x10, ror #1
	and x21, x21, x17
	eor x11, x11, x21
	eor x10, x10, x21, ror #63
	eor x21, x13, x12, ror #1
	and x21, x21, x17
	eor x13, x13, x21
	eor x12, x12, x21, ror #63
	movz x14, #53244, lsl #0
	movk x14, #53244, lsl #16
	movk x14, #53244, lsl #32
	movk x14, #53244, lsl #48
	movz x15, #16371, lsl #0
	movk x15, #243, lsl #16
	movk x15, #16371, lsl #32
	movk x15, #243, lsl #48
	movz x19, #0, lsl #0
	movk x19, #16128, lsl #16
	movk x19, #16128, lsl #48
	movz x16, #64719, lsl #0
	movk x16, #64719, lsl #32
	movz x23, #0, lsl #0
	movk x23, #64719, lsl #16
	movk x23, #64719, lsl #48
	movz x17, #63, lsl #0
	movk x17, #63, lsl #32
	movz x24, #62208, lsl #0
	movk x24, #62271, lsl #16
	movk x24, #62208, lsl #32
	movk x24, #62271, lsl #48
	movz x25, #59179, lsl #0
	movk x25, #59179, lsl #16
	movk x25, #59179, lsl #32
	movk x25, #59179, lsl #48
	and x22, x6, x14
	ror x21, x6, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x6, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x6, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x6, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x6, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x6, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #384]
	and x22, x7, x14
	ror x21, x7, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x7, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x7, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x7, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x7, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x7, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #392]
	and x22, x8, x14
	ror x21, x8, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x8, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x8, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x8, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x8, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x8, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #400]
	and x22, x9, x14
	ror x21, x9, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x9, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x9, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x9, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x9, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x9, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #408]
	and x22, x10, x14
	ror x21, x10, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x10, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x10, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x10, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x10, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x10, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #416]
	and x22, x11, x14
	ror x21, x11, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x11, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x11, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x11, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x11, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x11, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #424]
	and x22, x12, x14
	ror x21, x12, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x12, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x12, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x12, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x12, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x12, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #432]
	and x22, x13, x14
	ror x21, x13, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x13, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x13, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x13, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x13, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x13, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #440]
	ldr w14, [x5, #384]
	str w14, [x5, #512]
	ldr w15, [x5, #448]
	add w14, w14, w15
	str w14, [x5, #384]
	ldr w14, [x5, #388]
	str w14, [x5, #516]
	ldr w15, [x5, #452]
	add w14, w14, w15
	str w14, [x5, #388]
	ldr w14, [x5, #392]
	str w14, [x5, #520]
	ldr w15, [x5, #456]
	add w14, w14, w15
	str w14, [x5, #392]
	ldr w14, [x5, #396]
	str w14, [x5, #524]
	ldr w15, [x5, #460]
	add w14, w14, w15
	str w14, [x5, #396]
	ldr w14, [x5, #400]
	str w14, [x5, #528]
	ldr w15, [x5, #464]
	add w14, w14, w15
	str w14, [x5, #400]
	ldr w14, [x5, #404]
	str w14, [x5, #532]
	ldr w15, [x5, #468]
	add w14, w14, w15
	str w14, [x5, #404]
	ldr w14, [x5, #408]
	str w14, [x5, #536]
	ldr w15, [x5, #472]
	add w14, w14, w15
	str w14, [x5, #408]
	ldr w14, [x5, #412]
	str w14, [x5, #540]
	ldr w15, [x5, #476]
	add w14, w14, w15
	str w14, [x5, #412]
	ldr w14, [x5, #416]
	str w14, [x5, #544]
	ldr w15, [x5, #480]
	add w14, w14, w15
	str w14, [x5, #416]
	ldr w14, [x5, #420]
	str w14, [x5, #548]
	ldr w15, [x5, #484]
	add w14, w14, w15
	str w14, [x5, #420]
	ldr w14, [x5, #424]
	str w14, [x5, #552]
	ldr w15, [x5, #488]
	add w14, w14, w15
	str w14, [x5, #424]
	ldr w14, [x5, #428]
	str w14, [x5, #556]
	ldr w15, [x5, #492]
	add w14, w14, w15
	str w14, [x5, #428]
	ldr w14, [x5, #432]
	str w14, [x5, #560]
	ldr w15, [x5, #496]
	add w14, w14, w15
	str w14, [x5, #432]
	ldr w14, [x5, #436]
	str w14, [x5, #564]
	ldr w15, [x5, #500]
	add w14, w14, w15
	str w14, [x5, #436]
	ldr w14, [x5, #440]
	str w14, [x5, #568]
	ldr w15, [x5, #504]
	add w14, w14, w15
	str w14, [x5, #440]
	ldr w14, [x5, #444]
	str w14, [x5, #572]
	ldr w15, [x5, #508]
	add w14, w14, w15
	str w14, [x5, #444]
	ldr x6, [x5, #384]
	ldr x7, [x5, #392]
	ldr x8, [x5, #400]
	ldr x9, [x5, #408]
	ldr x10, [x5, #416]
	ldr x11, [x5, #424]
	ldr x12, [x5, #432]
	ldr x13, [x5, #440]
	movz x17, #21845, lsl #0
	movk x17, #21845, lsl #16
	movk x17, #21845, lsl #32
	movk x17, #21845, lsl #48
	movz x19, #13107, lsl #0
	movk x19, #13107, lsl #16
	movk x19, #13107, lsl #32
	movk x19, #13107, lsl #48
	movz x20, #3855, lsl #0
	movk x20, #3855, lsl #16
	movk x20, #3855, lsl #32
	movk x20, #3855, lsl #48
	eor x21, x10, x6, ror #4
	and x21, x21, x20
	eor x10, x10, x21
	eor x6, x6, x21, ror #60
	eor x21, x11, x7, ror #4
	and x21, x21, x20
	eor x11, x11, x21
	eor x7, x7, x21, ror #60
	eor x21, x12, x8, ror #4
	and x21, x21, x20
	eor x12, x12, x21
	eor x8, x8, x21, ror #60
	eor x21, x13, x9, ror #4
	and x21, x21, x20
	eor x13, x13, x21
	eor x9, x9, x21, ror #60
	eor x21, x8, x6, ror #2
	and x21, x21, x19
	eor x8, x8, x21
	eor x6, x6, x21, ror #62
	eor x21, x9, x7, ror #2
	and x21, x21, x19
	eor x9, x9, x21
	eor x7, x7, x21, ror #62
	eor x21, x12, x10, ror #2
	and x21, x21, x19
	eor x12, x12, x21
	eor x10, x10, x21, ror #62
	eor x21, x13, x11, ror #2
	and x21, x21, x19
	eor x13, x13, x21
	eor x11, x11, x21, ror #62
	eor x21, x7, x6, ror #1
	and x21, x21, x17
	eor x7, x7, x21
	eor x6, x6, x21, ror #63
	eor x21, x9, x8, ror #1
	and x21, x21, x17
	eor x9, x9, x21
	eor x8, x8, x21, ror #63
	eor x21, x11, x10, ror #1
	and x21, x21, x17
	eor x11, x11, x21
	eor x10, x10, x21, ror #63
	eor x21, x13, x12, ror #1
	and x21, x21, x17
	eor x13, x13, x21
	eor x12, x12, x21, ror #63
	add x14, x6, #0
	add x15, x7, #0
	add x16, x8, #0
	add x17, x9, #0
	add x19, x10, #0
	add x20, x11, #0
	add x23, x12, #0
	add x24, x13, #0
	add x6, x14, #0
	eor x6, x6, x15
	eor x6, x6, x17
	add x7, x16, #0
	eor x7, x7, x17
	eor x7, x7, x23
	eor x7, x7, x24
	add x8, x19, #0
	eor x8, x8, x20
	eor x8, x8, x24
	add x9, x15, #0
	eor x9, x9, x16
	eor x9, x9, x17
	eor x9, x9, x20
	add x10, x15, #0
	eor x10, x10, x16
	eor x10, x10, x19
	add x11, x17, #0
	eor x11, x11, x19
	add x12, x16, #0
	eor x12, x12, x17
	eor x12, x12, x19
	eor x12, x12, x20
	add x13, x19, #0
	eor x13, x13, x20
	eor x13, x13, x23
	movz x28, #0, lsl #0
	sub x28, x28, #1
	eor x8, x11, x8
	eor x14, x8, x7
	eor x15, x14, x12
	eor x6, x14, x6
	eor x9, x15, x9
	eor x9, x9, x13
	eor x16, x9, x8
	eor x17, x16, x6
	eor x11, x17, x11
	eor x19, x6, x13
	eor x20, x17, x10
	eor x21, x17, x15
	eor x22, x11, x13
	eor x23, x20, x22
	and x24, x20, x17
	eor x25, x16, x10
	eor x10, x9, x10
	eor x9, x20, x9
	and x26, x22, x15
	and x27, x25, x9
	eor x7, x25, x7
	eor x26, x27, x26
	str x17, [x5, #0]
	and x17, x23, x21
	eor x27, x27, x17
	eor x17, x21, x7
	str x20, [x5, #8]
	eor x20, x25, x11
	str x25, [x5, #16]
	and x25, x19, x7
	str x19, [x5, #24]
	and x19, x20, x17
	eor x25, x27, x25
	eor x27, x27, x19
	and x19, x6, x10
	str x7, [x5, #32]
	and x7, x13, x14
	eor x25, x25, x24
	eor x27, x27, x19
	eor x24, x24, x7
	eor x19, x26, x19
	eor x7, x22, x12
	eor x25, x25, x8
	eor x24, x24, x26
	and x26, x11, x12
	eor x24, x24, x7
	eor x19, x19, x26
	eor x26, x11, x14
	eor x19, x19, x26
	eor x27, x27, x16
	eor x16, x25, x27
	and x26, x24, x25
	eor x7, x27, x26
	eor x26, x19, x26
	and x26, x26, x16
	eor x24, x24, x19
	eor x26, x27, x26
	eor x25, x25, x26
	and x13, x26, x13
	eor x16, x7, x26
	and x27, x27, x16
	eor x25, x27, x25
	and x22, x25, x22
	eor x27, x7, x27
	and x7, x24, x7
	eor x19, x19, x7
	and x15, x25, x15
	and x27, x19, x27
	eor x27, x27, x24
	eor x24, x19, x27
	and x20, x24, x20
	eor x7, x19, x26
	and x10, x7, x10
	and x24, x24, x17
	and x23, x27, x23
	and x6, x7, x6
	eor x6, x6, x20
	and x21, x27, x21
	eor x27, x27, x25
	eor x7, x7, x27
	eor x20, x13, x20
	eor x25, x26, x25
	and x26, x26, x14
	eor x24, x24, x21
	eor x10, x24, x10
	and x9, x7, x9
	eor x24, x24, x9
	eor x24, x24, x26
	eor x15, x15, x26
	and x12, x25, x12
	and x25, x25, x11
	eor x24, x24, x12
	ldr x12, [x5, #16]
	and x7, x7, x12
	ldr x12, [x5, #32]
	and x12, x19, x12
	eor x7, x7, x23
	eor x21, x21, x12
	ldr x12, [x5, #8]
	and x12, x27, x12
	ldr x11, [x5, #24]
	and x19, x19, x11
	eor x12, x7, x12
	eor x21, x21, x15
	eor x20, x20, x12
	eor x12, x12, x19
	eor x12, x12, x28
	ldr x11, [x5, #0]
	and x27, x27, x11
	eor x8, x20, x25
	eor x24, x24, x27
	eor x6, x6, x7
	eor x6, x6, x21
	eor x6, x6, x28
	eor x11, x21, x12
	eor x9, x12, x9
	eor x9, x9, x28
	eor x15, x9, x15
	eor x9, x9, x8
	eor x19, x6, x19
	eor x19, x19, x28
	eor x19, x19, x22
	eor x9, x9, x10
	eor x9, x9, x28
	eor x15, x15, x27
	eor x19, x19, x23
	eor x10, x19, x13
	add x7, x12, #0
	str x9, [x5, #0]
	add x9, x24, #0
	ldr x12, [x5, #0]
	add x13, x15, #0
	add x14, x6, #0
	add x15, x7, #0
	add x16, x8, #0
	add x17, x9, #0
	add x19, x10, #0
	add x20, x11, #0
	add x23, x12, #0
	add x24, x13, #0
	movz x25, #255, lsl #0
	movk x25, #255, lsl #16
	movk x25, #255, lsl #32
	movk x25, #255, lsl #48
	movz x26, #65280, lsl #0
	movk x26, #65280, lsl #16
	movk x26, #65280, lsl #32
	movk x26, #65280, lsl #48
	and x6, x15, x26
	and x21, x16, x25
	eor x6, x6, x21
	and x21, x17, x26
	eor x6, x6, x21
	and x21, x19, x25
	eor x6, x6, x21
	and x21, x20, x25
	eor x6, x6, x21
	and x21, x23, x25
	eor x6, x6, x21
	and x7, x15, x26
	and x21, x16, x25
	eor x7, x7, x21
	eor x7, x7, x19
	and x21, x20, x26
	eor x7, x7, x21
	eor x7, x7, x23
	eor x7, x7, x24
	add x8, x14, #0
	and x21, x15, x25
	eor x8, x8, x21
	and x21, x16, x26
	eor x8, x8, x21
	and x21, x17, x26
	eor x8, x8, x21
	eor x8, x8, x19
	eor x8, x8, x23
	add x9, x14, #0
	and x21, x15, x26
	eor x9, x9, x21
	and x21, x16, x25
	eor x9, x9, x21
	and x21, x17, x26
	eor x9, x9, x21
	eor x9, x9, x19
	eor x9, x9, x20
	eor x9, x9, x23
	and x21, x24, x25
	eor x9, x9, x21
	and x10, x14, x25
	and x21, x16, x25
	eor x10, x10, x21
	eor x10, x10, x17
	and x21, x19, x25
	eor x10, x10, x21
	eor x10, x10, x23
	and x21, x24, x26
	eor x10, x10, x21
	and x11, x14, x25
	and x21, x15, x25
	eor x11, x11, x21
	eor x11, x11, x17
	and x21, x19, x26
	eor x11, x11, x21
	eor x11, x11, x20
	eor x11, x11, x23
	and x12, x14, x25
	and x21, x15, x26
	eor x12, x12, x21
	and x21, x16, x26
	eor x12, x12, x21
	and x21, x17, x26
	eor x12, x12, x21
	and x21, x19, x25
	eor x12, x12, x21
	and x21, x20, x25
	eor x12, x12, x21
	eor x12, x12, x23
	and x13, x15, x25
	eor x13, x13, x17
	and x21, x23, x25
	eor x13, x13, x21
	and x21, x24, x25
	eor x13, x13, x21
	movz x17, #21845, lsl #0
	movk x17, #21845, lsl #16
	movk x17, #21845, lsl #32
	movk x17, #21845, lsl #48
	movz x19, #13107, lsl #0
	movk x19, #13107, lsl #16
	movk x19, #13107, lsl #32
	movk x19, #13107, lsl #48
	movz x20, #3855, lsl #0
	movk x20, #3855, lsl #16
	movk x20, #3855, lsl #32
	movk x20, #3855, lsl #48
	eor x21, x10, x6, ror #4
	and x21, x21, x20
	eor x10, x10, x21
	eor x6, x6, x21, ror #60
	eor x21, x11, x7, ror #4
	and x21, x21, x20
	eor x11, x11, x21
	eor x7, x7, x21, ror #60
	eor x21, x12, x8, ror #4
	and x21, x21, x20
	eor x12, x12, x21
	eor x8, x8, x21, ror #60
	eor x21, x13, x9, ror #4
	and x21, x21, x20
	eor x13, x13, x21
	eor x9, x9, x21, ror #60
	eor x21, x8, x6, ror #2
	and x21, x21, x19
	eor x8, x8, x21
	eor x6, x6, x21, ror #62
	eor x21, x9, x7, ror #2
	and x21, x21, x19
	eor x9, x9, x21
	eor x7, x7, x21, ror #62
	eor x21, x12, x10, ror #2
	and x21, x21, x19
	eor x12, x12, x21
	eor x10, x10, x21, ror #62
	eor x21, x13, x11, ror #2
	and x21, x21, x19
	eor x13, x13, x21
	eor x11, x11, x21, ror #62
	eor x21, x7, x6, ror #1
	and x21, x21, x17
	eor x7, x7, x21
	eor x6, x6, x21, ror #63
	eor x21, x9, x8, ror #1
	and x21, x21, x17
	eor x9, x9, x21
	eor x8, x8, x21, ror #63
	eor x21, x11, x10, ror #1
	and x21, x21, x17
	eor x11, x11, x21
	eor x10, x10, x21, ror #63
	eor x21, x13, x12, ror #1
	and x21, x21, x17
	eor x13, x13, x21
	eor x12, x12, x21, ror #63
	movz x14, #53244, lsl #0
	movk x14, #53244, lsl #16
	movk x14, #53244, lsl #32
	movk x14, #53244, lsl #48
	movz x15, #16371, lsl #0
	movk x15, #243, lsl #16
	movk x15, #16371, lsl #32
	movk x15, #243, lsl #48
	movz x19, #0, lsl #0
	movk x19, #16128, lsl #16
	movk x19, #16128, lsl #48
	movz x16, #64719, lsl #0
	movk x16, #64719, lsl #32
	movz x23, #0, lsl #0
	movk x23, #64719, lsl #16
	movk x23, #64719, lsl #48
	movz x17, #63, lsl #0
	movk x17, #63, lsl #32
	movz x24, #62208, lsl #0
	movk x24, #62271, lsl #16
	movk x24, #62208, lsl #32
	movk x24, #62271, lsl #48
	movz x25, #59179, lsl #0
	movk x25, #59179, lsl #16
	movk x25, #59179, lsl #32
	movk x25, #59179, lsl #48
	and x22, x6, x14
	ror x21, x6, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x6, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x6, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x6, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x6, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x6, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #384]
	and x22, x7, x14
	ror x21, x7, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x7, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x7, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x7, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x7, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x7, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #392]
	and x22, x8, x14
	ror x21, x8, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x8, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x8, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x8, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x8, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x8, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #400]
	and x22, x9, x14
	ror x21, x9, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x9, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x9, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x9, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x9, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x9, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #408]
	and x22, x10, x14
	ror x21, x10, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x10, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x10, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x10, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x10, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x10, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #416]
	and x22, x11, x14
	ror x21, x11, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x11, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x11, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x11, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x11, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x11, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #424]
	and x22, x12, x14
	ror x21, x12, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x12, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x12, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x12, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x12, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x12, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #432]
	and x22, x13, x14
	ror x21, x13, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x13, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x13, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x13, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x13, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x13, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #440]
	ldr w14, [x5, #384]
	str w14, [x5, #576]
	ldr w15, [x5, #512]
	add w14, w14, w15
	str w14, [x5, #384]
	ldr w14, [x5, #388]
	str w14, [x5, #580]
	ldr w15, [x5, #516]
	add w14, w14, w15
	str w14, [x5, #388]
	ldr w14, [x5, #392]
	str w14, [x5, #584]
	ldr w15, [x5, #520]
	add w14, w14, w15
	str w14, [x5, #392]
	ldr w14, [x5, #396]
	str w14, [x5, #588]
	ldr w15, [x5, #524]
	add w14, w14, w15
	str w14, [x5, #396]
	ldr w14, [x5, #400]
	str w14, [x5, #592]
	ldr w15, [x5, #528]
	add w14, w14, w15
	str w14, [x5, #400]
	ldr w14, [x5, #404]
	str w14, [x5, #596]
	ldr w15, [x5, #532]
	add w14, w14, w15
	str w14, [x5, #404]
	ldr w14, [x5, #408]
	str w14, [x5, #600]
	ldr w15, [x5, #536]
	add w14, w14, w15
	str w14, [x5, #408]
	ldr w14, [x5, #412]
	str w14, [x5, #604]
	ldr w15, [x5, #540]
	add w14, w14, w15
	str w14, [x5, #412]
	ldr w14, [x5, #416]
	str w14, [x5, #608]
	ldr w15, [x5, #544]
	add w14, w14, w15
	str w14, [x5, #416]
	ldr w14, [x5, #420]
	str w14, [x5, #612]
	ldr w15, [x5, #548]
	add w14, w14, w15
	str w14, [x5, #420]
	ldr w14, [x5, #424]
	str w14, [x5, #616]
	ldr w15, [x5, #552]
	add w14, w14, w15
	str w14, [x5, #424]
	ldr w14, [x5, #428]
	str w14, [x5, #620]
	ldr w15, [x5, #556]
	add w14, w14, w15
	str w14, [x5, #428]
	ldr w14, [x5, #432]
	str w14, [x5, #624]
	ldr w15, [x5, #560]
	add w14, w14, w15
	str w14, [x5, #432]
	ldr w14, [x5, #436]
	str w14, [x5, #628]
	ldr w15, [x5, #564]
	add w14, w14, w15
	str w14, [x5, #436]
	ldr w14, [x5, #440]
	str w14, [x5, #632]
	ldr w15, [x5, #568]
	add w14, w14, w15
	str w14, [x5, #440]
	ldr w14, [x5, #444]
	str w14, [x5, #636]
	ldr w15, [x5, #572]
	add w14, w14, w15
	str w14, [x5, #444]
	ldr x6, [x5, #384]
	ldr x7, [x5, #392]
	ldr x8, [x5, #400]
	ldr x9, [x5, #408]
	ldr x10, [x5, #416]
	ldr x11, [x5, #424]
	ldr x12, [x5, #432]
	ldr x13, [x5, #440]
	movz x17, #21845, lsl #0
	movk x17, #21845, lsl #16
	movk x17, #21845, lsl #32
	movk x17, #21845, lsl #48
	movz x19, #13107, lsl #0
	movk x19, #13107, lsl #16
	movk x19, #13107, lsl #32
	movk x19, #13107, lsl #48
	movz x20, #3855, lsl #0
	movk x20, #3855, lsl #16
	movk x20, #3855, lsl #32
	movk x20, #3855, lsl #48
	eor x21, x10, x6, ror #4
	and x21, x21, x20
	eor x10, x10, x21
	eor x6, x6, x21, ror #60
	eor x21, x11, x7, ror #4
	and x21, x21, x20
	eor x11, x11, x21
	eor x7, x7, x21, ror #60
	eor x21, x12, x8, ror #4
	and x21, x21, x20
	eor x12, x12, x21
	eor x8, x8, x21, ror #60
	eor x21, x13, x9, ror #4
	and x21, x21, x20
	eor x13, x13, x21
	eor x9, x9, x21, ror #60
	eor x21, x8, x6, ror #2
	and x21, x21, x19
	eor x8, x8, x21
	eor x6, x6, x21, ror #62
	eor x21, x9, x7, ror #2
	and x21, x21, x19
	eor x9, x9, x21
	eor x7, x7, x21, ror #62
	eor x21, x12, x10, ror #2
	and x21, x21, x19
	eor x12, x12, x21
	eor x10, x10, x21, ror #62
	eor x21, x13, x11, ror #2
	and x21, x21, x19
	eor x13, x13, x21
	eor x11, x11, x21, ror #62
	eor x21, x7, x6, ror #1
	and x21, x21, x17
	eor x7, x7, x21
	eor x6, x6, x21, ror #63
	eor x21, x9, x8, ror #1
	and x21, x21, x17
	eor x9, x9, x21
	eor x8, x8, x21, ror #63
	eor x21, x11, x10, ror #1
	and x21, x21, x17
	eor x11, x11, x21
	eor x10, x10, x21, ror #63
	eor x21, x13, x12, ror #1
	and x21, x21, x17
	eor x13, x13, x21
	eor x12, x12, x21, ror #63
	add x14, x6, #0
	add x15, x7, #0
	add x16, x8, #0
	add x17, x9, #0
	add x19, x10, #0
	add x20, x11, #0
	add x23, x12, #0
	add x24, x13, #0
	add x6, x14, #0
	eor x6, x6, x15
	eor x6, x6, x17
	add x7, x16, #0
	eor x7, x7, x17
	eor x7, x7, x23
	eor x7, x7, x24
	add x8, x19, #0
	eor x8, x8, x20
	eor x8, x8, x24
	add x9, x15, #0
	eor x9, x9, x16
	eor x9, x9, x17
	eor x9, x9, x20
	add x10, x15, #0
	eor x10, x10, x16
	eor x10, x10, x19
	add x11, x17, #0
	eor x11, x11, x19
	add x12, x16, #0
	eor x12, x12, x17
	eor x12, x12, x19
	eor x12, x12, x20
	add x13, x19, #0
	eor x13, x13, x20
	eor x13, x13, x23
	movz x28, #0, lsl #0
	sub x28, x28, #1
	eor x8, x11, x8
	eor x14, x8, x7
	eor x15, x14, x12
	eor x6, x14, x6
	eor x9, x15, x9
	eor x9, x9, x13
	eor x16, x9, x8
	eor x17, x16, x6
	eor x11, x17, x11
	eor x19, x6, x13
	eor x20, x17, x10
	eor x21, x17, x15
	eor x22, x11, x13
	eor x23, x20, x22
	and x24, x20, x17
	eor x25, x16, x10
	eor x10, x9, x10
	eor x9, x20, x9
	and x26, x22, x15
	and x27, x25, x9
	eor x7, x25, x7
	eor x26, x27, x26
	str x17, [x5, #0]
	and x17, x23, x21
	eor x27, x27, x17
	eor x17, x21, x7
	str x20, [x5, #8]
	eor x20, x25, x11
	str x25, [x5, #16]
	and x25, x19, x7
	str x19, [x5, #24]
	and x19, x20, x17
	eor x25, x27, x25
	eor x27, x27, x19
	and x19, x6, x10
	str x7, [x5, #32]
	and x7, x13, x14
	eor x25, x25, x24
	eor x27, x27, x19
	eor x24, x24, x7
	eor x19, x26, x19
	eor x7, x22, x12
	eor x25, x25, x8
	eor x24, x24, x26
	and x26, x11, x12
	eor x24, x24, x7
	eor x19, x19, x26
	eor x26, x11, x14
	eor x19, x19, x26
	eor x27, x27, x16
	eor x16, x25, x27
	and x26, x24, x25
	eor x7, x27, x26
	eor x26, x19, x26
	and x26, x26, x16
	eor x24, x24, x19
	eor x26, x27, x26
	eor x25, x25, x26
	and x13, x26, x13
	eor x16, x7, x26
	and x27, x27, x16
	eor x25, x27, x25
	and x22, x25, x22
	eor x27, x7, x27
	and x7, x24, x7
	eor x19, x19, x7
	and x15, x25, x15
	and x27, x19, x27
	eor x27, x27, x24
	eor x24, x19, x27
	and x20, x24, x20
	eor x7, x19, x26
	and x10, x7, x10
	and x24, x24, x17
	and x23, x27, x23
	and x6, x7, x6
	eor x6, x6, x20
	and x21, x27, x21
	eor x27, x27, x25
	eor x7, x7, x27
	eor x20, x13, x20
	eor x25, x26, x25
	and x26, x26, x14
	eor x24, x24, x21
	eor x10, x24, x10
	and x9, x7, x9
	eor x24, x24, x9
	eor x24, x24, x26
	eor x15, x15, x26
	and x12, x25, x12
	and x25, x25, x11
	eor x24, x24, x12
	ldr x12, [x5, #16]
	and x7, x7, x12
	ldr x12, [x5, #32]
	and x12, x19, x12
	eor x7, x7, x23
	eor x21, x21, x12
	ldr x12, [x5, #8]
	and x12, x27, x12
	ldr x11, [x5, #24]
	and x19, x19, x11
	eor x12, x7, x12
	eor x21, x21, x15
	eor x20, x20, x12
	eor x12, x12, x19
	eor x12, x12, x28
	ldr x11, [x5, #0]
	and x27, x27, x11
	eor x8, x20, x25
	eor x24, x24, x27
	eor x6, x6, x7
	eor x6, x6, x21
	eor x6, x6, x28
	eor x11, x21, x12
	eor x9, x12, x9
	eor x9, x9, x28
	eor x15, x9, x15
	eor x9, x9, x8
	eor x19, x6, x19
	eor x19, x19, x28
	eor x19, x19, x22
	eor x9, x9, x10
	eor x9, x9, x28
	eor x15, x15, x27
	eor x19, x19, x23
	eor x10, x19, x13
	add x7, x12, #0
	str x9, [x5, #0]
	add x9, x24, #0
	ldr x12, [x5, #0]
	add x13, x15, #0
	add x14, x6, #0
	add x15, x7, #0
	add x16, x8, #0
	add x17, x9, #0
	add x19, x10, #0
	add x20, x11, #0
	add x23, x12, #0
	add x24, x13, #0
	movz x25, #255, lsl #0
	movk x25, #255, lsl #16
	movk x25, #255, lsl #32
	movk x25, #255, lsl #48
	movz x26, #65280, lsl #0
	movk x26, #65280, lsl #16
	movk x26, #65280, lsl #32
	movk x26, #65280, lsl #48
	and x6, x15, x26
	and x21, x16, x25
	eor x6, x6, x21
	and x21, x17, x26
	eor x6, x6, x21
	and x21, x19, x25
	eor x6, x6, x21
	and x21, x20, x25
	eor x6, x6, x21
	and x21, x23, x25
	eor x6, x6, x21
	and x7, x15, x26
	and x21, x16, x25
	eor x7, x7, x21
	eor x7, x7, x19
	and x21, x20, x26
	eor x7, x7, x21
	eor x7, x7, x23
	eor x7, x7, x24
	add x8, x14, #0
	and x21, x15, x25
	eor x8, x8, x21
	and x21, x16, x26
	eor x8, x8, x21
	and x21, x17, x26
	eor x8, x8, x21
	eor x8, x8, x19
	eor x8, x8, x23
	add x9, x14, #0
	and x21, x15, x26
	eor x9, x9, x21
	and x21, x16, x25
	eor x9, x9, x21
	and x21, x17, x26
	eor x9, x9, x21
	eor x9, x9, x19
	eor x9, x9, x20
	eor x9, x9, x23
	and x21, x24, x25
	eor x9, x9, x21
	and x10, x14, x25
	and x21, x16, x25
	eor x10, x10, x21
	eor x10, x10, x17
	and x21, x19, x25
	eor x10, x10, x21
	eor x10, x10, x23
	and x21, x24, x26
	eor x10, x10, x21
	and x11, x14, x25
	and x21, x15, x25
	eor x11, x11, x21
	eor x11, x11, x17
	and x21, x19, x26
	eor x11, x11, x21
	eor x11, x11, x20
	eor x11, x11, x23
	and x12, x14, x25
	and x21, x15, x26
	eor x12, x12, x21
	and x21, x16, x26
	eor x12, x12, x21
	and x21, x17, x26
	eor x12, x12, x21
	and x21, x19, x25
	eor x12, x12, x21
	and x21, x20, x25
	eor x12, x12, x21
	eor x12, x12, x23
	and x13, x15, x25
	eor x13, x13, x17
	and x21, x23, x25
	eor x13, x13, x21
	and x21, x24, x25
	eor x13, x13, x21
	movz x17, #21845, lsl #0
	movk x17, #21845, lsl #16
	movk x17, #21845, lsl #32
	movk x17, #21845, lsl #48
	movz x19, #13107, lsl #0
	movk x19, #13107, lsl #16
	movk x19, #13107, lsl #32
	movk x19, #13107, lsl #48
	movz x20, #3855, lsl #0
	movk x20, #3855, lsl #16
	movk x20, #3855, lsl #32
	movk x20, #3855, lsl #48
	eor x21, x10, x6, ror #4
	and x21, x21, x20
	eor x10, x10, x21
	eor x6, x6, x21, ror #60
	eor x21, x11, x7, ror #4
	and x21, x21, x20
	eor x11, x11, x21
	eor x7, x7, x21, ror #60
	eor x21, x12, x8, ror #4
	and x21, x21, x20
	eor x12, x12, x21
	eor x8, x8, x21, ror #60
	eor x21, x13, x9, ror #4
	and x21, x21, x20
	eor x13, x13, x21
	eor x9, x9, x21, ror #60
	eor x21, x8, x6, ror #2
	and x21, x21, x19
	eor x8, x8, x21
	eor x6, x6, x21, ror #62
	eor x21, x9, x7, ror #2
	and x21, x21, x19
	eor x9, x9, x21
	eor x7, x7, x21, ror #62
	eor x21, x12, x10, ror #2
	and x21, x21, x19
	eor x12, x12, x21
	eor x10, x10, x21, ror #62
	eor x21, x13, x11, ror #2
	and x21, x21, x19
	eor x13, x13, x21
	eor x11, x11, x21, ror #62
	eor x21, x7, x6, ror #1
	and x21, x21, x17
	eor x7, x7, x21
	eor x6, x6, x21, ror #63
	eor x21, x9, x8, ror #1
	and x21, x21, x17
	eor x9, x9, x21
	eor x8, x8, x21, ror #63
	eor x21, x11, x10, ror #1
	and x21, x21, x17
	eor x11, x11, x21
	eor x10, x10, x21, ror #63
	eor x21, x13, x12, ror #1
	and x21, x21, x17
	eor x13, x13, x21
	eor x12, x12, x21, ror #63
	movz x14, #53244, lsl #0
	movk x14, #53244, lsl #16
	movk x14, #53244, lsl #32
	movk x14, #53244, lsl #48
	movz x15, #16371, lsl #0
	movk x15, #243, lsl #16
	movk x15, #16371, lsl #32
	movk x15, #243, lsl #48
	movz x19, #0, lsl #0
	movk x19, #16128, lsl #16
	movk x19, #16128, lsl #48
	movz x16, #64719, lsl #0
	movk x16, #64719, lsl #32
	movz x23, #0, lsl #0
	movk x23, #64719, lsl #16
	movk x23, #64719, lsl #48
	movz x17, #63, lsl #0
	movk x17, #63, lsl #32
	movz x24, #62208, lsl #0
	movk x24, #62271, lsl #16
	movk x24, #62208, lsl #32
	movk x24, #62271, lsl #48
	movz x25, #59179, lsl #0
	movk x25, #59179, lsl #16
	movk x25, #59179, lsl #32
	movk x25, #59179, lsl #48
	and x22, x6, x14
	ror x21, x6, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x6, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x6, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x6, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x6, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x6, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #384]
	and x22, x7, x14
	ror x21, x7, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x7, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x7, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x7, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x7, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x7, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #392]
	and x22, x8, x14
	ror x21, x8, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x8, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x8, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x8, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x8, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x8, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #400]
	and x22, x9, x14
	ror x21, x9, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x9, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x9, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x9, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x9, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x9, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #408]
	and x22, x10, x14
	ror x21, x10, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x10, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x10, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x10, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x10, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x10, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #416]
	and x22, x11, x14
	ror x21, x11, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x11, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x11, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x11, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x11, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x11, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #424]
	and x22, x12, x14
	ror x21, x12, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x12, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x12, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x12, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x12, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x12, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #432]
	and x22, x13, x14
	ror x21, x13, #8
	and x21, x21, x15
	eor x22, x22, x21
	ror x21, x13, #40
	and x21, x21, x19
	eor x22, x22, x21
	ror x21, x13, #16
	and x21, x21, x16
	eor x22, x22, x21
	ror x21, x13, #48
	and x21, x21, x23
	eor x22, x22, x21
	ror x21, x13, #24
	and x21, x21, x17
	eor x22, x22, x21
	ror x21, x13, #56
	and x21, x21, x24
	eor x22, x22, x21
	eor x22, x22, x25
	str x22, [x5, #440]
	ldr w14, [x5, #384]
	ldr w15, [x5, #704]
	eor w15, w15, w14
	str w15, [x5, #704]
	ldr w15, [x5, #576]
	add w14, w14, w15
	ldr w15, [x5, #640]
	eor w14, w14, w15
	str w14, [x5, #640]
	ldr w14, [x5, #388]
	ldr w15, [x5, #708]
	eor w15, w15, w14
	str w15, [x5, #708]
	ldr w15, [x5, #580]
	add w14, w14, w15
	ldr w15, [x5, #644]
	eor w14, w14, w15
	str w14, [x5, #644]
	ldr w14, [x5, #392]
	ldr w15, [x5, #712]
	eor w15, w15, w14
	str w15, [x5, #712]
	ldr w15, [x5, #584]
	add w14, w14, w15
	ldr w15, [x5, #648]
	eor w14, w14, w15
	str w14, [x5, #648]
	ldr w14, [x5, #396]
	ldr w15, [x5, #716]
	eor w15, w15, w14
	str w15, [x5, #716]
	ldr w15, [x5, #588]
	add w14, w14, w15
	ldr w15, [x5, #652]
	eor w14, w14, w15
	str w14, [x5, #652]
	ldr w14, [x5, #400]
	ldr w15, [x5, #720]
	eor w15, w15, w14
	str w15, [x5, #720]
	ldr w15, [x5, #592]
	add w14, w14, w15
	ldr w15, [x5, #656]
	eor w14, w14, w15
	str w14, [x5, #656]
	ldr w14, [x5, #404]
	ldr w15, [x5, #724]
	eor w15, w15, w14
	str w15, [x5, #724]
	ldr w15, [x5, #596]
	add w14, w14, w15
	ldr w15, [x5, #660]
	eor w14, w14, w15
	str w14, [x5, #660]
	ldr w14, [x5, #408]
	ldr w15, [x5, #728]
	eor w15, w15, w14
	str w15, [x5, #728]
	ldr w15, [x5, #600]
	add w14, w14, w15
	ldr w15, [x5, #664]
	eor w14, w14, w15
	str w14, [x5, #664]
	ldr w14, [x5, #412]
	ldr w15, [x5, #732]
	eor w15, w15, w14
	str w15, [x5, #732]
	ldr w15, [x5, #604]
	add w14, w14, w15
	ldr w15, [x5, #668]
	eor w14, w14, w15
	str w14, [x5, #668]
	ldr w14, [x5, #416]
	ldr w15, [x5, #736]
	eor w15, w15, w14
	str w15, [x5, #736]
	ldr w15, [x5, #608]
	add w14, w14, w15
	ldr w15, [x5, #672]
	eor w14, w14, w15
	str w14, [x5, #672]
	ldr w14, [x5, #420]
	ldr w15, [x5, #740]
	eor w15, w15, w14
	str w15, [x5, #740]
	ldr w15, [x5, #612]
	add w14, w14, w15
	ldr w15, [x5, #676]
	eor w14, w14, w15
	str w14, [x5, #676]
	ldr w14, [x5, #424]
	ldr w15, [x5, #744]
	eor w15, w15, w14
	str w15, [x5, #744]
	ldr w15, [x5, #616]
	add w14, w14, w15
	ldr w15, [x5, #680]
	eor w14, w14, w15
	str w14, [x5, #680]
	ldr w14, [x5, #428]
	ldr w15, [x5, #748]
	eor w15, w15, w14
	str w15, [x5, #748]
	ldr w15, [x5, #620]
	add w14, w14, w15
	ldr w15, [x5, #684]
	eor w14, w14, w15
	str w14, [x5, #684]
	ldr w14, [x5, #432]
	ldr w15, [x5, #752]
	eor w15, w15, w14
	str w15, [x5, #752]
	ldr w15, [x5, #624]
	add w14, w14, w15
	ldr w15, [x5, #688]
	eor w14, w14, w15
	str w14, [x5, #688]
	ldr w14, [x5, #436]
	ldr w15, [x5, #756]
	eor w15, w15, w14
	str w15, [x5, #756]
	ldr w15, [x5, #628]
	add w14, w14, w15
	ldr w15, [x5, #692]
	eor w14, w14, w15
	str w14, [x5, #692]
	ldr w14, [x5, #440]
	ldr w15, [x5, #760]
	eor w15, w15, w14
	str w15, [x5, #760]
	ldr w15, [x5, #632]
	add w14, w14, w15
	ldr w15, [x5, #696]
	eor w14, w14, w15
	str w14, [x5, #696]
	ldr w14, [x5, #444]
	ldr w15, [x5, #764]
	eor w15, w15, w14
	str w15, [x5, #764]
	ldr w15, [x5, #636]
	add w14, w14, w15
	ldr w15, [x5, #700]
	eor w14, w14, w15
	str w14, [x5, #700]
	ldr x14, [x5, #640]
	ldr x15, [x5, #768]
	str x15, [x5, #640]
	str x14, [x5, #768]
	ldr x14, [x5, #648]
	ldr x15, [x5, #776]
	str x15, [x5, #648]
	str x14, [x5, #776]
	ldr x14, [x5, #656]
	ldr x15, [x5, #784]
	str x15, [x5, #656]
	str x14, [x5, #784]
	ldr x14, [x5, #664]
	ldr x15, [x5, #792]
	str x15, [x5, #664]
	str x14, [x5, #792]
	ldr x14, [x5, #672]
	ldr x15, [x5, #800]
	str x15, [x5, #672]
	str x14, [x5, #800]
	ldr x14, [x5, #680]
	ldr x15, [x5, #808]
	str x15, [x5, #680]
	str x14, [x5, #808]
	ldr x14, [x5, #688]
	ldr x15, [x5, #816]
	str x15, [x5, #688]
	str x14, [x5, #816]
	ldr x14, [x5, #696]
	ldr x15, [x5, #824]
	str x15, [x5, #696]
	str x14, [x5, #824]
	ldr x14, [x5, #704]
	ldr x15, [x5, #832]
	str x15, [x5, #704]
	str x14, [x5, #832]
	ldr x14, [x5, #712]
	ldr x15, [x5, #840]
	str x15, [x5, #712]
	str x14, [x5, #840]
	ldr x14, [x5, #720]
	ldr x15, [x5, #848]
	str x15, [x5, #720]
	str x14, [x5, #848]
	ldr x14, [x5, #728]
	ldr x15, [x5, #856]
	str x15, [x5, #728]
	str x14, [x5, #856]
	ldr x14, [x5, #736]
	ldr x15, [x5, #864]
	str x15, [x5, #736]
	str x14, [x5, #864]
	ldr x14, [x5, #744]
	ldr x15, [x5, #872]
	str x15, [x5, #744]
	str x14, [x5, #872]
	ldr x14, [x5, #752]
	ldr x15, [x5, #880]
	str x15, [x5, #752]
	str x14, [x5, #880]
	ldr x14, [x5, #760]
	ldr x15, [x5, #888]
	str x15, [x5, #760]
	str x14, [x5, #888]
	add x0, x0, x3
	sub x4, x4, #1
	cbnz x4, 25b
	lsl x14, x3, #4
	sub x0, x0, x14
	lsr x15, x2, #4
	cbnz x15, 26f
	add x15, x2, #0
	b 27f
26:
	movz x15, #16, lsl #0
27:
	add x16, x1, #0
	add x4, x5, #0
28:
	ldr w14, [x4, #768]
	rev w14, w14
	str w14, [x16, #0]
	ldr w14, [x4, #832]
	rev w14, w14
	str w14, [x16, #4]
	ldr w14, [x4, #640]
	rev w14, w14
	str w14, [x16, #8]
	ldr w14, [x4, #704]
	rev w14, w14
	str w14, [x16, #12]
	add x16, x16, #16
	add x4, x4, #4
	sub x15, x15, #1
	cbnz x15, 28b
	lsr x15, x2, #4
	cbnz x15, 29f
	add x15, x2, #0
	b 210f
29:
	movz x15, #16, lsl #0
210:
	add x1, x16, #0
	sub x2, x2, x15
	cbnz x2, 21b
20:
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
	ret
	.p2align 6
