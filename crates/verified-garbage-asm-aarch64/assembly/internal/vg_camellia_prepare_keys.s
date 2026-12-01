// The functions of `src/internal/vg_camellia_prepare_keys.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_prepare_keys:
	add x5, x3, #0
	str x19, [x5, #2944]
	str x20, [x5, #2952]
	str x21, [x5, #2960]
	str x22, [x5, #2968]
	str x23, [x5, #2976]
	str x24, [x5, #2984]
	str x25, [x5, #2992]
	str x26, [x5, #3000]
	str x27, [x5, #3008]
	str x28, [x5, #3016]
	movz x21, #255, lsl #0
	movk x21, #255, lsl #16
	movk x21, #255, lsl #32
	movk x21, #255, lsl #48
	str x21, [x5, #384]
	movz x21, #65280, lsl #0
	movk x21, #65280, lsl #16
	movk x21, #65280, lsl #32
	movk x21, #65280, lsl #48
	str x21, [x5, #392]
	movz x21, #0, lsl #0
	movk x21, #65280, lsl #32
	movk x21, #255, lsl #48
	str x21, [x5, #400]
	movz x21, #65280, lsl #0
	movk x21, #255, lsl #16
	str x21, [x5, #408]
	movz x21, #0, lsl #0
	movk x21, #65280, lsl #16
	movk x21, #255, lsl #32
	str x21, [x5, #416]
	sub x21, x1, #18
	cbz x2, 20f
	cbz x21, 22f
	add x4, x5, #0
	add x4, x4, #2816
	add x0, x0, #256
	movz x22, #30, lsl #0
	b 23f
22:
	add x4, x5, #0
	add x4, x4, #2304
	add x0, x0, #192
	movz x22, #22, lsl #0
23:
	add x1, x5, #0
	add x1, x1, #768
	add x3, x30, #0
	bl {vg_camellia_prepare_key}
	add x30, x3, #0
	add x0, x0, #8
	add x3, x30, #0
	bl {vg_camellia_prepare_key}
	add x30, x3, #0
	sub x0, x0, #16
24:
	add x3, x30, #0
	bl {vg_camellia_prepare_key}
	add x30, x3, #0
	sub x0, x0, #8
	sub x22, x22, #1
	cbnz x22, 24b
	sub x0, x0, #8
	add x3, x30, #0
	bl {vg_camellia_prepare_key}
	add x30, x3, #0
	add x0, x0, #8
	add x3, x30, #0
	bl {vg_camellia_prepare_key}
	add x30, x3, #0
	b 21f
20:
	cbz x21, 25f
	add x4, x5, #0
	add x4, x4, #2816
	movz x22, #34, lsl #0
	b 26f
25:
	add x4, x5, #0
	add x4, x4, #2304
	movz x22, #26, lsl #0
26:
	add x1, x5, #0
	add x1, x1, #768
27:
	add x3, x30, #0
	bl {vg_camellia_prepare_key}
	add x30, x3, #0
	add x0, x0, #8
	sub x22, x22, #1
	cbnz x22, 27b
21:
	ldr x19, [x5, #2944]
	ldr x20, [x5, #2952]
	ldr x21, [x5, #2960]
	ldr x22, [x5, #2968]
	ldr x23, [x5, #2976]
	ldr x24, [x5, #2984]
	ldr x25, [x5, #2992]
	ldr x26, [x5, #3000]
	ldr x27, [x5, #3008]
	ldr x28, [x5, #3016]
	ret
	.p2align 6
