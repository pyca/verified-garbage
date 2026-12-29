// The functions of `src/internal/vg_slhdsa_shake_thash_start.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash_start:
	str x19, [x4, #936]
	str x20, [x4, #944]
	str x21, [x4, #952]
	str x22, [x4, #960]
	str x23, [x4, #968]
	str x24, [x4, #976]
	str x25, [x4, #984]
	str x26, [x4, #992]
	str x27, [x4, #1000]
	add x19, x4, #0
	add x20, x0, #0
	add x21, x20, x1
	add x22, x21, x1
	add x23, x22, x1
	movz x24, #0, lsl #0
	add x25, x2, #0
	movi v16.2d, #0
	stp q16, q16, [x19, #0]
	stp q16, q16, [x19, #32]
	stp q16, q16, [x19, #64]
	stp q16, q16, [x19, #96]
	stp q16, q16, [x19, #128]
	stp q16, q16, [x19, #160]
	stp q16, q16, [x19, #192]
	stp q16, q16, [x19, #224]
	stp q16, q16, [x19, #256]
	stp q16, q16, [x19, #288]
	stp q16, q16, [x19, #320]
	stp q16, q16, [x19, #352]
	stp q16, q16, [x19, #384]
	stp q16, q16, [x19, #416]
	stp q16, q16, [x19, #448]
	stp q16, q16, [x19, #480]
	stp q16, q16, [x19, #512]
	stp q16, q16, [x19, #544]
	stp q16, q16, [x19, #576]
	stp q16, q16, [x19, #608]
	stp q16, q16, [x19, #640]
	stp q16, q16, [x19, #672]
	stp q16, q16, [x19, #704]
	stp q16, q16, [x19, #736]
	stp q16, q16, [x19, #768]
	ret
	.p2align 6
