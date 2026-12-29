// The functions of `src/internal/vg_slhdsa_shake_thash_finish_n32.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash_finish_n32:
	ldp x9, x10, [x19, #0]
	str x9, [x20, #64]
	str x10, [x21, #64]
	ldp x9, x10, [x19, #16]
	str x9, [x20, #72]
	str x10, [x21, #72]
	ldp x9, x10, [x19, #32]
	str x9, [x20, #80]
	str x10, [x21, #80]
	ldp x9, x10, [x19, #48]
	str x9, [x20, #88]
	str x10, [x21, #88]
	ldp x9, x10, [x19, #400]
	str x9, [x22, #64]
	str x10, [x23, #64]
	ldp x9, x10, [x19, #416]
	str x9, [x22, #72]
	str x10, [x23, #72]
	ldp x9, x10, [x19, #432]
	str x9, [x22, #80]
	str x10, [x23, #80]
	ldp x9, x10, [x19, #448]
	str x9, [x22, #88]
	str x10, [x23, #88]
	add x9, x19, #0
	ldr x20, [x19, #944]
	ldr x21, [x19, #952]
	ldr x22, [x19, #960]
	ldr x23, [x19, #968]
	ldr x24, [x19, #976]
	ldr x25, [x19, #984]
	ldr x26, [x19, #992]
	ldr x27, [x19, #1000]
	ldr x19, [x19, #936]
	ret
	.p2align 6
