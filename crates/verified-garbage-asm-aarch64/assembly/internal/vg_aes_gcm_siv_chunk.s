// The functions of `src/internal/vg_aes_gcm_siv_chunk.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_aes_gcm_siv_chunk:
	lsr x10, x28, #10
	cbz x10, 20f
	movz x10, #64, lsl #0
	b 21f
20:
	lsr x10, x28, #4
21:
	add x11, x27, #0
	add x14, x19, #480
	add x15, x10, #0
22:
	ldr x12, [x11, #0]
	ldr x13, [x11, #8]
	rev x12, x12
	rev x13, x13
	str x13, [x14, #0]
	str x12, [x14, #8]
	add x11, x11, #16
	add x14, x14, #16
	sub x15, x15, #1
	cbnz x15, 22b
	lsl x9, x10, #4
	add x27, x27, x9
	sub x28, x28, x9
	add x0, x19, #64
	add x1, x19, #80
	add x4, x19, #1504
	add x2, x19, #480
	add x3, x10, #0
	ret
	.p2align 6
