// The functions of `src/internal/vg_hmac_sha512_256_init_scratch_sha512.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_sha512_256_init_scratch_sha512:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x4, #688]
	str x20, [x4, #696]
	str x21, [x4, #704]
	str x22, [x4, #712]
	str x24, [x4, #720]
	str x30, [x4, #728]
	str x23, [x4, #736]
	add x19, x0, #0
	add x20, x4, #0
	add x21, x1, #0
	add x22, x2, #0
	add x23, x4, #0
	add x24, x3, #0
	add x0, x19, #0
	bl {vg_sha512_256_init}
	add x0, x21, #0
	bl {vg_sha512_256_init}
	bl {vg_hmac_keys_64_128}
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha512_compress_sha512}
	add x19, x21, #0
	add x1, x21, #64
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha512_compress_sha512}
	ldr x19, [x23, #688]
	ldr x20, [x23, #696]
	ldr x21, [x23, #704]
	ldr x22, [x23, #712]
	ldr x24, [x23, #720]
	ldr x30, [x23, #728]
	ldr x23, [x23, #736]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
