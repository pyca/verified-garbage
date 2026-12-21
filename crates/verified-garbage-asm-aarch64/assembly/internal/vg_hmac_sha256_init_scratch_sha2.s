// The functions of `src/internal/vg_hmac_sha256_init_scratch_sha2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_sha256_init_scratch_sha2:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x4, #160]
	str x20, [x4, #168]
	str x21, [x4, #176]
	str x22, [x4, #184]
	str x24, [x4, #192]
	str x30, [x4, #200]
	str x23, [x4, #208]
	add x19, x0, #0
	add x20, x4, #0
	add x21, x1, #0
	add x22, x2, #0
	add x23, x4, #0
	add x24, x3, #0
	add x0, x19, #0
	bl {vg_sha256_init}
	add x0, x21, #0
	bl {vg_sha256_init}
	bl {vg_hmac_keys_32_64}
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha256_compress_sha2}
	add x19, x21, #0
	add x1, x21, #32
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_sha256_compress_sha2}
	ldr x19, [x23, #160]
	ldr x20, [x23, #168]
	ldr x21, [x23, #176]
	ldr x22, [x23, #184]
	ldr x24, [x23, #192]
	ldr x30, [x23, #200]
	ldr x23, [x23, #208]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
