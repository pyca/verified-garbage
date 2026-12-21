// The functions of `src/internal/vg_hmac_md5_init_scratch.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_hmac_md5_init_scratch:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x4, #112]
	str x20, [x4, #120]
	str x21, [x4, #128]
	str x22, [x4, #136]
	str x24, [x4, #144]
	str x30, [x4, #152]
	str x23, [x4, #160]
	add x19, x0, #0
	add x20, x4, #0
	add x21, x1, #0
	add x22, x2, #0
	add x23, x4, #0
	add x24, x3, #0
	add x0, x19, #0
	bl {vg_md5_init}
	add x0, x21, #0
	bl {vg_md5_init}
	bl {vg_hmac_keys_16_64}
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_md5_compress}
	add x19, x21, #0
	add x1, x21, #16
	add x0, x19, #0
	movz x2, #1, lsl #0
	add x3, x20, #0
	bl {vg_md5_compress}
	ldr x19, [x23, #112]
	ldr x20, [x23, #120]
	ldr x21, [x23, #128]
	ldr x22, [x23, #136]
	ldr x24, [x23, #144]
	ldr x30, [x23, #152]
	ldr x23, [x23, #160]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
