// The functions of `src/internal/vg_pbkdf2_hmac_sha512_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha512_core:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	sub sp, sp, #3408
	ldr xzr, [sp]
	add x7, sp, #0
	add x10, x4, #0
	add x4, x7, #0
	str x19, [x4, #1872]
	str x20, [x4, #1880]
	str x21, [x4, #1888]
	str x22, [x4, #1896]
	str x24, [x4, #1904]
	str x30, [x4, #1912]
	str x23, [x4, #1920]
	add x23, x4, #0
	str x5, [x23, #1928]
	sub w9, w10, #1
	str x9, [x23, #1936]
	str x6, [x23, #1944]
	add x19, x0, #0
	add x20, x1, #0
	add x21, x2, #0
	add x22, x3, #0
	lsr x9, x20, #7
	cbz x9, 20f
	sub x9, x20, #128
	cbz x9, 22f
	add x0, x23, #2528
	bl {vg_sha512_init}
	add x0, x23, #2528
	movz x1, #0, lsl #0
	add x2, x19, #0
	add x3, x20, #0
	add x4, x23, #0
	ldr x16, [sp, #3424]
	blr x16
	add x0, x23, #2528
	add x1, x20, #0
	add x2, x23, #2848
	add x3, x23, #0
	ldr x16, [sp, #3432]
	blr x16
	add x2, x23, #2848
	movz x3, #64, lsl #0
	b 23f
22:
	add x2, x19, #0
	add x3, x20, #0
23:
	b 21f
20:
	add x2, x19, #0
	add x3, x20, #0
21:
	add x0, x23, #1952
	add x1, x23, #2144
	add x4, x23, #0
	ldr x16, [sp, #3440]
	blr x16
	add x12, x23, #1952
	add x13, x23, #2336
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	ldp x9, x10, [x12, #16]
	stp x9, x10, [x13, #16]
	ldp x9, x10, [x12, #32]
	stp x9, x10, [x13, #32]
	ldp x9, x10, [x12, #48]
	stp x9, x10, [x13, #48]
	ldp x9, x10, [x12, #64]
	stp x9, x10, [x13, #64]
	ldp x9, x10, [x12, #80]
	stp x9, x10, [x13, #80]
	ldp x9, x10, [x12, #96]
	stp x9, x10, [x13, #96]
	ldp x9, x10, [x12, #112]
	stp x9, x10, [x13, #112]
	ldp x9, x10, [x12, #128]
	stp x9, x10, [x13, #128]
	ldp x9, x10, [x12, #144]
	stp x9, x10, [x13, #144]
	ldp x9, x10, [x12, #160]
	stp x9, x10, [x13, #160]
	ldp x9, x10, [x12, #176]
	stp x9, x10, [x13, #176]
	add x0, x23, #2336
	movz x1, #128, lsl #0
	add x2, x21, #0
	add x3, x22, #0
	add x4, x23, #0
	ldr x16, [sp, #3424]
	blr x16
	add x20, x22, #0
	ldr x22, [x23, #1928]
	ldr x21, [x23, #1944]
	movz x19, #1, lsl #0
	cbz x21, 24f
25:
	add x12, x23, #2336
	add x13, x23, #2528
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	ldp x9, x10, [x12, #16]
	stp x9, x10, [x13, #16]
	ldp x9, x10, [x12, #32]
	stp x9, x10, [x13, #32]
	ldp x9, x10, [x12, #48]
	stp x9, x10, [x13, #48]
	ldp x9, x10, [x12, #64]
	stp x9, x10, [x13, #64]
	ldp x9, x10, [x12, #80]
	stp x9, x10, [x13, #80]
	ldp x9, x10, [x12, #96]
	stp x9, x10, [x13, #96]
	ldp x9, x10, [x12, #112]
	stp x9, x10, [x13, #112]
	ldp x9, x10, [x12, #128]
	stp x9, x10, [x13, #128]
	ldp x9, x10, [x12, #144]
	stp x9, x10, [x13, #144]
	ldp x9, x10, [x12, #160]
	stp x9, x10, [x13, #160]
	ldp x9, x10, [x12, #176]
	stp x9, x10, [x13, #176]
	rev w9, w19
	str w9, [x23, #2912]
	add x0, x23, #2528
	add x1, x20, #128
	add x2, x23, #2912
	movz x3, #4, lsl #0
	add x4, x23, #0
	ldr x16, [sp, #3424]
	blr x16
	add x0, x23, #2528
	add x1, x23, #2144
	add x2, x20, #132
	add x3, x23, #2720
	add x4, x23, #0
	ldr x16, [sp, #3448]
	blr x16
	add x12, x23, #2720
	add x13, x23, #2784
	ldp x9, x10, [x12, #0]
	stp x9, x10, [x13, #0]
	ldp x9, x10, [x12, #16]
	stp x9, x10, [x13, #16]
	ldp x9, x10, [x12, #32]
	stp x9, x10, [x13, #32]
	ldp x9, x10, [x12, #48]
	stp x9, x10, [x13, #48]
	add x0, x23, #1952
	add x1, x23, #2720
	ldr x2, [x23, #1936]
	add x3, x23, #2784
	add x4, x23, #0
	bl {vg_pbkdf2_hmac_sha512_iterate_core}
	movz x11, #64, lsl #0
	sub x9, x21, #64
	lsr x9, x9, #63
	cbz x9, 26f
	add x11, x21, #0
26:
	movz x24, #0, lsl #0
27:
	add x12, x23, x24
	ldrb w9, [x12, #2784]
	add x13, x22, x24
	strb w9, [x13, #0]
	add x24, x24, #1
	sub x11, x11, #1
	cbnz x11, 27b
	add x22, x22, x24
	add x19, x19, #1
	sub x21, x21, x24
	cbnz x21, 25b
24:
	ldr x19, [x23, #1872]
	ldr x20, [x23, #1880]
	ldr x21, [x23, #1888]
	ldr x22, [x23, #1896]
	ldr x24, [x23, #1904]
	ldr x30, [x23, #1912]
	ldr x23, [x23, #1920]
	add sp, sp, #3408
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
