// The functions of `src/internal/vg_gf25519_r64_pow250.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_gf25519_r64_pow250:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v16.d[0], x19
	mov v16.d[1], x20
	mov v17.d[0], x21
	mov v17.d[1], x22
	mov v18.d[0], x23
	mov v18.d[1], x24
	mov v0.d[0], x30
	ldp x12, x13, [x0, #128]
	ldp x14, x15, [x0, #144]
	movz w19, #1, lsl #0
	bl {vg_gf25519_r64_sqrn}
	str x4, [x0, #512]
	str x5, [x0, #520]
	str x6, [x0, #528]
	str x7, [x0, #536]
	ldr x12, [x0, #512]
	ldr x13, [x0, #520]
	ldr x14, [x0, #528]
	ldr x15, [x0, #536]
	movz w19, #2, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldp x3, x11, [x0, #128]
	ldp x20, x24, [x0, #144]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #544]
	str x5, [x0, #552]
	str x6, [x0, #560]
	str x7, [x0, #568]
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	ldr x3, [x0, #512]
	ldr x11, [x0, #520]
	ldr x20, [x0, #528]
	ldr x24, [x0, #536]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #512]
	str x5, [x0, #520]
	str x6, [x0, #528]
	str x7, [x0, #536]
	ldr x12, [x0, #512]
	ldr x13, [x0, #520]
	ldr x14, [x0, #528]
	ldr x15, [x0, #536]
	movz w19, #1, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #544]
	ldr x11, [x0, #552]
	ldr x20, [x0, #560]
	ldr x24, [x0, #568]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #544]
	str x5, [x0, #552]
	str x6, [x0, #560]
	str x7, [x0, #568]
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	movz w19, #5, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #544]
	ldr x11, [x0, #552]
	ldr x20, [x0, #560]
	ldr x24, [x0, #568]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #544]
	str x5, [x0, #552]
	str x6, [x0, #560]
	str x7, [x0, #568]
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	movz w19, #10, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #544]
	ldr x11, [x0, #552]
	ldr x20, [x0, #560]
	ldr x24, [x0, #568]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #576]
	str x5, [x0, #584]
	str x6, [x0, #592]
	str x7, [x0, #600]
	ldr x12, [x0, #576]
	ldr x13, [x0, #584]
	ldr x14, [x0, #592]
	ldr x15, [x0, #600]
	movz w19, #20, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #576]
	ldr x11, [x0, #584]
	ldr x20, [x0, #592]
	ldr x24, [x0, #600]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #576]
	str x5, [x0, #584]
	str x6, [x0, #592]
	str x7, [x0, #600]
	ldr x12, [x0, #576]
	ldr x13, [x0, #584]
	ldr x14, [x0, #592]
	ldr x15, [x0, #600]
	movz w19, #10, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #544]
	ldr x11, [x0, #552]
	ldr x20, [x0, #560]
	ldr x24, [x0, #568]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #544]
	str x5, [x0, #552]
	str x6, [x0, #560]
	str x7, [x0, #568]
	ldr x12, [x0, #544]
	ldr x13, [x0, #552]
	ldr x14, [x0, #560]
	ldr x15, [x0, #568]
	movz w19, #50, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #544]
	ldr x11, [x0, #552]
	ldr x20, [x0, #560]
	ldr x24, [x0, #568]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #576]
	str x5, [x0, #584]
	str x6, [x0, #592]
	str x7, [x0, #600]
	ldr x12, [x0, #576]
	ldr x13, [x0, #584]
	ldr x14, [x0, #592]
	ldr x15, [x0, #600]
	movz w19, #100, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #576]
	ldr x11, [x0, #584]
	ldr x20, [x0, #592]
	ldr x24, [x0, #600]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #576]
	str x5, [x0, #584]
	str x6, [x0, #592]
	str x7, [x0, #600]
	ldr x12, [x0, #576]
	ldr x13, [x0, #584]
	ldr x14, [x0, #592]
	ldr x15, [x0, #600]
	movz w19, #50, lsl #0
	bl {vg_gf25519_r64_sqrn}
	ldr x3, [x0, #544]
	ldr x11, [x0, #552]
	ldr x20, [x0, #560]
	ldr x24, [x0, #568]
	bl {vg_gf25519_r64_mul}
	str x4, [x0, #544]
	str x5, [x0, #552]
	str x6, [x0, #560]
	str x7, [x0, #568]
	umov x19, v16.d[0]
	umov x20, v16.d[1]
	umov x21, v17.d[0]
	umov x22, v17.d[1]
	umov x23, v18.d[0]
	umov x24, v18.d[1]
	umov x30, v0.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
