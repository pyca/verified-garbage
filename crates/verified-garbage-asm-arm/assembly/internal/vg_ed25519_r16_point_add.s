// The functions of `src/internal/vg_ed25519_r16_point_add.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_r16_point_add:
	str lr, [r0, #1628]
	movw r1, #576
	movw r2, #128
	movw r3, #64
	bl {vg_gf25519_r16_sub}
	movw r1, #640
	movw r2, #384
	movw r3, #320
	bl {vg_gf25519_r16_sub}
	movw r1, #576
	movw r2, #576
	movw r3, #640
	bl {vg_gf25519_r16_mul}
	movw r1, #640
	movw r2, #128
	movw r3, #64
	bl {vg_gf25519_r16_add}
	movw r1, #704
	movw r2, #384
	movw r3, #320
	bl {vg_gf25519_r16_add}
	movw r1, #640
	movw r2, #640
	movw r3, #704
	bl {vg_gf25519_r16_mul}
	movw r1, #704
	movw r2, #256
	movw r3, #1088
	bl {vg_gf25519_r16_mul}
	movw r1, #704
	movw r2, #704
	movw r3, #704
	bl {vg_gf25519_r16_add}
	movw r1, #704
	movw r2, #704
	movw r3, #512
	bl {vg_gf25519_r16_mul}
	movw r1, #768
	movw r2, #192
	movw r3, #192
	bl {vg_gf25519_r16_add}
	movw r1, #768
	movw r2, #768
	movw r3, #448
	bl {vg_gf25519_r16_mul}
	movw r1, #832
	movw r2, #640
	movw r3, #576
	bl {vg_gf25519_r16_sub}
	movw r1, #896
	movw r2, #768
	movw r3, #704
	bl {vg_gf25519_r16_sub}
	movw r1, #960
	movw r2, #768
	movw r3, #704
	bl {vg_gf25519_r16_add}
	movw r1, #1024
	movw r2, #640
	movw r3, #576
	bl {vg_gf25519_r16_add}
	movw r1, #64
	movw r2, #832
	movw r3, #896
	bl {vg_gf25519_r16_mul}
	movw r1, #128
	movw r2, #960
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	movw r1, #192
	movw r2, #896
	movw r3, #960
	bl {vg_gf25519_r16_mul}
	movw r1, #256
	movw r2, #832
	movw r3, #1024
	bl {vg_gf25519_r16_mul}
	ldr lr, [r0, #1628]
	bx lr
	.p2align 6
