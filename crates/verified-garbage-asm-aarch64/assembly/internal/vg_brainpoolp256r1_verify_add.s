// The functions of `src/internal/vg_brainpoolp256r1_verify_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp256r1_verify_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	ldr x14, [x0, #64]
	ldr x15, [x0, #72]
	ldr x24, [x0, #80]
	ldr x25, [x0, #88]
	movz x6, #35257, lsl #0
	movk x6, #52989, lsl #16
	movk x6, #21904, lsl #32
	movk x6, #50855, lsl #48
	add x21, x0, #800
	add x22, x0, #512
	add x23, x0, #704
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #832
	add x22, x0, #544
	add x23, x0, #736
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #864
	add x22, x0, #576
	add x23, x0, #768
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #896
	add x22, x0, #512
	add x23, x0, #544
	bl {vg_add4_mod}
	add x21, x0, #928
	add x22, x0, #704
	add x23, x0, #736
	bl {vg_add4_mod}
	add x21, x0, #896
	add x22, x0, #896
	add x23, x0, #928
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #928
	add x22, x0, #800
	add x23, x0, #832
	bl {vg_add4_mod}
	add x21, x0, #896
	add x22, x0, #896
	add x23, x0, #928
	bl {vg_sub4_mod}
	add x21, x0, #928
	add x22, x0, #512
	add x23, x0, #576
	bl {vg_add4_mod}
	add x21, x0, #960
	add x22, x0, #704
	add x23, x0, #768
	bl {vg_add4_mod}
	add x21, x0, #928
	add x22, x0, #928
	add x23, x0, #960
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #960
	add x22, x0, #800
	add x23, x0, #864
	bl {vg_add4_mod}
	add x21, x0, #928
	add x22, x0, #928
	add x23, x0, #960
	bl {vg_sub4_mod}
	add x21, x0, #960
	add x22, x0, #544
	add x23, x0, #576
	bl {vg_add4_mod}
	add x21, x0, #608
	add x22, x0, #736
	add x23, x0, #768
	bl {vg_add4_mod}
	add x21, x0, #960
	add x22, x0, #960
	add x23, x0, #608
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #608
	add x22, x0, #832
	add x23, x0, #864
	bl {vg_add4_mod}
	add x21, x0, #960
	add x22, x0, #960
	add x23, x0, #608
	bl {vg_sub4_mod}
	add x21, x0, #672
	add x22, x0, #256
	add x23, x0, #928
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #608
	add x22, x0, #448
	add x23, x0, #864
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #672
	add x22, x0, #608
	add x23, x0, #672
	bl {vg_add4_mod}
	add x21, x0, #608
	add x22, x0, #832
	add x23, x0, #672
	bl {vg_sub4_mod}
	add x21, x0, #672
	add x22, x0, #832
	add x23, x0, #672
	bl {vg_add4_mod}
	add x21, x0, #640
	add x22, x0, #608
	add x23, x0, #672
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #832
	add x22, x0, #800
	add x23, x0, #800
	bl {vg_add4_mod}
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #800
	bl {vg_add4_mod}
	add x21, x0, #864
	add x22, x0, #256
	add x23, x0, #864
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #928
	add x22, x0, #448
	add x23, x0, #928
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #832
	add x22, x0, #832
	add x23, x0, #864
	bl {vg_add4_mod}
	add x21, x0, #864
	add x22, x0, #800
	add x23, x0, #864
	bl {vg_sub4_mod}
	add x21, x0, #864
	add x22, x0, #256
	add x23, x0, #864
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #928
	add x22, x0, #928
	add x23, x0, #864
	bl {vg_add4_mod}
	add x21, x0, #800
	add x22, x0, #832
	add x23, x0, #928
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #640
	add x22, x0, #640
	add x23, x0, #800
	bl {vg_add4_mod}
	add x21, x0, #800
	add x22, x0, #960
	add x23, x0, #928
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #608
	add x22, x0, #896
	add x23, x0, #608
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #608
	add x22, x0, #608
	add x23, x0, #800
	bl {vg_sub4_mod}
	add x21, x0, #800
	add x22, x0, #896
	add x23, x0, #832
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #672
	add x22, x0, #960
	add x23, x0, #672
	bl {vg_brainpoolp256r1_prod}
	add x21, x0, #672
	add x22, x0, #672
	add x23, x0, #800
	bl {vg_add4_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	ldr x1, [x0, #608]
	str x1, [x0, #512]
	ldr x1, [x0, #616]
	str x1, [x0, #520]
	ldr x1, [x0, #624]
	str x1, [x0, #528]
	ldr x1, [x0, #632]
	str x1, [x0, #536]
	ldr x1, [x0, #640]
	str x1, [x0, #544]
	ldr x1, [x0, #648]
	str x1, [x0, #552]
	ldr x1, [x0, #656]
	str x1, [x0, #560]
	ldr x1, [x0, #664]
	str x1, [x0, #568]
	ldr x1, [x0, #672]
	str x1, [x0, #576]
	ldr x1, [x0, #680]
	str x1, [x0, #584]
	ldr x1, [x0, #688]
	str x1, [x0, #592]
	ldr x1, [x0, #696]
	str x1, [x0, #600]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
