// The functions of `src/internal/vg_brainpoolp320r1_verify_add.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_verify_add:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	mov v31.d[1], x30
	mov v31.d[0], x21
	mov v30.d[0], x22
	mov v30.d[1], x23
	mov v27.d[0], x24
	mov v27.d[1], x25
	add x21, x0, #984
	add x22, x0, #624
	add x23, x0, #864
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1024
	add x22, x0, #664
	add x23, x0, #904
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1064
	add x22, x0, #704
	add x23, x0, #944
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1104
	add x22, x0, #624
	add x23, x0, #664
	bl {vg_add5_mod}
	add x21, x0, #1144
	add x22, x0, #864
	add x23, x0, #904
	bl {vg_add5_mod}
	add x21, x0, #1104
	add x22, x0, #1104
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1144
	add x22, x0, #984
	add x23, x0, #1024
	bl {vg_add5_mod}
	add x21, x0, #1104
	add x22, x0, #1104
	add x23, x0, #1144
	bl {vg_sub5_mod}
	add x21, x0, #1144
	add x22, x0, #624
	add x23, x0, #704
	bl {vg_add5_mod}
	add x21, x0, #1184
	add x22, x0, #864
	add x23, x0, #944
	bl {vg_add5_mod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #1184
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1184
	add x22, x0, #984
	add x23, x0, #1064
	bl {vg_add5_mod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #1184
	bl {vg_sub5_mod}
	add x21, x0, #1184
	add x22, x0, #664
	add x23, x0, #704
	bl {vg_add5_mod}
	add x21, x0, #744
	add x22, x0, #904
	add x23, x0, #944
	bl {vg_add5_mod}
	add x21, x0, #1184
	add x22, x0, #1184
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #744
	add x22, x0, #1024
	add x23, x0, #1064
	bl {vg_add5_mod}
	add x21, x0, #1184
	add x22, x0, #1184
	add x23, x0, #744
	bl {vg_sub5_mod}
	add x21, x0, #824
	add x22, x0, #304
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #744
	add x22, x0, #544
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #824
	add x22, x0, #744
	add x23, x0, #824
	bl {vg_add5_mod}
	add x21, x0, #744
	add x22, x0, #1024
	add x23, x0, #824
	bl {vg_sub5_mod}
	add x21, x0, #824
	add x22, x0, #1024
	add x23, x0, #824
	bl {vg_add5_mod}
	add x21, x0, #784
	add x22, x0, #744
	add x23, x0, #824
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1024
	add x22, x0, #984
	add x23, x0, #984
	bl {vg_add5_mod}
	add x21, x0, #1024
	add x22, x0, #1024
	add x23, x0, #984
	bl {vg_add5_mod}
	add x21, x0, #1064
	add x22, x0, #304
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1144
	add x22, x0, #544
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1024
	add x22, x0, #1024
	add x23, x0, #1064
	bl {vg_add5_mod}
	add x21, x0, #1064
	add x22, x0, #984
	add x23, x0, #1064
	bl {vg_sub5_mod}
	add x21, x0, #1064
	add x22, x0, #304
	add x23, x0, #1064
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #1144
	add x22, x0, #1144
	add x23, x0, #1064
	bl {vg_add5_mod}
	add x21, x0, #984
	add x22, x0, #1024
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #784
	add x22, x0, #784
	add x23, x0, #984
	bl {vg_add5_mod}
	add x21, x0, #984
	add x22, x0, #1184
	add x23, x0, #1144
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #744
	add x22, x0, #1104
	add x23, x0, #744
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #744
	add x22, x0, #744
	add x23, x0, #984
	bl {vg_sub5_mod}
	add x21, x0, #984
	add x22, x0, #1104
	add x23, x0, #1024
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #824
	add x22, x0, #1184
	add x23, x0, #824
	bl {vg_brainpoolp320r1_prod}
	add x21, x0, #824
	add x22, x0, #824
	add x23, x0, #984
	bl {vg_add5_mod}
	umov x30, v31.d[1]
	umov x21, v31.d[0]
	umov x22, v30.d[0]
	umov x23, v30.d[1]
	umov x24, v27.d[0]
	umov x25, v27.d[1]
	ldr x1, [x0, #744]
	str x1, [x0, #624]
	ldr x1, [x0, #752]
	str x1, [x0, #632]
	ldr x1, [x0, #760]
	str x1, [x0, #640]
	ldr x1, [x0, #768]
	str x1, [x0, #648]
	ldr x1, [x0, #776]
	str x1, [x0, #656]
	ldr x1, [x0, #784]
	str x1, [x0, #664]
	ldr x1, [x0, #792]
	str x1, [x0, #672]
	ldr x1, [x0, #800]
	str x1, [x0, #680]
	ldr x1, [x0, #808]
	str x1, [x0, #688]
	ldr x1, [x0, #816]
	str x1, [x0, #696]
	ldr x1, [x0, #824]
	str x1, [x0, #704]
	ldr x1, [x0, #832]
	str x1, [x0, #712]
	ldr x1, [x0, #840]
	str x1, [x0, #720]
	ldr x1, [x0, #848]
	str x1, [x0, #728]
	ldr x1, [x0, #856]
	str x1, [x0, #736]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
