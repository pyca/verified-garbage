// The functions of `src/internal/vg_mldsa_rej_bounded_setup.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_bounded_setup:
	str x19, [x2, #7968]
	str x20, [x2, #7976]
	str x21, [x2, #7984]
	str x22, [x2, #7992]
	str x23, [x2, #8000]
	str x24, [x2, #8008]
	str x25, [x2, #8016]
	str x26, [x2, #8024]
	str x27, [x2, #8032]
	str x28, [x2, #8040]
	umov x8, v8.d[0]
	str x8, [x2, #8048]
	umov x8, v9.d[0]
	str x8, [x2, #8056]
	umov x8, v10.d[0]
	str x8, [x2, #8064]
	umov x8, v11.d[0]
	str x8, [x2, #8072]
	umov x8, v12.d[0]
	str x8, [x2, #8080]
	umov x8, v13.d[0]
	str x8, [x2, #8088]
	umov x8, v14.d[0]
	str x8, [x2, #8096]
	umov x8, v15.d[0]
	str x8, [x2, #8104]
	add x19, x2, #0
	add x20, x0, #0
	add x21, x1, #0
	movi v0.2d, #0
	str q0, [x19, #0]
	str q0, [x19, #16]
	str q0, [x19, #32]
	str q0, [x19, #48]
	str q0, [x19, #64]
	str q0, [x19, #80]
	str q0, [x19, #96]
	str q0, [x19, #112]
	str q0, [x19, #128]
	str q0, [x19, #144]
	str q0, [x19, #160]
	str q0, [x19, #176]
	str q0, [x19, #192]
	str q0, [x19, #208]
	str q0, [x19, #224]
	str q0, [x19, #240]
	str q0, [x19, #256]
	str q0, [x19, #272]
	str q0, [x19, #288]
	str q0, [x19, #304]
	str q0, [x19, #320]
	str q0, [x19, #336]
	str q0, [x19, #352]
	str q0, [x19, #368]
	str q0, [x19, #384]
	str q0, [x19, #400]
	str q0, [x19, #416]
	str q0, [x19, #432]
	str q0, [x19, #448]
	str q0, [x19, #464]
	str q0, [x19, #480]
	str q0, [x19, #496]
	str q0, [x19, #512]
	str q0, [x19, #528]
	str q0, [x19, #544]
	str q0, [x19, #560]
	str q0, [x19, #576]
	str q0, [x19, #592]
	str q0, [x19, #608]
	str q0, [x19, #624]
	str q0, [x19, #640]
	str q0, [x19, #656]
	str q0, [x19, #672]
	str q0, [x19, #688]
	str q0, [x19, #704]
	str q0, [x19, #720]
	str q0, [x19, #736]
	str q0, [x19, #752]
	str q0, [x19, #768]
	str q0, [x19, #784]
	add x2, x19, #0
	add x3, x20, #0
	add x4, x3, #66
	ldr x6, [x3, #0]
	ldr x7, [x4, #0]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #0]
	ldr x6, [x3, #8]
	ldr x7, [x4, #8]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #16]
	ldr x6, [x3, #16]
	ldr x7, [x4, #16]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #32]
	ldr x6, [x3, #24]
	ldr x7, [x4, #24]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #48]
	ldr x6, [x3, #32]
	ldr x7, [x4, #32]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #64]
	ldr x6, [x3, #40]
	ldr x7, [x4, #40]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #80]
	ldr x6, [x3, #48]
	ldr x7, [x4, #48]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #96]
	ldr x6, [x3, #56]
	ldr x7, [x4, #56]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #112]
	ldrb w6, [x3, #64]
	ldrb w8, [x3, #65]
	lsl x8, x8, #8
	add x6, x6, x8
	ldrb w7, [x4, #64]
	ldrb w8, [x4, #65]
	lsl x8, x8, #8
	add x7, x7, x8
	movz x9, #31, lsl #16
	add x6, x6, x9
	add x7, x7, x9
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #128]
	movz x9, #32768, lsl #48
	dup v0.2d, x9
	str q0, [x2, #256]
	add x2, x19, #400
	add x3, x20, #132
	add x4, x3, #66
	ldr x6, [x3, #0]
	ldr x7, [x4, #0]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #0]
	ldr x6, [x3, #8]
	ldr x7, [x4, #8]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #16]
	ldr x6, [x3, #16]
	ldr x7, [x4, #16]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #32]
	ldr x6, [x3, #24]
	ldr x7, [x4, #24]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #48]
	ldr x6, [x3, #32]
	ldr x7, [x4, #32]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #64]
	ldr x6, [x3, #40]
	ldr x7, [x4, #40]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #80]
	ldr x6, [x3, #48]
	ldr x7, [x4, #48]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #96]
	ldr x6, [x3, #56]
	ldr x7, [x4, #56]
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #112]
	ldrb w6, [x3, #64]
	ldrb w8, [x3, #65]
	lsl x8, x8, #8
	add x6, x6, x8
	ldrb w7, [x4, #64]
	ldrb w8, [x4, #65]
	lsl x8, x8, #8
	add x7, x7, x8
	movz x9, #31, lsl #16
	add x6, x6, x9
	add x7, x7, x9
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x2, #128]
	movz x9, #32768, lsl #48
	dup v0.2d, x9
	str q0, [x2, #256]
	movz x4, #256, lsl #0
	str x4, [x19, #7904]
	str x4, [x19, #7912]
	str x4, [x19, #7920]
	str x4, [x19, #7928]
	movz x6, #3340, lsl #0
	movk x6, #3854, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6000]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6008]
	movz x6, #0, lsl #0
	str x6, [x19, #6032]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #3340, lsl #32
	movk x6, #3854, lsl #48
	str x6, [x19, #6064]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6072]
	movz x6, #1, lsl #0
	str x6, [x19, #6096]
	movz x6, #1284, lsl #0
	movk x6, #1798, lsl #16
	movk x6, #3340, lsl #32
	movk x6, #3854, lsl #48
	str x6, [x19, #6128]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6136]
	movz x6, #1, lsl #0
	str x6, [x19, #6160]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #1284, lsl #32
	movk x6, #1798, lsl #48
	str x6, [x19, #6192]
	movz x6, #3340, lsl #0
	movk x6, #3854, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6200]
	movz x6, #2, lsl #0
	str x6, [x19, #6224]
	movz x6, #2312, lsl #0
	movk x6, #2826, lsl #16
	movk x6, #3340, lsl #32
	movk x6, #3854, lsl #48
	str x6, [x19, #6256]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6264]
	movz x6, #1, lsl #0
	str x6, [x19, #6288]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #2312, lsl #32
	movk x6, #2826, lsl #48
	str x6, [x19, #6320]
	movz x6, #3340, lsl #0
	movk x6, #3854, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6328]
	movz x6, #2, lsl #0
	str x6, [x19, #6352]
	movz x6, #1284, lsl #0
	movk x6, #1798, lsl #16
	movk x6, #2312, lsl #32
	movk x6, #2826, lsl #48
	str x6, [x19, #6384]
	movz x6, #3340, lsl #0
	movk x6, #3854, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6392]
	movz x6, #2, lsl #0
	str x6, [x19, #6416]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #1284, lsl #32
	movk x6, #1798, lsl #48
	str x6, [x19, #6448]
	movz x6, #2312, lsl #0
	movk x6, #2826, lsl #16
	movk x6, #3340, lsl #32
	movk x6, #3854, lsl #48
	str x6, [x19, #6456]
	movz x6, #3, lsl #0
	str x6, [x19, #6480]
	movz x6, #3340, lsl #0
	movk x6, #3854, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6512]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6520]
	movz x6, #1, lsl #0
	str x6, [x19, #6544]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #3340, lsl #32
	movk x6, #3854, lsl #48
	str x6, [x19, #6576]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6584]
	movz x6, #2, lsl #0
	str x6, [x19, #6608]
	movz x6, #1284, lsl #0
	movk x6, #1798, lsl #16
	movk x6, #3340, lsl #32
	movk x6, #3854, lsl #48
	str x6, [x19, #6640]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6648]
	movz x6, #2, lsl #0
	str x6, [x19, #6672]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #1284, lsl #32
	movk x6, #1798, lsl #48
	str x6, [x19, #6704]
	movz x6, #3340, lsl #0
	movk x6, #3854, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6712]
	movz x6, #3, lsl #0
	str x6, [x19, #6736]
	movz x6, #2312, lsl #0
	movk x6, #2826, lsl #16
	movk x6, #3340, lsl #32
	movk x6, #3854, lsl #48
	str x6, [x19, #6768]
	movz x6, #65535, lsl #0
	movk x6, #65535, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6776]
	movz x6, #2, lsl #0
	str x6, [x19, #6800]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #2312, lsl #32
	movk x6, #2826, lsl #48
	str x6, [x19, #6832]
	movz x6, #3340, lsl #0
	movk x6, #3854, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6840]
	movz x6, #3, lsl #0
	str x6, [x19, #6864]
	movz x6, #1284, lsl #0
	movk x6, #1798, lsl #16
	movk x6, #2312, lsl #32
	movk x6, #2826, lsl #48
	str x6, [x19, #6896]
	movz x6, #3340, lsl #0
	movk x6, #3854, lsl #16
	movk x6, #65535, lsl #32
	movk x6, #65535, lsl #48
	str x6, [x19, #6904]
	movz x6, #3, lsl #0
	str x6, [x19, #6928]
	movz x6, #256, lsl #0
	movk x6, #770, lsl #16
	movk x6, #1284, lsl #32
	movk x6, #1798, lsl #48
	str x6, [x19, #6960]
	movz x6, #2312, lsl #0
	movk x6, #2826, lsl #16
	movk x6, #3340, lsl #32
	movk x6, #3854, lsl #48
	str x6, [x19, #6968]
	movz x6, #4, lsl #0
	str x6, [x19, #6992]
	ret
	.p2align 6
