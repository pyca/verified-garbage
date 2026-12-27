// The functions of `src/internal/vg_p521_ecdh_finish.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_ecdh_finish:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v21.2d, x30
	umov x30, v25.d[0]
	ldr x1, [x0, #64]
	str x1, [x0, #5728]
	ldr x1, [x0, #72]
	str x1, [x0, #5736]
	ldr x1, [x0, #80]
	str x1, [x0, #5744]
	ldr x1, [x0, #88]
	str x1, [x0, #5752]
	ldr x1, [x0, #96]
	str x1, [x0, #5760]
	ldr x1, [x0, #104]
	str x1, [x0, #5768]
	ldr x1, [x0, #112]
	str x1, [x0, #5776]
	ldr x1, [x0, #120]
	str x1, [x0, #5784]
	ldr x1, [x0, #128]
	str x1, [x0, #5792]
	ldr x1, [x0, #1216]
	str x1, [x0, #5800]
	ldr x1, [x0, #1224]
	str x1, [x0, #5808]
	ldr x1, [x0, #1232]
	str x1, [x0, #5816]
	ldr x1, [x0, #1240]
	str x1, [x0, #5824]
	ldr x1, [x0, #1248]
	str x1, [x0, #5832]
	ldr x1, [x0, #1256]
	str x1, [x0, #5840]
	ldr x1, [x0, #1264]
	str x1, [x0, #5848]
	ldr x1, [x0, #1272]
	str x1, [x0, #5856]
	ldr x1, [x0, #1280]
	str x1, [x0, #5864]
	str xzr, [x0, #5872]
	str xzr, [x0, #5880]
	str xzr, [x0, #5888]
	movz x1, #128, lsl #16
	str x1, [x0, #5896]
	str xzr, [x0, #5904]
	str xzr, [x0, #5912]
	str xzr, [x0, #5920]
	str xzr, [x0, #5928]
	str xzr, [x0, #5936]
	movz x1, #1, lsl #0
	str x1, [x0, #5944]
	mov v29.d[0], x30
	bl {vg_inv9}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2512, lsl #0
	movz x2, #1072, lsl #0
	movz x3, #2152, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	mov v29.d[0], x30
	movz x1, #2584, lsl #0
	movz x2, #2512, lsl #0
	movz x3, #352, lsl #0
	bl {vg_p521_mul_mod_p}
	umov x30, v29.d[0]
	movz x7, #0, lsl #0
	ldr x1, [x0, #2368]
	ldr x2, [x0, #136]
	subs x16, x1, x2
	ldr x1, [x0, #2376]
	ldr x2, [x0, #144]
	sbcs x16, x1, x2
	ldr x1, [x0, #2384]
	ldr x2, [x0, #152]
	sbcs x16, x1, x2
	ldr x1, [x0, #2392]
	ldr x2, [x0, #160]
	sbcs x16, x1, x2
	ldr x1, [x0, #2400]
	ldr x2, [x0, #168]
	sbcs x16, x1, x2
	ldr x1, [x0, #2408]
	ldr x2, [x0, #176]
	sbcs x16, x1, x2
	ldr x1, [x0, #2416]
	ldr x2, [x0, #184]
	sbcs x16, x1, x2
	ldr x1, [x0, #2424]
	ldr x2, [x0, #192]
	sbcs x16, x1, x2
	ldr x1, [x0, #2432]
	ldr x2, [x0, #200]
	sbcs x16, x1, x2
	sbc x2, x7, x7
	add x4, x2, #0
	movz x7, #0, lsl #0
	ldr x1, [x0, #2368]
	ldr x2, [x0, #2376]
	orr x1, x1, x2
	ldr x2, [x0, #2384]
	orr x1, x1, x2
	ldr x2, [x0, #2392]
	orr x1, x1, x2
	ldr x2, [x0, #2400]
	orr x1, x1, x2
	ldr x2, [x0, #2408]
	orr x1, x1, x2
	ldr x2, [x0, #2416]
	orr x1, x1, x2
	ldr x2, [x0, #2424]
	orr x1, x1, x2
	ldr x2, [x0, #2432]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	and x2, x2, x4
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	movz x7, #0, lsl #0
	ldr x1, [x0, #1216]
	ldr x2, [x0, #1224]
	orr x1, x1, x2
	ldr x2, [x0, #1232]
	orr x1, x1, x2
	ldr x2, [x0, #1240]
	orr x1, x1, x2
	ldr x2, [x0, #1248]
	orr x1, x1, x2
	ldr x2, [x0, #1256]
	orr x1, x1, x2
	ldr x2, [x0, #1264]
	orr x1, x1, x2
	ldr x2, [x0, #1272]
	orr x1, x1, x2
	ldr x2, [x0, #1280]
	orr x1, x1, x2
	subs x16, x7, x1
	sbc x2, x7, x7
	ldr x1, [x0, #3232]
	and x1, x1, x2
	str x1, [x0, #3232]
	ldr x3, [x0, #3232]
	ldr x1, [x0, #2584]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #58
	str x1, [x17, #0]
	ldr x1, [x0, #2592]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #50
	str x1, [x17, #0]
	ldr x1, [x0, #2600]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #42
	str x1, [x17, #0]
	ldr x1, [x0, #2608]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #34
	str x1, [x17, #0]
	ldr x1, [x0, #2616]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #26
	str x1, [x17, #0]
	ldr x1, [x0, #2624]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #18
	str x1, [x17, #0]
	ldr x1, [x0, #2632]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #10
	str x1, [x17, #0]
	ldr x1, [x0, #2640]
	and x1, x1, x3
	rev x1, x1
	add x17, x20, #2
	str x1, [x17, #0]
	ldr x1, [x0, #2648]
	and x1, x1, x3
	lsr x2, x1, #8
	strb w2, [x20, #0]
	strb w1, [x20, #1]
	ldp x19, x20, [x0, #0]
	ldp x21, x22, [x0, #16]
	ldp x23, x24, [x0, #32]
	ldp x25, x30, [x0, #48]
	movz x1, #1, lsl #0
	and x0, x3, x1
	dup v25.2d, x30
	umov x30, v21.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
