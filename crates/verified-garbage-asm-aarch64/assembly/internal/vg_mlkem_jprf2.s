// The functions of `src/internal/vg_mlkem_jprf2.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem_jprf2:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #1800]
	str x20, [x0, #1808]
	str x21, [x0, #1816]
	add x19, x0, #0
	add x20, x4, #0
	add x21, x4, #168
	ldr x9, [x1, #0]
	str x9, [x19, #0]
	ldr x9, [x1, #8]
	str x9, [x19, #16]
	ldr x9, [x1, #16]
	str x9, [x19, #32]
	ldr x9, [x1, #24]
	str x9, [x19, #48]
	add x9, x2, #0
	str x9, [x19, #64]
	movz x9, #0, lsl #0
	str x9, [x19, #80]
	movz x9, #0, lsl #0
	str x9, [x19, #96]
	movz x9, #0, lsl #0
	str x9, [x19, #112]
	movz x9, #0, lsl #0
	str x9, [x19, #128]
	movz x9, #0, lsl #0
	str x9, [x19, #144]
	movz x9, #0, lsl #0
	str x9, [x19, #160]
	movz x9, #0, lsl #0
	str x9, [x19, #176]
	movz x9, #0, lsl #0
	str x9, [x19, #192]
	movz x9, #0, lsl #0
	str x9, [x19, #208]
	movz x9, #0, lsl #0
	str x9, [x19, #224]
	movz x9, #0, lsl #0
	str x9, [x19, #240]
	movz x9, #32768, lsl #48
	str x9, [x19, #256]
	movz x9, #0, lsl #0
	str x9, [x19, #272]
	movz x9, #0, lsl #0
	str x9, [x19, #288]
	movz x9, #0, lsl #0
	str x9, [x19, #304]
	movz x9, #0, lsl #0
	str x9, [x19, #320]
	movz x9, #0, lsl #0
	str x9, [x19, #336]
	movz x9, #0, lsl #0
	str x9, [x19, #352]
	movz x9, #0, lsl #0
	str x9, [x19, #368]
	movz x9, #0, lsl #0
	str x9, [x19, #384]
	ldr x9, [x1, #0]
	str x9, [x19, #8]
	ldr x9, [x1, #8]
	str x9, [x19, #24]
	ldr x9, [x1, #16]
	str x9, [x19, #40]
	ldr x9, [x1, #24]
	str x9, [x19, #56]
	add x9, x2, #1
	str x9, [x19, #72]
	movz x9, #0, lsl #0
	str x9, [x19, #88]
	movz x9, #0, lsl #0
	str x9, [x19, #104]
	movz x9, #0, lsl #0
	str x9, [x19, #120]
	movz x9, #0, lsl #0
	str x9, [x19, #136]
	movz x9, #0, lsl #0
	str x9, [x19, #152]
	movz x9, #0, lsl #0
	str x9, [x19, #168]
	movz x9, #0, lsl #0
	str x9, [x19, #184]
	movz x9, #0, lsl #0
	str x9, [x19, #200]
	movz x9, #0, lsl #0
	str x9, [x19, #216]
	movz x9, #0, lsl #0
	str x9, [x19, #232]
	movz x9, #0, lsl #0
	str x9, [x19, #248]
	movz x9, #32768, lsl #48
	str x9, [x19, #264]
	movz x9, #0, lsl #0
	str x9, [x19, #280]
	movz x9, #0, lsl #0
	str x9, [x19, #296]
	movz x9, #0, lsl #0
	str x9, [x19, #312]
	movz x9, #0, lsl #0
	str x9, [x19, #328]
	movz x9, #0, lsl #0
	str x9, [x19, #344]
	movz x9, #0, lsl #0
	str x9, [x19, #360]
	movz x9, #0, lsl #0
	str x9, [x19, #376]
	movz x9, #0, lsl #0
	str x9, [x19, #392]
	add x1, x3, #0
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #40]
	blr x16
	ldr x30, [x19, #1664]
	ldr x6, [x19, #0]
	ldr x7, [x19, #8]
	str x6, [x20, #0]
	str x7, [x21, #0]
	ldr x6, [x19, #16]
	ldr x7, [x19, #24]
	str x6, [x20, #8]
	str x7, [x21, #8]
	ldr x6, [x19, #32]
	ldr x7, [x19, #40]
	str x6, [x20, #16]
	str x7, [x21, #16]
	ldr x6, [x19, #48]
	ldr x7, [x19, #56]
	str x6, [x20, #24]
	str x7, [x21, #24]
	ldr x6, [x19, #64]
	ldr x7, [x19, #72]
	str x6, [x20, #32]
	str x7, [x21, #32]
	ldr x6, [x19, #80]
	ldr x7, [x19, #88]
	str x6, [x20, #40]
	str x7, [x21, #40]
	ldr x6, [x19, #96]
	ldr x7, [x19, #104]
	str x6, [x20, #48]
	str x7, [x21, #48]
	ldr x6, [x19, #112]
	ldr x7, [x19, #120]
	str x6, [x20, #56]
	str x7, [x21, #56]
	ldr x6, [x19, #128]
	ldr x7, [x19, #136]
	str x6, [x20, #64]
	str x7, [x21, #64]
	ldr x6, [x19, #144]
	ldr x7, [x19, #152]
	str x6, [x20, #72]
	str x7, [x21, #72]
	ldr x6, [x19, #160]
	ldr x7, [x19, #168]
	str x6, [x20, #80]
	str x7, [x21, #80]
	ldr x6, [x19, #176]
	ldr x7, [x19, #184]
	str x6, [x20, #88]
	str x7, [x21, #88]
	ldr x6, [x19, #192]
	ldr x7, [x19, #200]
	str x6, [x20, #96]
	str x7, [x21, #96]
	ldr x6, [x19, #208]
	ldr x7, [x19, #216]
	str x6, [x20, #104]
	str x7, [x21, #104]
	ldr x6, [x19, #224]
	ldr x7, [x19, #232]
	str x6, [x20, #112]
	str x7, [x21, #112]
	ldr x6, [x19, #240]
	ldr x7, [x19, #248]
	str x6, [x20, #120]
	str x7, [x21, #120]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
