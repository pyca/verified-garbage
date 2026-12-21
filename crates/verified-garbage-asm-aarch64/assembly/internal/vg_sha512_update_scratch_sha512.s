// The functions of `src/internal/vg_sha512_update_scratch_sha512.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha512_update_scratch_sha512:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x4, #640]
	str x20, [x4, #648]
	str x21, [x4, #656]
	str x22, [x4, #664]
	str x23, [x4, #672]
	str x24, [x4, #680]
	add x19, x0, #0
	add x20, x4, #0
	add x21, x2, #0
	add x22, x3, #0
	movz x9, #127, lsl #0
	and x23, x1, x9
	cbz x22, 20f
21:
	movz x10, #0, lsl #0
	cbz x23, 22f
	movz x11, #128, lsl #0
	sub x11, x11, x23
	lsr x9, x22, #7
	cbz x9, 24f
	b 25f
24:
	add x9, x22, x23
	lsr x9, x9, #7
	cbz x9, 26f
	b 27f
26:
	add x11, x22, #0
27:
25:
	sub x22, x22, x11
	lsr x13, x11, #3
	cbz x13, 28f
29:
	ldr x9, [x21, #0]
	add x12, x19, x23
	str x9, [x12, #64]
	add x21, x21, #8
	add x23, x23, #8
	sub x11, x11, #8
	lsr x13, x11, #3
	cbnz x13, 29b
28:
	cbz x11, 210f
211:
	ldrb w9, [x21, #0]
	add x12, x19, x23
	strb w9, [x12, #64]
	add x21, x21, #1
	add x23, x23, #1
	sub x11, x11, #1
	cbnz x11, 211b
210:
	sub x9, x23, #128
	cbz x9, 212f
	b 213f
212:
	add x1, x19, #64
	movz x23, #0, lsl #0
	movz x10, #1, lsl #0
213:
	b 23f
22:
	lsr x9, x22, #7
	cbz x9, 214f
	add x1, x21, #0
	lsr x10, x22, #7
	lsl x9, x10, #7
	add x21, x21, x9
	sub x22, x22, x9
	b 215f
214:
	movz x11, #128, lsl #0
	sub x11, x11, x23
	lsr x9, x22, #7
	cbz x9, 216f
	b 217f
216:
	add x9, x22, x23
	lsr x9, x9, #7
	cbz x9, 218f
	b 219f
218:
	add x11, x22, #0
219:
217:
	sub x22, x22, x11
	lsr x13, x11, #3
	cbz x13, 220f
221:
	ldr x9, [x21, #0]
	add x12, x19, x23
	str x9, [x12, #64]
	add x21, x21, #8
	add x23, x23, #8
	sub x11, x11, #8
	lsr x13, x11, #3
	cbnz x13, 221b
220:
	cbz x11, 222f
223:
	ldrb w9, [x21, #0]
	add x12, x19, x23
	strb w9, [x12, #64]
	add x21, x21, #1
	add x23, x23, #1
	sub x11, x11, #1
	cbnz x11, 223b
222:
	sub x9, x23, #128
	cbz x9, 224f
	b 225f
224:
	add x1, x19, #64
	movz x23, #0, lsl #0
	movz x10, #1, lsl #0
225:
215:
23:
	cbz x10, 226f
	add x0, x19, #0
	add x2, x10, #0
	add x3, x20, #0
	bl {vg_sha512_compress_sha512}
226:
	cbnz x22, 21b
20:
	ldr x19, [x20, #640]
	ldr x21, [x20, #656]
	ldr x22, [x20, #664]
	ldr x23, [x20, #672]
	ldr x24, [x20, #680]
	ldr x20, [x20, #648]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
