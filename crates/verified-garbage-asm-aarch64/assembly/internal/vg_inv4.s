// The functions of `src/internal/vg_inv4.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv4:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x19, [x0, #2560]
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	movz x1, #1, lsl #0
	movz x19, #10, lsl #0
	ldr x2, [x0, #2568]
	str x2, [x0, #2280]
	ldr x2, [x0, #2576]
	str x2, [x0, #2288]
	ldr x2, [x0, #2584]
	str x2, [x0, #2296]
	ldr x2, [x0, #2592]
	str x2, [x0, #2304]
	str x12, [x0, #2312]
	ldr x2, [x0, #2600]
	str x2, [x0, #2328]
	ldr x2, [x0, #2608]
	str x2, [x0, #2336]
	ldr x2, [x0, #2616]
	str x2, [x0, #2344]
	ldr x2, [x0, #2624]
	str x2, [x0, #2352]
	str x12, [x0, #2360]
	str x12, [x0, #2376]
	str x12, [x0, #2384]
	str x12, [x0, #2392]
	str x12, [x0, #2400]
	str x12, [x0, #2408]
	ldr x2, [x0, #2632]
	str x2, [x0, #2424]
	ldr x2, [x0, #2640]
	str x2, [x0, #2432]
	ldr x2, [x0, #2648]
	str x2, [x0, #2440]
	ldr x2, [x0, #2656]
	str x2, [x0, #2448]
	str x12, [x0, #2456]
	str x21, [x0, #2472]
	str x22, [x0, #2480]
	str x23, [x0, #2488]
	str x24, [x0, #2496]
	str x25, [x0, #2504]
20:
	sub x19, x19, #1
	movz x11, #1, lsl #0
	movz x12, #0, lsl #0
	ldr x2, [x0, #2280]
	ldr x3, [x0, #2328]
	movz x4, #1, lsl #0
	movz x5, #0, lsl #0
	movz x6, #0, lsl #0
	movz x7, #1, lsl #0
	mov v31.d[0], x30
	bl {vg_divsteps59}
	umov x30, v31.d[0]
	add x24, x0, #2272
	add x21, x0, #2320
	movz x22, #5, lsl #0
	mov v31.d[0], x30
	bl {vg_inv_fg}
	umov x30, v31.d[0]
	str x1, [x0, #2464]
	add x21, x0, #2416
	add x1, x0, #2568
	movz x22, #4, lsl #0
	ldr x8, [x0, #2664]
	movz x24, #2368, lsl #0
	add x0, x0, x24
	mov v31.d[0], x30
	bl {vg_inv_ab}
	umov x30, v31.d[0]
	movz x17, #2400, lsl #0
	sub x0, x0, x17
	ldr x1, [x0, #2464]
	cbnz x19, 20b
	ldr x21, [x0, #2472]
	ldr x22, [x0, #2480]
	ldr x23, [x0, #2488]
	ldr x24, [x0, #2496]
	ldr x25, [x0, #2504]
	movz x12, #0, lsl #0
	ldr x3, [x0, #2408]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2376]
	ldr x2, [x0, #2568]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2376]
	ldr x3, [x0, #2384]
	ldr x2, [x0, #2576]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2384]
	ldr x3, [x0, #2392]
	ldr x2, [x0, #2584]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2392]
	ldr x3, [x0, #2400]
	ldr x2, [x0, #2592]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2400]
	ldr x3, [x0, #2408]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2408]
	ldr x3, [x0, #2376]
	ldr x2, [x0, #2568]
	subs x3, x3, x2
	str x3, [x0, #2376]
	ldr x3, [x0, #2384]
	ldr x2, [x0, #2576]
	sbcs x3, x3, x2
	str x3, [x0, #2384]
	ldr x3, [x0, #2392]
	ldr x2, [x0, #2584]
	sbcs x3, x3, x2
	str x3, [x0, #2392]
	ldr x3, [x0, #2400]
	ldr x2, [x0, #2592]
	sbcs x3, x3, x2
	str x3, [x0, #2400]
	ldr x3, [x0, #2408]
	add x2, x12, x12
	sbcs x3, x3, x2
	str x3, [x0, #2408]
	ldr x3, [x0, #2408]
	lsr x9, x3, #63
	sub x9, x12, x9
	ldr x3, [x0, #2376]
	ldr x2, [x0, #2568]
	and x2, x2, x9
	adds x3, x3, x2
	str x3, [x0, #2376]
	ldr x3, [x0, #2384]
	ldr x2, [x0, #2576]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2384]
	ldr x3, [x0, #2392]
	ldr x2, [x0, #2584]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2392]
	ldr x3, [x0, #2400]
	ldr x2, [x0, #2592]
	and x2, x2, x9
	adcs x3, x3, x2
	str x3, [x0, #2400]
	ldr x3, [x0, #2408]
	add x2, x12, x12
	adcs x3, x3, x2
	str x3, [x0, #2408]
	str x12, [x0, #2328]
	str x12, [x0, #2336]
	str x12, [x0, #2344]
	str x12, [x0, #2352]
	movz x7, #0, lsl #0
	ldr x8, [x0, #2328]
	ldr x9, [x0, #2336]
	ldr x10, [x0, #2344]
	ldr x11, [x0, #2352]
	ldr x2, [x0, #2376]
	subs x8, x8, x2
	ldr x2, [x0, #2384]
	sbcs x9, x9, x2
	ldr x2, [x0, #2392]
	sbcs x10, x10, x2
	ldr x2, [x0, #2400]
	sbcs x11, x11, x2
	sbc x17, x7, x7
	ldr x2, [x0, #2568]
	and x2, x2, x17
	adds x8, x8, x2
	ldr x2, [x0, #2576]
	and x2, x2, x17
	adcs x9, x9, x2
	ldr x2, [x0, #2584]
	and x2, x2, x17
	adcs x10, x10, x2
	ldr x2, [x0, #2592]
	and x2, x2, x17
	adcs x11, x11, x2
	str x8, [x0, #992]
	str x9, [x0, #1000]
	str x10, [x0, #1008]
	str x11, [x0, #1016]
	movz x12, #0, lsl #0
	ldr x3, [x0, #2312]
	lsr x3, x3, #63
	sub x3, x12, x3
	ldr x1, [x0, #2376]
	ldr x2, [x0, #992]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #992]
	ldr x1, [x0, #2384]
	ldr x2, [x0, #1000]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1000]
	ldr x1, [x0, #2392]
	ldr x2, [x0, #1008]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1008]
	ldr x1, [x0, #2400]
	ldr x2, [x0, #1016]
	eor x2, x2, x1
	and x2, x2, x3
	eor x1, x1, x2
	str x1, [x0, #1016]
	ldr x19, [x0, #2560]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
