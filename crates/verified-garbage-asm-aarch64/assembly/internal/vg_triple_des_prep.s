// The functions of `src/internal/vg_triple_des_prep.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_prep:
	str x19, [x15, #384]
	str x20, [x15, #392]
	str x21, [x15, #400]
	str x22, [x15, #408]
	str x23, [x15, #416]
	str x24, [x15, #424]
	str x25, [x15, #432]
	str x26, [x15, #440]
	str x27, [x15, #448]
	movz x6, #5427, lsl #0
	movk x6, #4656, lsl #16
	movk x6, #36, lsl #32
	movk x6, #801, lsl #48
	movz x7, #7483, lsl #0
	movk x7, #6712, lsl #16
	movk x7, #2092, lsl #32
	movk x7, #2857, lsl #48
	mov v5.d[0], x6
	mov v5.d[1], x7
	movz x6, #63, lsl #0
	dup v6.16b, w6
	movz x6, #0, lsl #0
	movk x6, #16576, lsl #16
	movk x6, #49216, lsl #32
	movk x6, #32896, lsl #48
	dup v7.2d, x6
	add x6, x14, #0
	add x7, x15, #0
	movz x16, #24, lsl #0
20:
	ldr q0, [x6, #0]
	ushr v1.2d, v0.2d, #2
	ushr v2.2d, v0.2d, #4
	ushr v3.2d, v0.2d, #6
	tbl v4.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v5.16b
	and v4.16b, v4.16b, v6.16b
	eor v4.16b, v4.16b, v7.16b
	str q4, [x7, #0]
	add x6, x6, #16
	add x7, x7, #16
	sub x16, x16, #1
	cbnz x16, 20b
	movz x6, #43207, lsl #0
	movk x6, #32516, lsl #16
	movk x6, #5620, lsl #32
	movk x6, #42138, lsl #48
	movz x7, #26379, lsl #0
	movk x7, #2423, lsl #16
	movk x7, #24315, lsl #32
	movk x7, #37480, lsl #48
	mov v16.d[0], x6
	mov v16.d[1], x7
	movz x6, #17201, lsl #0
	movk x6, #34281, lsl #16
	movk x6, #27789, lsl #32
	movk x6, #56174, lsl #48
	movz x7, #55478, lsl #0
	movk x7, #46680, lsl #16
	movk x7, #47874, lsl #32
	movk x7, #24725, lsl #48
	mov v17.d[0], x6
	mov v17.d[1], x7
	movz x6, #30124, lsl #0
	movk x6, #50714, lsl #16
	movk x6, #59469, lsl #32
	movk x6, #480, lsl #48
	movz x7, #3796, lsl #0
	movk x7, #61615, lsl #16
	movk x7, #36899, lsl #32
	movk x7, #16209, lsl #48
	mov v18.d[0], x6
	mov v18.d[1], x7
	movz x6, #7415, lsl #0
	movk x6, #64356, lsl #16
	movk x6, #39762, lsl #32
	movk x6, #26525, lsl #48
	movz x7, #58169, lsl #0
	movk x7, #10435, lsl #16
	movk x7, #1950, lsl #32
	movk x7, #56362, lsl #48
	mov v19.d[0], x6
	mov v19.d[1], x7
	movz x6, #27622, lsl #0
	movk x6, #64553, lsl #16
	movk x6, #49157, lsl #32
	movk x6, #43926, lsl #48
	movz x7, #42963, lsl #0
	movk x7, #21358, lsl #16
	movk x7, #7546, lsl #32
	movk x7, #38593, lsl #48
	mov v20.d[0], x6
	mov v20.d[1], x7
	movz x6, #38188, lsl #0
	movk x6, #179, lsl #16
	movk x6, #31058, lsl #32
	movk x6, #20221, lsl #48
	movz x7, #53917, lsl #0
	movk x7, #15360, lsl #16
	movk x7, #12009, lsl #32
	movk x7, #57630, lsl #48
	mov v21.d[0], x6
	mov v21.d[1], x7
	movz x6, #64513, lsl #0
	movk x6, #3270, lsl #16
	movk x6, #4018, lsl #32
	movk x6, #29054, lsl #48
	movz x7, #12878, lsl #0
	movk x7, #61337, lsl #16
	movk x7, #49397, lsl #32
	movk x7, #6952, lsl #48
	mov v22.d[0], x6
	mov v22.d[1], x7
	movz x6, #26617, lsl #0
	movk x6, #56092, lsl #16
	movk x6, #41613, lsl #32
	movk x6, #40083, lsl #48
	movz x7, #18533, lsl #0
	movk x7, #41330, lsl #16
	movk x7, #38658, lsl #32
	movk x7, #29935, lsl #48
	mov v23.d[0], x6
	mov v23.d[1], x7
	movz x6, #40684, lsl #0
	movk x6, #54031, lsl #16
	movk x6, #26298, lsl #32
	movk x6, #7413, lsl #48
	movz x7, #31105, lsl #0
	movk x7, #60984, lsl #16
	movk x7, #33110, lsl #32
	movk x7, #26018, lsl #48
	mov v24.d[0], x6
	mov v24.d[1], x7
	movz x6, #22532, lsl #0
	movk x6, #11745, lsl #16
	movk x6, #57619, lsl #32
	movk x6, #55884, lsl #48
	movz x7, #1270, lsl #0
	movk x7, #45915, lsl #16
	movk x7, #15177, lsl #32
	movk x7, #34495, lsl #48
	mov v25.d[0], x6
	mov v25.d[1], x7
	movz x6, #25763, lsl #0
	movk x6, #16376, lsl #16
	movk x6, #4311, lsl #32
	movk x6, #59457, lsl #48
	movz x7, #41754, lsl #0
	movk x7, #17830, lsl #16
	movk x7, #57324, lsl #32
	movk x7, #37407, lsl #48
	mov v26.d[0], x6
	mov v26.d[1], x7
	movz x6, #38783, lsl #0
	movk x6, #55300, lsl #16
	movk x6, #3428, lsl #32
	movk x6, #30650, lsl #48
	movz x7, #23053, lsl #0
	movk x7, #11489, lsl #16
	movk x7, #41107, lsl #32
	movk x7, #60248, lsl #48
	mov v27.d[0], x6
	mov v27.d[1], x7
	movz x6, #51534, lsl #0
	movk x6, #22193, lsl #16
	movk x6, #59172, lsl #32
	movk x6, #11690, lsl #48
	movz x7, #7355, lsl #0
	movk x7, #53590, lsl #16
	movk x7, #21460, lsl #32
	movk x7, #41673, lsl #48
	mov v28.d[0], x6
	mov v28.d[1], x7
	movz x6, #44597, lsl #0
	movk x6, #25548, lsl #16
	movk x6, #7121, lsl #32
	movk x6, #56383, lsl #48
	movz x7, #8267, lsl #0
	movk x7, #49056, lsl #16
	movk x7, #50222, lsl #32
	movk x7, #14419, lsl #48
	mov v29.d[0], x6
	mov v29.d[1], x7
	movz x6, #14419, lsl #0
	movk x6, #57692, lsl #16
	movk x6, #40867, lsl #32
	movk x6, #53961, lsl #48
	movz x7, #972, lsl #0
	movk x7, #7207, lsl #16
	movk x7, #42047, lsl #32
	movk x7, #28600, lsl #48
	mov v30.d[0], x6
	mov v30.d[1], x7
	movz x6, #55200, lsl #0
	movk x6, #4027, lsl #16
	movk x6, #17468, lsl #32
	movk x6, #43462, lsl #48
	movz x7, #63574, lsl #0
	movk x7, #25177, lsl #16
	movk x7, #13251, lsl #32
	movk x7, #56356, lsl #48
	mov v31.d[0], x6
	mov v31.d[1], x7
	movz x6, #64, lsl #0
	dup v4.16b, w6
	movz x6, #128, lsl #0
	dup v5.16b, w6
	movz x6, #192, lsl #0
	dup v6.16b, w6
	movz x19, #0, lsl #0
	movk x19, #16, lsl #32
	movk x19, #32, lsl #48
	movz x20, #8208, lsl #0
	movk x20, #2064, lsl #16
	movk x20, #4096, lsl #32
	movk x20, #512, lsl #48
	movz x21, #1026, lsl #0
	movk x21, #288, lsl #32
	movk x21, #256, lsl #48
	movz x22, #2080, lsl #0
	movk x22, #1282, lsl #16
	movk x22, #2048, lsl #32
	movk x22, #8198, lsl #48
	movz x23, #0, lsl #0
	movk x23, #4, lsl #16
	movz x24, #0, lsl #0
	movk x24, #2048, lsl #48
	movz x25, #257, lsl #0
	movk x25, #512, lsl #16
	movk x25, #1032, lsl #32
	movk x25, #8, lsl #48
	movz x26, #0, lsl #0
	movk x26, #8201, lsl #16
	movk x26, #4096, lsl #48
	movz x27, #4608, lsl #0
	movk x27, #4096, lsl #16
	movk x27, #517, lsl #32
	movk x27, #1, lsl #48
	movz x0, #4, lsl #0
	movk x0, #32, lsl #16
	movk x0, #1024, lsl #48
	movz x8, #8, lsl #0
	movk x8, #8194, lsl #32
	movk x8, #16, lsl #48
	ret
	.p2align 6
