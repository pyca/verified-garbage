// The functions of `src/internal/vg_mlkem768_keygen_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_keygen_matrix_core:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x24, [x3, #11808]
	str x25, [x3, #11816]
	str x26, [x3, #11824]
	str x27, [x3, #11832]
	str x30, [x3, #11840]
	str x2, [x3, #11848]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x3, #0
	movz x24, #1, lsl #0
	movz x9, #3, lsl #0
	strb w9, [x27, #920]
	add x0, x27, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	str x30, [x27, #800]
	add x2, x25, #0
	ldr x9, [x2, #0]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	add x2, x25, #8
	ldr x9, [x2, #0]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	add x2, x25, #16
	ldr x9, [x2, #0]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	add x2, x25, #24
	ldr x9, [x2, #0]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	add x2, x27, #920
	ldrb w9, [x2, #0]
	ldrb w10, [x27, #32]
	eor x9, x9, x10
	strb w9, [x27, #32]
	ldrb w9, [x27, #33]
	movz x10, #6, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #33]
	ldrb w9, [x27, #71]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #71]
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x27, #0]
	add x2, x27, #840
	str x9, [x2, #0]
	ldr x9, [x27, #8]
	add x2, x27, #848
	str x9, [x2, #0]
	ldr x9, [x27, #16]
	add x2, x27, #856
	str x9, [x2, #0]
	ldr x9, [x27, #24]
	add x2, x27, #864
	str x9, [x2, #0]
	ldr x9, [x27, #32]
	add x2, x27, #880
	str x9, [x2, #0]
	ldr x9, [x27, #40]
	add x2, x27, #888
	str x9, [x2, #0]
	ldr x9, [x27, #48]
	add x2, x27, #896
	str x9, [x2, #0]
	ldr x9, [x27, #56]
	add x2, x27, #904
	str x9, [x2, #0]
	ldr x30, [x27, #800]
	add x2, x27, #1056
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #0, lsl #0
	movz x10, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	add x1, x27, #880
	movz x2, #7936, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_block}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #10720, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_out}
	ldr x30, [x19, #1664]
	add x1, x27, #880
	movz x2, #7937, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_block}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #10888, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_out}
	ldr x30, [x19, #1664]
	add x1, x27, #880
	movz x2, #7938, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_block}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #11056, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_out}
	ldr x30, [x19, #1664]
	add x21, x27, #3648
	movz x23, #4192, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 20f
	b 21f
20:
	bl {vg_mlkem_extra_pair_w16}
21:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x27, #1056
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #2, lsl #0
	movz x10, #256, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	ldr x9, [x27, #840]
	str x9, [x27, #0]
	ldr x9, [x27, #848]
	str x9, [x27, #8]
	ldr x9, [x27, #856]
	str x9, [x27, #16]
	ldr x9, [x27, #864]
	str x9, [x27, #24]
	movz x9, #514, lsl #0
	movk x9, #31, lsl #16
	str x9, [x27, #32]
	movz x9, #0, lsl #0
	str x9, [x27, #40]
	movz x9, #0, lsl #0
	str x9, [x27, #48]
	movz x9, #0, lsl #0
	str x9, [x27, #56]
	movz x9, #0, lsl #0
	str x9, [x27, #64]
	movz x9, #0, lsl #0
	str x9, [x27, #72]
	movz x9, #0, lsl #0
	str x9, [x27, #80]
	movz x9, #0, lsl #0
	str x9, [x27, #88]
	movz x9, #0, lsl #0
	str x9, [x27, #96]
	movz x9, #0, lsl #0
	str x9, [x27, #104]
	movz x9, #0, lsl #0
	str x9, [x27, #112]
	movz x9, #0, lsl #0
	str x9, [x27, #120]
	movz x9, #0, lsl #0
	str x9, [x27, #128]
	movz x9, #0, lsl #0
	str x9, [x27, #136]
	movz x9, #0, lsl #0
	str x9, [x27, #144]
	movz x9, #0, lsl #0
	str x9, [x27, #152]
	movz x9, #32768, lsl #48
	str x9, [x27, #160]
	movz x9, #0, lsl #0
	str x9, [x27, #168]
	movz x9, #0, lsl #0
	str x9, [x27, #176]
	movz x9, #0, lsl #0
	str x9, [x27, #184]
	movz x9, #0, lsl #0
	str x9, [x27, #192]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #8000, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_xof_out}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #8168, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_xof_out}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #8336, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_xof_out}
	ldr x30, [x19, #1664]
	movz x21, #4736, lsl #0
	add x21, x27, x21
	movz x23, #5280, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 22f
	b 23f
22:
	bl {vg_mlkem_extra_pair_w16}
23:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	movz x0, #10720, lsl #0
	add x0, x27, x0
	movz x1, #8544, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #8544, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #10888, lsl #0
	add x0, x27, x0
	movz x1, #9088, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #9088, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #11056, lsl #0
	add x0, x27, x0
	movz x1, #9632, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #9632, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	add x2, x27, #1056
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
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
	ldr x6, [x27, #880]
	dup v0.2d, x6
	str q0, [x19, #0]
	ldr x6, [x27, #888]
	dup v0.2d, x6
	str q0, [x19, #16]
	ldr x6, [x27, #896]
	dup v0.2d, x6
	str q0, [x19, #32]
	ldr x6, [x27, #904]
	dup v0.2d, x6
	str q0, [x19, #48]
	movz x6, #7939, lsl #0
	movz x7, #7940, lsl #0
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x19, #64]
	movz x6, #32768, lsl #48
	dup v0.2d, x6
	str q0, [x19, #256]
	add x20, x19, #400
	add x21, x19, #528
	add x1, x19, #768
	add x1, x1, #768
	str x30, [x1, #128]
	add x0, x19, #0
	ldr x16, [sp, #16]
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
	add x0, x19, #400
	movz x1, #13728, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #13728, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	add x0, x19, #528
	movz x1, #14272, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #14272, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	ldr x1, [x27, #11848]
	movz x0, #8544, lsl #0
	add x0, x27, x0
	add x1, x1, #0
	bl {vg_mlkem_encode12}
	ldr x1, [x27, #11848]
	movz x0, #9088, lsl #0
	add x0, x27, x0
	add x1, x1, #384
	bl {vg_mlkem_encode12}
	ldr x1, [x27, #11848]
	movz x0, #9632, lsl #0
	add x0, x27, x0
	add x1, x1, #768
	bl {vg_mlkem_encode12}
	movz x0, #10720, lsl #0
	add x0, x27, x0
	movz x9, #3329, lsl #0
	movz x10, #55259, lsl #0
	movk x10, #9, lsl #16
	dup v16.4s, w9
	dup v17.4s, w10
	adrp x3, {VG_MLKEM_GAMMA}
	add x3, x3, {VG_MLKEM_GAMMA}
	movz x11, #16, lsl #0
	movz x12, #0, lsl #0
24:
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	add x1, x27, #3648
	movz x2, #8544, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #4192, lsl #0
	add x1, x27, x1
	movz x2, #9088, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #4736, lsl #0
	add x1, x27, x1
	movz x2, #9632, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	ldr q18, [x3, #0]
	ldr q28, [x3, #16]
	sqdmulh v24.4s, v22.4s, v17.4s
	mls v22.4s, v24.4s, v16.4s
	mla v21.4s, v22.4s, v18.4s
	sqdmulh v24.4s, v21.4s, v17.4s
	mls v21.4s, v24.4s, v16.4s
	sub v24.4s, v21.4s, v16.4s
	umin v21.4s, v21.4s, v24.4s
	sqdmulh v24.4s, v23.4s, v17.4s
	mls v23.4s, v24.4s, v16.4s
	sub v24.4s, v23.4s, v16.4s
	umin v23.4s, v23.4s, v24.4s
	sqdmulh v24.4s, v26.4s, v17.4s
	mls v26.4s, v24.4s, v16.4s
	mla v25.4s, v26.4s, v28.4s
	sqdmulh v24.4s, v25.4s, v17.4s
	mls v25.4s, v24.4s, v16.4s
	sub v24.4s, v25.4s, v16.4s
	umin v25.4s, v25.4s, v24.4s
	sqdmulh v24.4s, v27.4s, v17.4s
	mls v27.4s, v24.4s, v16.4s
	sub v24.4s, v27.4s, v16.4s
	umin v27.4s, v27.4s, v24.4s
	uzp1 v0.8h, v21.8h, v25.8h
	uzp1 v1.8h, v23.8h, v27.8h
	zip1 v2.8h, v0.8h, v1.8h
	zip2 v3.8h, v0.8h, v1.8h
	str q2, [x0, #0]
	str q3, [x0, #16]
	add x0, x0, #32
	add x3, x3, #32
	add x12, x12, #32
	sub x11, x11, #1
	cbnz x11, 24b
	movz x0, #10720, lsl #0
	add x0, x27, x0
	movz x1, #13728, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
25:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	add v2.8h, v0.8h, v1.8h
	cmhs v3.8h, v2.8h, v16.8h
	and v3.16b, v3.16b, v16.16b
	sub v2.8h, v2.8h, v3.8h
	str q2, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 25b
	movz x0, #10720, lsl #0
	add x0, x27, x0
	add x1, x26, #0
	bl {vg_mlkem_encode12}
	ldr x1, [x27, #11848]
	movz x0, #10720, lsl #0
	add x0, x27, x0
	add x1, x1, #1152
	bl {vg_mlkem_encode12}
	add x2, x27, #1056
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #257, lsl #0
	movz x10, #258, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	add x1, x27, #880
	movz x2, #7941, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_block}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x2, #11560, lsl #0
	add x2, x27, x2
	str x30, [x19, #1664]
	bl {vg_mlkem_prf_out}
	ldr x30, [x19, #1664]
	add x0, x27, #0
	movz x9, #0, lsl #0
	stp x9, x9, [x0, #0]
	stp x9, x9, [x0, #16]
	stp x9, x9, [x0, #32]
	stp x9, x9, [x0, #48]
	stp x9, x9, [x0, #64]
	stp x9, x9, [x0, #80]
	stp x9, x9, [x0, #96]
	stp x9, x9, [x0, #112]
	stp x9, x9, [x0, #128]
	stp x9, x9, [x0, #144]
	stp x9, x9, [x0, #160]
	stp x9, x9, [x0, #176]
	str x9, [x0, #192]
	add x1, x26, #0
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x26, #136
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #5824, lsl #0
	add x21, x27, x21
	movz x23, #6368, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 26f
	b 27f
26:
	bl {vg_mlkem_extra_pair_w16}
27:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	movz x0, #11560, lsl #0
	add x0, x27, x0
	movz x1, #14816, lsl #0
	add x1, x27, x1
	bl {vg_mlkem16_cbd2}
	movz x0, #14816, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	movz x0, #10720, lsl #0
	add x0, x27, x0
	movz x9, #3329, lsl #0
	movz x10, #55259, lsl #0
	movk x10, #9, lsl #16
	dup v16.4s, w9
	dup v17.4s, w10
	adrp x3, {VG_MLKEM_GAMMA}
	add x3, x3, {VG_MLKEM_GAMMA}
	movz x11, #16, lsl #0
	movz x12, #0, lsl #0
28:
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movz x1, #5280, lsl #0
	add x1, x27, x1
	movz x2, #8544, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #5824, lsl #0
	add x1, x27, x1
	movz x2, #9088, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #6368, lsl #0
	add x1, x27, x1
	movz x2, #9632, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	ldr q18, [x3, #0]
	ldr q28, [x3, #16]
	sqdmulh v24.4s, v22.4s, v17.4s
	mls v22.4s, v24.4s, v16.4s
	mla v21.4s, v22.4s, v18.4s
	sqdmulh v24.4s, v21.4s, v17.4s
	mls v21.4s, v24.4s, v16.4s
	sub v24.4s, v21.4s, v16.4s
	umin v21.4s, v21.4s, v24.4s
	sqdmulh v24.4s, v23.4s, v17.4s
	mls v23.4s, v24.4s, v16.4s
	sub v24.4s, v23.4s, v16.4s
	umin v23.4s, v23.4s, v24.4s
	sqdmulh v24.4s, v26.4s, v17.4s
	mls v26.4s, v24.4s, v16.4s
	mla v25.4s, v26.4s, v28.4s
	sqdmulh v24.4s, v25.4s, v17.4s
	mls v25.4s, v24.4s, v16.4s
	sub v24.4s, v25.4s, v16.4s
	umin v25.4s, v25.4s, v24.4s
	sqdmulh v24.4s, v27.4s, v17.4s
	mls v27.4s, v24.4s, v16.4s
	sub v24.4s, v27.4s, v16.4s
	umin v27.4s, v27.4s, v24.4s
	uzp1 v0.8h, v21.8h, v25.8h
	uzp1 v1.8h, v23.8h, v27.8h
	zip1 v2.8h, v0.8h, v1.8h
	zip2 v3.8h, v0.8h, v1.8h
	str q2, [x0, #0]
	str q3, [x0, #16]
	add x0, x0, #32
	add x3, x3, #32
	add x12, x12, #32
	sub x11, x11, #1
	cbnz x11, 28b
	movz x0, #10720, lsl #0
	add x0, x27, x0
	movz x1, #14272, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
29:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	add v2.8h, v0.8h, v1.8h
	cmhs v3.8h, v2.8h, v16.8h
	and v3.16b, v3.16b, v16.16b
	sub v2.8h, v2.8h, v3.8h
	str q2, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 29b
	movz x0, #10720, lsl #0
	add x0, x27, x0
	add x1, x26, #384
	bl {vg_mlkem_encode12}
	ldr x1, [x27, #11848]
	movz x0, #10720, lsl #0
	add x0, x27, x0
	add x1, x1, #1536
	bl {vg_mlkem_encode12}
	add x2, x27, #1056
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #512, lsl #0
	movz x10, #513, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	add x1, x26, #272
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x26, #408
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	add x1, x26, #544
	str x30, [x19, #1664]
	bl {vg_mlkem_absorb_136}
	ldr x30, [x19, #1664]
	add x2, x19, #1536
	str x30, [x2, #128]
	add x0, x19, #0
	add x1, x27, #0
	ldr x16, [sp, #24]
	blr x16
	ldr x30, [x19, #1664]
	str x30, [x19, #1664]
	bl {vg_mlkem_squeeze_pair}
	ldr x30, [x19, #1664]
	movz x21, #6912, lsl #0
	add x21, x27, x21
	movz x23, #7456, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 210f
	b 211f
210:
	bl {vg_mlkem_extra_pair_w16}
211:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x27, #1056
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	movz x2, #8000, lsl #0
	add x2, x27, x2
	ldr q0, [x2, #0]
	str q0, [x19, #400]
	ldr q0, [x2, #16]
	str q0, [x19, #416]
	ldr q0, [x2, #32]
	str q0, [x19, #432]
	ldr q0, [x2, #48]
	str q0, [x19, #448]
	ldr q0, [x2, #64]
	str q0, [x19, #464]
	ldr q0, [x2, #80]
	str q0, [x19, #480]
	ldr q0, [x2, #96]
	str q0, [x19, #496]
	ldr q0, [x2, #112]
	str q0, [x19, #512]
	ldr q0, [x2, #128]
	str q0, [x19, #528]
	ldr q0, [x2, #144]
	str q0, [x19, #544]
	ldr q0, [x2, #160]
	str q0, [x19, #560]
	ldr q0, [x2, #176]
	str q0, [x19, #576]
	ldr q0, [x2, #192]
	str q0, [x19, #592]
	ldr q0, [x2, #208]
	str q0, [x19, #608]
	ldr q0, [x2, #224]
	str q0, [x19, #624]
	ldr q0, [x2, #240]
	str q0, [x19, #640]
	ldr q0, [x2, #256]
	str q0, [x19, #656]
	ldr q0, [x2, #272]
	str q0, [x19, #672]
	ldr q0, [x2, #288]
	str q0, [x19, #688]
	ldr q0, [x2, #304]
	str q0, [x19, #704]
	ldr q0, [x2, #320]
	str q0, [x19, #720]
	ldr q0, [x2, #336]
	str q0, [x19, #736]
	ldr q0, [x2, #352]
	str q0, [x19, #752]
	ldr q0, [x2, #368]
	str q0, [x19, #768]
	ldr q0, [x2, #384]
	str q0, [x19, #784]
	ldr q0, [x2, #400]
	str q0, [x19, #800]
	ldr q0, [x2, #416]
	str q0, [x19, #816]
	ldr q0, [x2, #432]
	str q0, [x19, #832]
	ldr q0, [x2, #448]
	str q0, [x19, #848]
	ldr q0, [x2, #464]
	str q0, [x19, #864]
	ldr q0, [x2, #480]
	str q0, [x19, #880]
	ldr q0, [x2, #496]
	str q0, [x19, #896]
	movz x9, #256, lsl #0
	movk x9, #513, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #1284, lsl #48
	dup v16.2d, x9
	movz x9, #1798, lsl #0
	movk x9, #2055, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #2826, lsl #48
	mov v16.d[1], x9
	movz x9, #4095, lsl #0
	movk x9, #4095, lsl #32
	dup v17.2d, x9
	movz x9, #4095, lsl #0
	movk x9, #4095, lsl #32
	mov v17.d[1], x9
	movz x9, #257, lsl #0
	movk x9, #258, lsl #16
	movk x9, #260, lsl #32
	movk x9, #264, lsl #48
	dup v20.2d, x9
	movz x9, #272, lsl #0
	movk x9, #288, lsl #16
	movk x9, #320, lsl #32
	movk x9, #384, lsl #48
	mov v20.d[1], x9
	movz x9, #3329, lsl #0
	dup v19.8h, w9
	movz x9, #0, lsl #0
	str x9, [x19, #1408]
	adrp x16, {VG_MLKEM_REJ_SHUFFLE}
	add x16, x16, {VG_MLKEM_REJ_SHUFFLE}
	movz x3, #8000, lsl #0
	add x3, x27, x3
	add x2, x19, #400
	movz x4, #256, lsl #0
	movz x5, #168, lsl #0
	add x15, x3, x4, lsl #1
212:
	ldr q0, [x2, #0]
	tbl v0.16b, {v0.16b}, v16.16b
	ushr v1.8h, v0.8h, #4
	bif v0.16b, v1.16b, v17.16b
	cmhi v1.8h, v19.8h, v0.8h
	and v1.16b, v1.16b, v20.16b
	addv h1, v1.8h
	umov w6, v1.s[0]
	ubfx x7, x6, #0, #8
	add x7, x16, x7, lsl #4
	ldr q2, [x7, #0]
	tbl v0.16b, {v0.16b}, v2.16b
	str q0, [x3, #0]
	lsr x6, x6, #8
	add x3, x3, x6, lsl #1
	add x2, x2, #12
	ldr q0, [x2, #0]
	tbl v0.16b, {v0.16b}, v16.16b
	ushr v1.8h, v0.8h, #4
	bif v0.16b, v1.16b, v17.16b
	cmhi v1.8h, v19.8h, v0.8h
	and v1.16b, v1.16b, v20.16b
	addv h1, v1.8h
	umov w6, v1.s[0]
	ubfx x7, x6, #0, #8
	add x7, x16, x7, lsl #4
	ldr q2, [x7, #0]
	tbl v0.16b, {v0.16b}, v2.16b
	str q0, [x3, #0]
	lsr x6, x6, #8
	add x3, x3, x6, lsl #1
	add x2, x2, #12
	sub x6, x3, x15
	asr x6, x6, #63
	sub x5, x5, #8
	and x5, x5, x6
	cbnz x5, 212b
	sub x4, x15, x3
	asr x6, x4, #63
	and x6, x6, x4
	add x3, x3, x6
	sub x4, x4, x6
	lsr x4, x4, #1
	sub x0, x4, #1
	lsr x0, x0, #63
	add x22, x0, #0
	cbz x22, 213f
	b 214f
213:
	str x22, [x19, #1848]
	str x23, [x19, #1856]
	add x2, x27, #1056
	add x19, x2, #0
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
	ldr x6, [x27, #840]
	dup v0.2d, x6
	str q0, [x19, #0]
	ldr x6, [x27, #848]
	dup v0.2d, x6
	str q0, [x19, #16]
	ldr x6, [x27, #856]
	dup v0.2d, x6
	str q0, [x19, #32]
	ldr x6, [x27, #864]
	dup v0.2d, x6
	str q0, [x19, #48]
	movz x6, #514, lsl #0
	movk x6, #31, lsl #16
	movz x7, #514, lsl #0
	movk x7, #31, lsl #16
	dup v0.2d, x6
	mov v0.d[1], x7
	str q0, [x19, #64]
	movz x6, #32768, lsl #48
	dup v0.2d, x6
	str q0, [x19, #320]
	add x20, x19, #400
	add x21, x19, #904
	movz x22, #3, lsl #0
	movz x22, #5, lsl #0
215:
	add x1, x19, #768
	add x1, x1, #768
	str x30, [x1, #128]
	add x0, x19, #0
	ldr x16, [sp, #16]
	blr x16
	ldr x30, [x19, #1664]
	ldr x6, [x19, #0]
	str x6, [x20, #0]
	ldr x6, [x19, #16]
	str x6, [x20, #8]
	ldr x6, [x19, #32]
	str x6, [x20, #16]
	ldr x6, [x19, #48]
	str x6, [x20, #24]
	ldr x6, [x19, #64]
	str x6, [x20, #32]
	ldr x6, [x19, #80]
	str x6, [x20, #40]
	ldr x6, [x19, #96]
	str x6, [x20, #48]
	ldr x6, [x19, #112]
	str x6, [x20, #56]
	ldr x6, [x19, #128]
	str x6, [x20, #64]
	ldr x6, [x19, #144]
	str x6, [x20, #72]
	ldr x6, [x19, #160]
	str x6, [x20, #80]
	ldr x6, [x19, #176]
	str x6, [x20, #88]
	ldr x6, [x19, #192]
	str x6, [x20, #96]
	ldr x6, [x19, #208]
	str x6, [x20, #104]
	ldr x6, [x19, #224]
	str x6, [x20, #112]
	ldr x6, [x19, #240]
	str x6, [x20, #120]
	ldr x6, [x19, #256]
	str x6, [x20, #128]
	ldr x6, [x19, #272]
	str x6, [x20, #136]
	ldr x6, [x19, #288]
	str x6, [x20, #144]
	ldr x6, [x19, #304]
	str x6, [x20, #152]
	ldr x6, [x19, #320]
	str x6, [x20, #160]
	add x20, x20, #168
	sub x22, x22, #1
	cbnz x22, 215b
	movz x9, #256, lsl #0
	movk x9, #513, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #1284, lsl #48
	dup v16.2d, x9
	movz x9, #1798, lsl #0
	movk x9, #2055, lsl #16
	movk x9, #2569, lsl #32
	movk x9, #2826, lsl #48
	mov v16.d[1], x9
	movz x9, #4095, lsl #0
	movk x9, #4095, lsl #32
	dup v17.2d, x9
	movz x9, #4095, lsl #0
	movk x9, #4095, lsl #32
	mov v17.d[1], x9
	movz x9, #257, lsl #0
	movk x9, #258, lsl #16
	movk x9, #260, lsl #32
	movk x9, #264, lsl #48
	dup v20.2d, x9
	movz x9, #272, lsl #0
	movk x9, #288, lsl #16
	movk x9, #320, lsl #32
	movk x9, #384, lsl #48
	mov v20.d[1], x9
	movz x9, #3329, lsl #0
	dup v19.8h, w9
	movz x9, #0, lsl #0
	str x9, [x19, #1408]
	adrp x16, {VG_MLKEM_REJ_SHUFFLE}
	add x16, x16, {VG_MLKEM_REJ_SHUFFLE}
	movz x9, #0, lsl #0
	str x9, [x19, #1240]
	movz x3, #8000, lsl #0
	add x3, x27, x3
	add x2, x19, #400
	movz x4, #256, lsl #0
	movz x5, #280, lsl #0
	add x15, x3, x4, lsl #1
216:
	ldr q0, [x2, #0]
	tbl v0.16b, {v0.16b}, v16.16b
	ushr v1.8h, v0.8h, #4
	bif v0.16b, v1.16b, v17.16b
	cmhi v1.8h, v19.8h, v0.8h
	and v1.16b, v1.16b, v20.16b
	addv h1, v1.8h
	umov w6, v1.s[0]
	ubfx x7, x6, #0, #8
	add x7, x16, x7, lsl #4
	ldr q2, [x7, #0]
	tbl v0.16b, {v0.16b}, v2.16b
	str q0, [x3, #0]
	lsr x6, x6, #8
	add x3, x3, x6, lsl #1
	add x2, x2, #12
	ldr q0, [x2, #0]
	tbl v0.16b, {v0.16b}, v16.16b
	ushr v1.8h, v0.8h, #4
	bif v0.16b, v1.16b, v17.16b
	cmhi v1.8h, v19.8h, v0.8h
	and v1.16b, v1.16b, v20.16b
	addv h1, v1.8h
	umov w6, v1.s[0]
	ubfx x7, x6, #0, #8
	add x7, x16, x7, lsl #4
	ldr q2, [x7, #0]
	tbl v0.16b, {v0.16b}, v2.16b
	str q0, [x3, #0]
	lsr x6, x6, #8
	add x3, x3, x6, lsl #1
	add x2, x2, #12
	sub x6, x3, x15
	asr x6, x6, #63
	sub x5, x5, #8
	and x5, x5, x6
	cbnz x5, 216b
	sub x4, x15, x3
	asr x6, x4, #63
	and x6, x6, x4
	add x3, x3, x6
	sub x4, x4, x6
	lsr x4, x4, #1
	sub x0, x4, #1
	lsr x0, x0, #63
	and x24, x24, x0
	cbz x4, 217f
218:
	movz x13, #0, lsl #0
	str w13, [x3, #0]
	add x3, x3, #2
	sub x4, x4, #1
	cbnz x4, 218b
217:
	ldr x22, [x19, #1848]
	ldr x23, [x19, #1856]
214:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	movz x0, #10720, lsl #0
	add x0, x27, x0
	movz x9, #3329, lsl #0
	movz x10, #55259, lsl #0
	movk x10, #9, lsl #16
	dup v16.4s, w9
	dup v17.4s, w10
	adrp x3, {VG_MLKEM_GAMMA}
	add x3, x3, {VG_MLKEM_GAMMA}
	movz x11, #16, lsl #0
	movz x12, #0, lsl #0
219:
	movi v21.2d, #0
	movi v22.2d, #0
	movi v23.2d, #0
	movi v25.2d, #0
	movi v26.2d, #0
	movi v27.2d, #0
	movz x1, #6912, lsl #0
	add x1, x27, x1
	movz x2, #8544, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #7456, lsl #0
	add x1, x27, x1
	movz x2, #9088, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	movz x1, #8000, lsl #0
	add x1, x27, x1
	movz x2, #9632, lsl #0
	add x2, x27, x2
	add x1, x1, x12
	add x2, x2, x12
	ldr q0, [x1, #0]
	ldr q1, [x1, #16]
	ldr q4, [x2, #0]
	ldr q5, [x2, #16]
	uzp1 v6.8h, v0.8h, v1.8h
	uzp2 v7.8h, v0.8h, v1.8h
	uzp1 v19.8h, v4.8h, v5.8h
	uzp2 v20.8h, v4.8h, v5.8h
	umlal v21.4s, v6.4h, v19.4h
	umlal2 v25.4s, v6.8h, v19.8h
	umlal v22.4s, v7.4h, v20.4h
	umlal2 v26.4s, v7.8h, v20.8h
	umlal v23.4s, v6.4h, v20.4h
	umlal2 v27.4s, v6.8h, v20.8h
	umlal v23.4s, v7.4h, v19.4h
	umlal2 v27.4s, v7.8h, v19.8h
	ldr q18, [x3, #0]
	ldr q28, [x3, #16]
	sqdmulh v24.4s, v22.4s, v17.4s
	mls v22.4s, v24.4s, v16.4s
	mla v21.4s, v22.4s, v18.4s
	sqdmulh v24.4s, v21.4s, v17.4s
	mls v21.4s, v24.4s, v16.4s
	sub v24.4s, v21.4s, v16.4s
	umin v21.4s, v21.4s, v24.4s
	sqdmulh v24.4s, v23.4s, v17.4s
	mls v23.4s, v24.4s, v16.4s
	sub v24.4s, v23.4s, v16.4s
	umin v23.4s, v23.4s, v24.4s
	sqdmulh v24.4s, v26.4s, v17.4s
	mls v26.4s, v24.4s, v16.4s
	mla v25.4s, v26.4s, v28.4s
	sqdmulh v24.4s, v25.4s, v17.4s
	mls v25.4s, v24.4s, v16.4s
	sub v24.4s, v25.4s, v16.4s
	umin v25.4s, v25.4s, v24.4s
	sqdmulh v24.4s, v27.4s, v17.4s
	mls v27.4s, v24.4s, v16.4s
	sub v24.4s, v27.4s, v16.4s
	umin v27.4s, v27.4s, v24.4s
	uzp1 v0.8h, v21.8h, v25.8h
	uzp1 v1.8h, v23.8h, v27.8h
	zip1 v2.8h, v0.8h, v1.8h
	zip2 v3.8h, v0.8h, v1.8h
	str q2, [x0, #0]
	str q3, [x0, #16]
	add x0, x0, #32
	add x3, x3, #32
	add x12, x12, #32
	sub x11, x11, #1
	cbnz x11, 219b
	movz x0, #10720, lsl #0
	add x0, x27, x0
	movz x1, #14816, lsl #0
	add x1, x27, x1
	movz x9, #3329, lsl #0
	dup v16.8h, w9
	movz x11, #32, lsl #0
220:
	ldr q0, [x0, #0]
	ldr q1, [x1, #0]
	add v2.8h, v0.8h, v1.8h
	cmhs v3.8h, v2.8h, v16.8h
	and v3.16b, v3.16b, v16.16b
	sub v2.8h, v2.8h, v3.8h
	str q2, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x11, x11, #1
	cbnz x11, 220b
	movz x0, #10720, lsl #0
	add x0, x27, x0
	add x1, x26, #768
	bl {vg_mlkem_encode12}
	ldr x1, [x27, #11848]
	movz x0, #10720, lsl #0
	add x0, x27, x0
	add x1, x1, #1920
	bl {vg_mlkem_encode12}
	ldr x10, [x27, #11848]
	ldr x9, [x27, #840]
	str x9, [x26, #1152]
	ldr x9, [x27, #848]
	str x9, [x26, #1160]
	ldr x9, [x27, #856]
	str x9, [x26, #1168]
	ldr x9, [x27, #864]
	str x9, [x26, #1176]
	ldr x9, [x27, #840]
	str x9, [x10, #2304]
	ldr x9, [x27, #848]
	str x9, [x10, #2312]
	ldr x9, [x27, #856]
	str x9, [x10, #2320]
	ldr x9, [x27, #864]
	str x9, [x10, #2328]
	ldr x9, [x26, #680]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	ldr x9, [x26, #688]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	ldr x9, [x26, #696]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	ldr x9, [x26, #704]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	ldr x9, [x26, #712]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	ldr x9, [x26, #720]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	ldr x9, [x26, #728]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	ldr x9, [x26, #736]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldr x9, [x26, #744]
	ldr x10, [x27, #64]
	eor x9, x9, x10
	str x9, [x27, #64]
	ldr x9, [x26, #752]
	ldr x10, [x27, #72]
	eor x9, x9, x10
	str x9, [x27, #72]
	ldr x9, [x26, #760]
	ldr x10, [x27, #80]
	eor x9, x9, x10
	str x9, [x27, #80]
	ldr x9, [x26, #768]
	ldr x10, [x27, #88]
	eor x9, x9, x10
	str x9, [x27, #88]
	ldr x9, [x26, #776]
	ldr x10, [x27, #96]
	eor x9, x9, x10
	str x9, [x27, #96]
	ldr x9, [x26, #784]
	ldr x10, [x27, #104]
	eor x9, x9, x10
	str x9, [x27, #104]
	ldr x9, [x26, #792]
	ldr x10, [x27, #112]
	eor x9, x9, x10
	str x9, [x27, #112]
	ldr x9, [x26, #800]
	ldr x10, [x27, #120]
	eor x9, x9, x10
	str x9, [x27, #120]
	ldr x9, [x26, #808]
	ldr x10, [x27, #128]
	eor x9, x9, x10
	str x9, [x27, #128]
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x26, #816]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	ldr x9, [x26, #824]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	ldr x9, [x26, #832]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	ldr x9, [x26, #840]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	ldr x9, [x26, #848]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	ldr x9, [x26, #856]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	ldr x9, [x26, #864]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	ldr x9, [x26, #872]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldr x9, [x26, #880]
	ldr x10, [x27, #64]
	eor x9, x9, x10
	str x9, [x27, #64]
	ldr x9, [x26, #888]
	ldr x10, [x27, #72]
	eor x9, x9, x10
	str x9, [x27, #72]
	ldr x9, [x26, #896]
	ldr x10, [x27, #80]
	eor x9, x9, x10
	str x9, [x27, #80]
	ldr x9, [x26, #904]
	ldr x10, [x27, #88]
	eor x9, x9, x10
	str x9, [x27, #88]
	ldr x9, [x26, #912]
	ldr x10, [x27, #96]
	eor x9, x9, x10
	str x9, [x27, #96]
	ldr x9, [x26, #920]
	ldr x10, [x27, #104]
	eor x9, x9, x10
	str x9, [x27, #104]
	ldr x9, [x26, #928]
	ldr x10, [x27, #112]
	eor x9, x9, x10
	str x9, [x27, #112]
	ldr x9, [x26, #936]
	ldr x10, [x27, #120]
	eor x9, x9, x10
	str x9, [x27, #120]
	ldr x9, [x26, #944]
	ldr x10, [x27, #128]
	eor x9, x9, x10
	str x9, [x27, #128]
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x26, #952]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	ldr x9, [x26, #960]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	ldr x9, [x26, #968]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	ldr x9, [x26, #976]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	ldr x9, [x26, #984]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	ldr x9, [x26, #992]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	ldr x9, [x26, #1000]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	ldr x9, [x26, #1008]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldr x9, [x26, #1016]
	ldr x10, [x27, #64]
	eor x9, x9, x10
	str x9, [x27, #64]
	ldr x9, [x26, #1024]
	ldr x10, [x27, #72]
	eor x9, x9, x10
	str x9, [x27, #72]
	ldr x9, [x26, #1032]
	ldr x10, [x27, #80]
	eor x9, x9, x10
	str x9, [x27, #80]
	ldr x9, [x26, #1040]
	ldr x10, [x27, #88]
	eor x9, x9, x10
	str x9, [x27, #88]
	ldr x9, [x26, #1048]
	ldr x10, [x27, #96]
	eor x9, x9, x10
	str x9, [x27, #96]
	ldr x9, [x26, #1056]
	ldr x10, [x27, #104]
	eor x9, x9, x10
	str x9, [x27, #104]
	ldr x9, [x26, #1064]
	ldr x10, [x27, #112]
	eor x9, x9, x10
	str x9, [x27, #112]
	ldr x9, [x26, #1072]
	ldr x10, [x27, #120]
	eor x9, x9, x10
	str x9, [x27, #120]
	ldr x9, [x26, #1080]
	ldr x10, [x27, #128]
	eor x9, x9, x10
	str x9, [x27, #128]
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x26, #1088]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	ldr x9, [x26, #1096]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	ldr x9, [x26, #1104]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	ldr x9, [x26, #1112]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	ldr x9, [x26, #1120]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	ldr x9, [x26, #1128]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	ldr x9, [x26, #1136]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	ldr x9, [x26, #1144]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldr x9, [x26, #1152]
	ldr x10, [x27, #64]
	eor x9, x9, x10
	str x9, [x27, #64]
	ldr x9, [x26, #1160]
	ldr x10, [x27, #72]
	eor x9, x9, x10
	str x9, [x27, #72]
	ldr x9, [x26, #1168]
	ldr x10, [x27, #80]
	eor x9, x9, x10
	str x9, [x27, #80]
	ldr x9, [x26, #1176]
	ldr x10, [x27, #88]
	eor x9, x9, x10
	str x9, [x27, #88]
	ldrb w9, [x27, #96]
	movz x10, #6, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #96]
	ldrb w9, [x27, #135]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #135]
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x10, [x27, #11848]
	ldr x9, [x27, #0]
	str x9, [x10, #2336]
	ldr x9, [x27, #8]
	str x9, [x10, #2344]
	ldr x9, [x27, #16]
	str x9, [x10, #2352]
	ldr x9, [x27, #24]
	str x9, [x10, #2360]
	ldr x9, [x25, #32]
	str x9, [x10, #2368]
	ldr x9, [x25, #40]
	str x9, [x10, #2376]
	ldr x9, [x25, #48]
	str x9, [x10, #2384]
	ldr x9, [x25, #56]
	str x9, [x10, #2392]
	ldr x3, [x27, #11848]
	cbz x24, 221f
	add x0, x3, #2400
	add x1, x27, #3648
	movz x2, #32, lsl #0
222:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 222b
	add x0, x3, #2912
	movz x1, #4192, lsl #0
	add x1, x27, x1
	movz x2, #32, lsl #0
223:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 223b
	add x0, x3, #3424
	movz x1, #4736, lsl #0
	add x1, x27, x1
	movz x2, #32, lsl #0
224:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 224b
	add x0, x3, #3936
	movz x1, #5280, lsl #0
	add x1, x27, x1
	movz x2, #32, lsl #0
225:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 225b
	movz x0, #4448, lsl #0
	add x0, x3, x0
	movz x1, #5824, lsl #0
	add x1, x27, x1
	movz x2, #32, lsl #0
226:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 226b
	movz x0, #4960, lsl #0
	add x0, x3, x0
	movz x1, #6368, lsl #0
	add x1, x27, x1
	movz x2, #32, lsl #0
227:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 227b
	movz x0, #5472, lsl #0
	add x0, x3, x0
	movz x1, #6912, lsl #0
	add x1, x27, x1
	movz x2, #32, lsl #0
228:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 228b
	movz x0, #5984, lsl #0
	add x0, x3, x0
	movz x1, #7456, lsl #0
	add x1, x27, x1
	movz x2, #32, lsl #0
229:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 229b
	movz x0, #6496, lsl #0
	add x0, x3, x0
	movz x1, #8000, lsl #0
	add x1, x27, x1
	movz x2, #32, lsl #0
230:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 230b
	str x24, [x3, #7008]
221:
	add x0, x24, #0
	ldr x30, [x27, #11840]
	ldr x24, [x27, #11808]
	ldr x25, [x27, #11816]
	ldr x26, [x27, #11824]
	ldr x27, [x27, #11832]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
