// The functions of `src/internal/vg_p384_tree_look.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p384_tree_look:
	adrp x9, {VG_P384_TREE}
	add x9, x9, {VG_P384_TREE}
	add x6, x0, #1424
	movz x7, #4, lsl #0
20:
	movz x1, #0, lsl #0
	ldr x2, [x8, #0]
	and x2, x2, #0x7f
	lsl x2, x2, #0
	orr x1, x1, x2
	ldr x2, [x8, #32]
	and x2, x2, #0x7f
	lsl x2, x2, #8
	orr x1, x1, x2
	ldr x2, [x8, #64]
	and x2, x2, #0x7f
	lsl x2, x2, #16
	orr x1, x1, x2
	ldr x2, [x8, #96]
	and x2, x2, #0x7f
	lsl x2, x2, #24
	orr x1, x1, x2
	ldr x2, [x8, #128]
	and x2, x2, #0x7f
	lsl x2, x2, #32
	orr x1, x1, x2
	ldr x2, [x8, #160]
	and x2, x2, #0x7f
	lsl x2, x2, #40
	orr x1, x1, x2
	movi v20.2d, #0
	mov v20.d[0], x1
	add x8, x8, #8
	movi v21.16b, #64
	sub v21.16b, v20.16b, v21.16b
	movz x5, #6, lsl #0
21:
	ldp q16, q17, [x9, #0]
	ldp q18, q19, [x9, #32]
	ldp q23, q24, [x9, #64]
	ldp q25, q26, [x9, #96]
	tbl v28.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v28.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	ldp q16, q17, [x9, #128]
	ldp q18, q19, [x9, #160]
	ldp q23, q24, [x9, #192]
	ldp q25, q26, [x9, #224]
	tbl v31.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v31.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	zip1 v0.16b, v28.16b, v31.16b
	ldp q16, q17, [x9, #256]
	ldp q18, q19, [x9, #288]
	ldp q23, q24, [x9, #320]
	ldp q25, q26, [x9, #352]
	tbl v28.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v28.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	ldp q16, q17, [x9, #384]
	ldp q18, q19, [x9, #416]
	ldp q23, q24, [x9, #448]
	ldp q25, q26, [x9, #480]
	tbl v31.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v31.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	zip1 v1.16b, v28.16b, v31.16b
	ldp q16, q17, [x9, #512]
	ldp q18, q19, [x9, #544]
	ldp q23, q24, [x9, #576]
	ldp q25, q26, [x9, #608]
	tbl v28.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v28.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	ldp q16, q17, [x9, #640]
	ldp q18, q19, [x9, #672]
	ldp q23, q24, [x9, #704]
	ldp q25, q26, [x9, #736]
	tbl v31.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v31.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	zip1 v2.16b, v28.16b, v31.16b
	ldp q16, q17, [x9, #768]
	ldp q18, q19, [x9, #800]
	ldp q23, q24, [x9, #832]
	ldp q25, q26, [x9, #864]
	tbl v28.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v28.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	ldp q16, q17, [x9, #896]
	ldp q18, q19, [x9, #928]
	ldp q23, q24, [x9, #960]
	ldp q25, q26, [x9, #992]
	tbl v31.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v31.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	zip1 v3.16b, v28.16b, v31.16b
	add x9, x9, #1024
	ldp q16, q17, [x9, #0]
	ldp q18, q19, [x9, #32]
	ldp q23, q24, [x9, #64]
	ldp q25, q26, [x9, #96]
	tbl v28.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v28.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	ldp q16, q17, [x9, #128]
	ldp q18, q19, [x9, #160]
	ldp q23, q24, [x9, #192]
	ldp q25, q26, [x9, #224]
	tbl v31.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v31.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	zip1 v4.16b, v28.16b, v31.16b
	ldp q16, q17, [x9, #256]
	ldp q18, q19, [x9, #288]
	ldp q23, q24, [x9, #320]
	ldp q25, q26, [x9, #352]
	tbl v28.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v28.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	ldp q16, q17, [x9, #384]
	ldp q18, q19, [x9, #416]
	ldp q23, q24, [x9, #448]
	ldp q25, q26, [x9, #480]
	tbl v31.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v31.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	zip1 v5.16b, v28.16b, v31.16b
	ldp q16, q17, [x9, #512]
	ldp q18, q19, [x9, #544]
	ldp q23, q24, [x9, #576]
	ldp q25, q26, [x9, #608]
	tbl v28.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v28.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	ldp q16, q17, [x9, #640]
	ldp q18, q19, [x9, #672]
	ldp q23, q24, [x9, #704]
	ldp q25, q26, [x9, #736]
	tbl v31.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v31.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	zip1 v6.16b, v28.16b, v31.16b
	ldp q16, q17, [x9, #768]
	ldp q18, q19, [x9, #800]
	ldp q23, q24, [x9, #832]
	ldp q25, q26, [x9, #864]
	tbl v28.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v28.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	ldp q16, q17, [x9, #896]
	ldp q18, q19, [x9, #928]
	ldp q23, q24, [x9, #960]
	ldp q25, q26, [x9, #992]
	tbl v31.16b, {v16.16b, v17.16b, v18.16b, v19.16b}, v20.16b
	tbx v31.16b, {v23.16b, v24.16b, v25.16b, v26.16b}, v21.16b
	zip1 v7.16b, v28.16b, v31.16b
	add x9, x9, #1024
	zip1 v16.8h, v0.8h, v1.8h
	zip1 v17.8h, v2.8h, v3.8h
	zip1 v18.8h, v4.8h, v5.8h
	zip1 v19.8h, v6.8h, v7.8h
	zip2 v23.8h, v0.8h, v1.8h
	zip2 v24.8h, v2.8h, v3.8h
	zip2 v25.8h, v4.8h, v5.8h
	zip2 v26.8h, v6.8h, v7.8h
	zip1 v0.4s, v16.4s, v17.4s
	zip2 v1.4s, v16.4s, v17.4s
	zip1 v2.4s, v18.4s, v19.4s
	zip2 v3.4s, v18.4s, v19.4s
	zip1 v4.4s, v23.4s, v24.4s
	zip1 v5.4s, v25.4s, v26.4s
	zip1 v16.2d, v0.2d, v2.2d
	zip2 v17.2d, v0.2d, v2.2d
	zip1 v18.2d, v1.2d, v3.2d
	zip2 v19.2d, v1.2d, v3.2d
	zip1 v23.2d, v4.2d, v5.2d
	zip2 v24.2d, v4.2d, v5.2d
	str q16, [x6, #0]
	str q17, [x6, #384]
	str q18, [x6, #768]
	str q19, [x6, #1152]
	str q23, [x6, #1536]
	str q24, [x6, #1920]
	add x6, x6, #16
	sub x5, x5, #1
	cbnz x5, 21b
	sub x7, x7, #1
	cbnz x7, 20b
	ret
	.p2align 6
