// The functions of `src/internal/vg_keccak_f1600_x2half_x1_sha3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600_x2half_x1_sha3:
	umov x17, v31.d[0]
	str x30, [x17, #40]
	adrp x16, {VG_KECCAK_RC}
	add x16, x16, {VG_KECCAK_RC}
	ldr q31, [x16, #0]
	str q31, [x17, #64]
	ldr q31, [x16, #16]
	str q31, [x17, #80]
	ldr q31, [x16, #32]
	str q31, [x17, #112]
	ldr q31, [x16, #48]
	str q31, [x17, #128]
	ldr q31, [x16, #64]
	str q31, [x17, #160]
	ldr q31, [x16, #80]
	str q31, [x17, #176]
	ldr q31, [x16, #96]
	str q31, [x17, #208]
	ldr q31, [x16, #112]
	str q31, [x17, #224]
	ldr q31, [x16, #128]
	str q31, [x17, #256]
	ldr q31, [x16, #144]
	str q31, [x17, #272]
	ldr q31, [x16, #160]
	str q31, [x17, #304]
	ldr q31, [x16, #176]
	str q31, [x17, #320]
	ldr x16, [x17, #32]
	cbz x16, 20f
	adrp x16, {VG_KECCAK_RC}
	add x16, x16, {VG_KECCAK_RC}
	ldr q31, [x16, #96]
	str q31, [x17, #48]
	ldr q31, [x16, #112]
	str q31, [x17, #96]
	ldr q31, [x16, #128]
	str q31, [x17, #144]
	ldr q31, [x16, #144]
	str q31, [x17, #192]
	ldr q31, [x16, #160]
	str q31, [x17, #240]
	ldr q31, [x16, #176]
	str q31, [x17, #288]
	b 21f
20:
	adrp x16, {VG_KECCAK_RC}
	add x16, x16, {VG_KECCAK_RC}
	ldr q31, [x16, #0]
	str q31, [x17, #48]
	ldr q31, [x16, #16]
	str q31, [x17, #96]
	ldr q31, [x16, #32]
	str q31, [x17, #144]
	ldr q31, [x16, #48]
	str q31, [x17, #192]
	ldr q31, [x16, #64]
	str q31, [x17, #240]
	ldr q31, [x16, #80]
	str q31, [x17, #288]
21:
	add x30, x17, #0
	movz x16, #6, lsl #0
	str x16, [x30, #32]
22:
	eor x16, x1, x6, ror #44
	str x1, [x30, #8]
	eor3 v28.16b, v3.16b, v8.16b, v13.16b
	eor x17, x0, x5, ror #36
	eor x16, x16, x11, ror #51
	str x11, [x30, #16]
	eor3 v29.16b, v4.16b, v9.16b, v14.16b
	eor3 v25.16b, v0.16b, v5.16b, v10.16b
	eor x16, x16, x19, ror #18
	eor3 v25.16b, v25.16b, v15.16b, v20.16b
	str x19, [x30, #0]
	eor x17, x17, x10, ror #8
	eor x1, x3, x8, ror #36
	eor3 v27.16b, v2.16b, v7.16b, v12.16b
	eor x17, x17, x15, ror #4
	eor x11, x4, x9, ror #15
	eor x1, x1, x13, ror #33
	eor x19, x2, x7, ror #15
	eor x19, x19, x12, ror #48
	eor3 v29.16b, v29.16b, v19.16b, v24.16b
	str x24, [x30, #24]
	eor x19, x19, x20, ror #56
	eor3 v26.16b, v1.16b, v6.16b, v11.16b
	eor x11, x11, x14, ror #48
	eor x16, x16, x24, ror #63
	eor x11, x11, x22, ror #10
	eor x1, x1, x21, ror #8
	eor x11, x11, x27, ror #14
	eor x19, x19, x25, ror #12
	eor x17, x17, x23, ror #33
	eor x24, x11, x16, ror #14
	eor x1, x1, x26, ror #33
	eor x5, x5, x24, ror #59
	eor x16, x16, x1, ror #17
	eor x1, x1, x17, ror #63
	eor3 v27.16b, v27.16b, v17.16b, v22.16b
	eor x25, x25, x16, ror #3
	eor3 v26.16b, v26.16b, v16.16b, v21.16b
	eor x17, x17, x19, ror #30
	eor x19, x19, x11, ror #63
	eor x11, x6, x17, ror #38
	rax1 v30.2d, v29.2d, v26.2d
	eor3 v28.16b, v28.16b, v18.16b, v23.16b
	eor x10, x10, x24, ror #23
	eor x26, x26, x19, ror #62
	eor x23, x23, x24, ror #62
	rax1 v26.2d, v26.2d, v28.2d
	eor x9, x9, x1, ror #18
	eor x27, x27, x1, ror #19
	xar v15.2d, v15.2d, v30.2d, #23
	eor x3, x3, x19, ror #31
	eor x12, x12, x16, ror #31
	rax1 v28.2d, v28.2d, v25.2d
	xar v19.2d, v19.2d, v28.2d, #56
	eor x0, x0, x24, ror #31
	bic x6, x0, x27, ror #31
	eor x21, x21, x19, ror #23
	eor x20, x20, x16, ror #23
	eor x15, x15, x24, ror #27
	bic x24, x21, x12, ror #49
	eor x13, x13, x19, ror #62
	eor x2, x2, x16, ror #15
	eor x6, x6, x21, ror #51
	eor x7, x7, x16
	bic x16, x27, x21, ror #20
	eor x8, x8, x19, ror #59
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x0, x0, x16, ror #36
	eor x12, x11, x24, ror #5
	rax1 v25.2d, v25.2d, v27.2d
	rax1 v27.2d, v27.2d, v29.2d
	xar v10.2d, v10.2d, v30.2d, #61
	ldr x11, [x30, #0]
	eor x22, x22, x1, ror #23
	bic x19, x10, x9, ror #21
	eor x19, x3, x19, ror #33
	bic x16, x9, x3, ror #10
	bic x24, x3, x25, ror #10
	eor x11, x11, x17
	xar v12.2d, v12.2d, v26.2d, #21
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	eor x25, x24, x11, ror #47
	eor x14, x14, x1, ror #49
	eor x4, x4, x1, ror #33
	ldr x11, [x30, #8]
	eor x11, x11, x17, ror #18
	xar v24.2d, v24.2d, v28.2d, #50
	eor x10, x16, x10, ror #23
	bic x1, x23, x22, ror #18
	bic x24, x13, x7, ror #32
	eor x1, x1, x13, ror #57
	bic x16, x22, x13, ror #39
	xar v7.2d, v7.2d, v26.2d, #58
	bic x13, x11, x23, ror #34
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	xar v2.2d, v2.2d, v26.2d, #2
	bic x16, x7, x11, ror #5
	xar v5.2d, v5.2d, v30.2d, #28
	eor x7, x24, x11, ror #37
	bic x11, x5, x4, ror #4
	eor x23, x23, x16, ror #25
	eor v0.16b, v0.16b, v30.16b
	str x0, [x30, #0]
	xar v29.2d, v6.2d, v25.2d, #20
	ldr x24, [x30, #16]
	str x12, [x30, #8]
	xar v17.2d, v17.2d, v26.2d, #49
	xar v31.2d, v18.2d, v27.2d, #43
	bic x16, x26, x20, ror #31
	eor x24, x24, x17, ror #31
	eor x11, x26, x11, ror #23
	bic x0, x4, x26, ror #37
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	eor x4, x20, x0, ror #60
	str x22, [x30, #16]
	bic x0, x20, x24, ror #15
	eor x5, x5, x0, ror #8
	ldr x0, [x30, #0]
	xar v22.2d, v22.2d, v26.2d, #3
	eor x20, x24, x16, ror #18
	ldr x16, [x30, #24]
	bic v18.16b, v29.16b, v0.16b
	eor v18.16b, v18.16b, v24.16b
	str x0, [x30, #0]
	eor x16, x16, x17, ror #19
	xar v9.2d, v9.2d, v28.2d, #44
	bic x17, x8, x2, ror #52
	bic x24, x15, x14, ror #13
	eor x24, x8, x24, ror #46
	str x24, [x30, #24]
	bic x0, x14, x8, ror #5
	bic x8, x16, x15, ror #48
	bic v6.16b, v0.16b, v24.16b
	eor x8, x8, x14, ror #61
	bcax v0.16b, v0.16b, v12.16b, v29.16b
	eor x14, x2, x0, ror #7
	bic x0, x2, x16, ror #10
	eor x15, x0, x15, ror #58
	eor x2, x17, x16, ror #62
	ldr x16, [x30, #64]
	bcax v24.16b, v12.16b, v24.16b, v31.16b
	ldr x0, [x30, #0]
	xar v14.2d, v14.2d, v28.2d, #25
	eor x0, x0, x16
	bcax v12.16b, v29.16b, v31.16b, v12.16b
	eor x16, x12, x3, ror #44
	str x5, [x30, #0]
	eor x17, x0, x19, ror #36
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	eor x22, x21, x9, ror #15
	eor x5, x27, x10, ror #15
	eor x12, x6, x25, ror #36
	xar v29.2d, v16.2d, v25.2d, #19
	eor x17, x17, x7, ror #8
	eor x17, x17, x26, ror #4
	eor x17, x17, x14, ror #33
	eor x16, x16, x24, ror #63
	eor x22, x22, x23, ror #48
	eor v6.16b, v6.16b, v31.16b
	eor x5, x5, x1, ror #48
	eor x22, x22, x11, ror #10
	xar v31.2d, v3.2d, v27.2d, #36
	xar v4.2d, v4.2d, v28.2d, #37
	eor x12, x12, x13, ror #33
	bcax v3.16b, v9.16b, v29.16b, v10.16b
	bcax v16.16b, v31.16b, v10.16b, v9.16b
	eor x12, x12, x4, ror #8
	eor x5, x5, x20, ror #56
	bcax v9.16b, v22.16b, v9.16b, v31.16b
	eor x22, x22, x2, ror #14
	eor x24, x22, x16, ror #14
	eor x5, x5, x8, ror #12
	eor x12, x12, x15, ror #33
	eor x16, x16, x12, ror #17
	eor x12, x12, x17, ror #63
	bcax v10.16b, v10.16b, v22.16b, v29.16b
	eor x17, x17, x5, ror #30
	eor x5, x5, x22, ror #63
	eor x4, x4, x5, ror #23
	bcax v22.16b, v29.16b, v31.16b, v22.16b
	eor x27, x27, x16, ror #15
	eor x1, x1, x16, ror #31
	xar v20.2d, v20.2d, v30.2d, #46
	eor x19, x19, x24, ror #59
	xar v29.2d, v1.2d, v25.2d, #63
	eor x20, x20, x16, ror #23
	eor x22, x3, x17, ror #38
	eor x0, x0, x24, ror #31
	eor x26, x26, x24, ror #27
	eor x14, x14, x24, ror #62
	eor x6, x6, x5, ror #31
	eor x9, x9, x12, ror #18
	eor x7, x7, x24, ror #23
	eor x23, x23, x12, ror #49
	xar v31.2d, v13.2d, v27.2d, #39
	eor x11, x11, x12, ror #23
	bcax v1.16b, v31.16b, v20.16b, v19.16b
	eor x2, x2, x12, ror #19
	eor x10, x10, x16
	eor x13, x13, x5, ror #62
	eor x15, x15, x5, ror #62
	eor x21, x21, x12, ror #33
	bcax v13.16b, v19.16b, v29.16b, v20.16b
	bic x3, x0, x2, ror #31
	eor x3, x3, x4, ror #51
	eor x8, x8, x16, ror #3
	bic x24, x4, x1, ror #49
	eor x25, x25, x5, ror #59
	bcax v20.16b, v20.16b, v7.16b, v29.16b
	bcax v19.16b, v7.16b, v19.16b, v31.16b
	bic x16, x2, x4, ror #20
	bic x4, x22, x0, ror #18
	eor x4, x2, x4, ror #15
	eor x2, x16, x1, ror #5
	bic x16, x1, x22, ror #10
	eor x0, x0, x16, ror #36
	bic x5, x7, x9, ror #21
	bcax v7.16b, v29.16b, v31.16b, v7.16b
	xar v31.2d, v23.2d, v27.2d, #8
	eor x1, x22, x24, ror #5
	ldr x22, [x30, #0]
	bic x24, x6, x8, ror #10
	str x0, [x30, #0]
	eor x22, x22, x17
	eor x5, x6, x5, ror #33
	bic x16, x9, x6, ror #10
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	xar v29.2d, v11.2d, v25.2d, #54
	bic x16, x8, x22, ror #37
	eor x8, x24, x22, ror #47
	bic x12, x14, x11, ror #18
	eor x7, x16, x7, ror #23
	bic x16, x11, x13, ror #39
	ldr x22, [x30, #8]
	bcax v11.16b, v31.16b, v5.16b, v4.16b
	bic x24, x13, x10, ror #32
	bcax v23.16b, v4.16b, v29.16b, v5.16b
	bcax v4.16b, v17.16b, v4.16b, v31.16b
	eor x12, x12, x13, ror #57
	eor x22, x22, x17, ror #18
	bcax v5.16b, v5.16b, v17.16b, v29.16b
	bic x13, x22, x14, ror #34
	eor x13, x11, x13, ror #12
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	bic x0, x21, x15, ror #37
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	ldr x24, [x30, #16]
	xar v31.2d, v8.2d, v27.2d, #9
	xar v29.2d, v21.2d, v25.2d, #62
	eor x14, x14, x16, ror #25
	bic x16, x15, x20, ror #31
	bcax v8.16b, v14.16b, v29.16b, v15.16b
	eor x24, x24, x17, ror #31
	bcax v21.16b, v31.16b, v15.16b, v14.16b
	bic x22, x19, x21, ror #4
	bcax v14.16b, v2.16b, v14.16b, v31.16b
	bcax v15.16b, v15.16b, v2.16b, v29.16b
	eor x22, x15, x22, ror #23
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x0, ror #60
	str x11, [x30, #16]
	bic x0, x20, x24, ror #15
	eor x19, x19, x0, ror #8
	eor3 v26.16b, v12.16b, v3.16b, v19.16b
	ldr x0, [x30, #0]
	eor x20, x24, x16, ror #18
	ldr x16, [x30, #24]
	eor x16, x16, x17, ror #19
	bic x24, x26, x23, ror #13
	eor x24, x25, x24, ror #46
	bic x17, x25, x27, ror #52
	str x0, [x30, #0]
	bic x0, x23, x25, ror #5
	bic x25, x16, x26, ror #48
	bcax v2.16b, v29.16b, v31.16b, v2.16b
	eor x25, x25, x23, ror #61
	ldr q31, [x30, #48]
	eor x23, x27, x0, ror #7
	eor3 v28.16b, v6.16b, v22.16b, v13.16b
	bic x0, x27, x16, ror #10
	eor x27, x17, x16, ror #62
	eor x26, x0, x26, ror #58
	ldr x0, [x30, #0]
	ldr x16, [x30, #72]
	eor x0, x0, x16
	eor x16, x1, x6, ror #44
	eor x16, x16, x11, ror #51
	str x1, [x30, #8]
	eor x1, x3, x8, ror #36
	trn1 v31.2d, v31.2d, v31.2d
	str x19, [x30, #0]
	eor x16, x16, x19, ror #18
	eor x11, x4, x9, ror #15
	str x24, [x30, #24]
	eor v0.16b, v0.16b, v31.16b
	eor x17, x0, x5, ror #36
	eor x16, x16, x24, ror #63
	eor x19, x2, x7, ror #15
	eor3 v27.16b, v24.16b, v10.16b, v1.16b
	eor x11, x11, x14, ror #48
	eor x19, x19, x12, ror #48
	eor x1, x1, x13, ror #33
	eor x11, x11, x22, ror #10
	eor x19, x19, x20, ror #56
	eor3 v29.16b, v18.16b, v9.16b, v20.16b
	eor x1, x1, x21, ror #8
	eor x17, x17, x10, ror #8
	eor x11, x11, x27, ror #14
	eor3 v27.16b, v27.16b, v17.16b, v8.16b
	eor x24, x11, x16, ror #14
	eor3 v26.16b, v26.16b, v5.16b, v21.16b
	eor3 v28.16b, v28.16b, v4.16b, v15.16b
	eor3 v29.16b, v29.16b, v11.16b, v2.16b
	eor3 v25.16b, v0.16b, v16.16b, v7.16b
	rax1 v30.2d, v29.2d, v26.2d
	eor x1, x1, x26, ror #33
	eor x19, x19, x25, ror #12
	eor x17, x17, x15, ror #4
	eor x16, x16, x1, ror #17
	eor x0, x0, x24, ror #31
	eor x17, x17, x23, ror #33
	eor x20, x20, x16, ror #23
	eor x1, x1, x17, ror #63
	eor x14, x14, x1, ror #49
	eor3 v25.16b, v25.16b, v23.16b, v14.16b
	eor x12, x12, x16, ror #31
	eor x27, x27, x1, ror #19
	eor x7, x7, x16
	eor x23, x23, x24, ror #62
	eor x17, x17, x19, ror #30
	eor x4, x4, x1, ror #33
	eor x19, x19, x11, ror #63
	eor x22, x22, x1, ror #23
	rax1 v26.2d, v26.2d, v28.2d
	eor x11, x6, x17, ror #38
	eor x5, x5, x24, ror #59
	eor x25, x25, x16, ror #3
	eor x13, x13, x19, ror #62
	rax1 v28.2d, v28.2d, v25.2d
	xar v17.2d, v17.2d, v26.2d, #49
	xar v9.2d, v9.2d, v28.2d, #44
	eor x21, x21, x19, ror #23
	eor x10, x10, x24, ror #23
	eor x2, x2, x16, ror #15
	xar v2.2d, v2.2d, v28.2d, #50
	bic x16, x27, x21, ror #20
	eor x8, x8, x19, ror #59
	rax1 v25.2d, v25.2d, v27.2d
	eor x15, x15, x24, ror #27
	eor x9, x9, x1, ror #18
	bic x24, x21, x12, ror #49
	xar v20.2d, v20.2d, v28.2d, #25
	eor x3, x3, x19, ror #31
	eor x26, x26, x19, ror #62
	bic x19, x10, x9, ror #21
	bic x6, x0, x27, ror #31
	eor x6, x6, x21, ror #51
	bic x21, x11, x0, ror #18
	eor x21, x27, x21, ror #15
	xar v24.2d, v24.2d, v26.2d, #2
	eor x27, x16, x12, ror #5
	bic x16, x12, x11, ror #10
	eor x0, x0, x16, ror #36
	bic x16, x9, x3, ror #10
	eor x19, x3, x19, ror #33
	eor x12, x11, x24, ror #5
	bic x24, x3, x25, ror #10
	ldr x11, [x30, #0]
	bic x1, x23, x22, ror #18
	eor x11, x11, x17
	bic x3, x11, x10, ror #50
	eor x3, x9, x3, ror #57
	eor x9, x25, x16, ror #44
	bic x16, x25, x11, ror #37
	rax1 v27.2d, v27.2d, v29.2d
	xar v8.2d, v8.2d, v26.2d, #3
	xar v18.2d, v18.2d, v28.2d, #37
	eor x25, x24, x11, ror #47
	eor x10, x16, x10, ror #23
	bic x16, x22, x13, ror #39
	xar v7.2d, v7.2d, v30.2d, #61
	xar v14.2d, v14.2d, v30.2d, #46
	bic x24, x13, x7, ror #32
	ldr x11, [x30, #8]
	eor x1, x1, x13, ror #57
	eor x11, x11, x17, ror #18
	bic x13, x11, x23, ror #34
	str x0, [x30, #0]
	eor x13, x22, x13, ror #12
	eor x22, x16, x7, ror #7
	bic x16, x7, x11, ror #5
	bic x0, x4, x26, ror #37
	eor x7, x24, x11, ror #37
	ldr x24, [x30, #16]
	eor x24, x24, x17, ror #31
	eor x23, x23, x16, ror #25
	xar v1.2d, v1.2d, v26.2d, #21
	bic x11, x5, x4, ror #4
	bic x16, x26, x20, ror #31
	eor x11, x26, x11, ror #23
	bic x26, x24, x5, ror #41
	eor x26, x4, x26, ror #19
	str x12, [x30, #8]
	eor x4, x20, x0, ror #60
	eor v0.16b, v0.16b, v30.16b
	bic x0, x20, x24, ror #15
	eor x5, x5, x0, ror #8
	eor x20, x24, x16, ror #18
	xar v29.2d, v3.2d, v25.2d, #20
	ldr x0, [x30, #0]
	ldr x16, [x30, #24]
	str x0, [x30, #0]
	eor x16, x16, x17, ror #19
	xar v31.2d, v4.2d, v27.2d, #43
	bic x24, x15, x14, ror #13
	xar v11.2d, v11.2d, v28.2d, #56
	bic x0, x14, x8, ror #5
	bic x17, x8, x2, ror #52
	eor x24, x8, x24, ror #46
	bic x8, x16, x15, ror #48
	bic v3.16b, v0.16b, v2.16b
	eor x8, x8, x14, ror #61
	eor x14, x2, x0, ror #7
	bic v4.16b, v29.16b, v0.16b
	bic x0, x2, x16, ror #10
	eor v3.16b, v3.16b, v31.16b
	eor x15, x0, x15, ror #58
	eor x2, x17, x16, ror #62
	eor v4.16b, v4.16b, v2.16b
	ldr x16, [x30, #80]
	ldr x0, [x30, #0]
	bcax v0.16b, v0.16b, v1.16b, v29.16b
	eor x0, x0, x16
	bcax v2.16b, v1.16b, v2.16b, v31.16b
	eor x16, x12, x3, ror #44
	str x5, [x30, #0]
	eor x16, x16, x22, ror #51
	eor x16, x16, x5, ror #18
	xar v23.2d, v23.2d, v30.2d, #23
	eor x17, x0, x19, ror #36
	str x24, [x30, #24]
	eor x17, x17, x7, ror #8
	eor x5, x27, x10, ror #15
	eor x12, x6, x25, ror #36
	bcax v1.16b, v29.16b, v31.16b, v1.16b
	eor x5, x5, x1, ror #48
	xar v10.2d, v10.2d, v26.2d, #58
	eor x12, x12, x13, ror #33
	eor x5, x5, x20, ror #56
	eor x5, x5, x8, ror #12
	xar v31.2d, v6.2d, v27.2d, #36
	xar v29.2d, v5.2d, v25.2d, #19
	eor x17, x17, x26, ror #4
	str x22, [x30, #16]
	eor x22, x21, x9, ror #15
	eor x22, x22, x23, ror #48
	eor x22, x22, x11, ror #10
	eor x16, x16, x24, ror #63
	eor x22, x22, x2, ror #14
	eor x12, x12, x4, ror #8
	bcax v6.16b, v9.16b, v29.16b, v7.16b
	bcax v5.16b, v31.16b, v7.16b, v9.16b
	eor x24, x22, x16, ror #14
	eor x12, x12, x15, ror #33
	eor x16, x16, x12, ror #17
	bcax v7.16b, v7.16b, v8.16b, v29.16b
	eor x7, x7, x24, ror #23
	eor x17, x17, x14, ror #33
	eor x12, x12, x17, ror #63
	eor x17, x17, x5, ror #30
	eor x14, x14, x24, ror #62
	eor x5, x5, x22, ror #63
	eor x22, x3, x17, ror #38
	eor x9, x9, x12, ror #18
	bcax v9.16b, v8.16b, v9.16b, v31.16b
	bcax v8.16b, v29.16b, v31.16b, v8.16b
	eor x0, x0, x24, ror #31
	eor x20, x20, x16, ror #23
	eor x6, x6, x5, ror #31
	eor x21, x21, x12, ror #33
	eor x11, x11, x12, ror #23
	eor x26, x26, x24, ror #27
	xar v29.2d, v12.2d, v25.2d, #63
	xar v31.2d, v13.2d, v27.2d, #39
	eor x19, x19, x24, ror #59
	bcax v13.16b, v11.16b, v29.16b, v14.16b
	eor x2, x2, x12, ror #19
	bic x3, x0, x2, ror #31
	eor x27, x27, x16, ror #15
	eor x10, x10, x16
	eor x1, x1, x16, ror #31
	eor x4, x4, x5, ror #23
	eor x23, x23, x12, ror #49
	bic x24, x4, x1, ror #49
	eor x8, x8, x16, ror #3
	bic x16, x2, x4, ror #20
	eor x3, x3, x4, ror #51
	bic x4, x22, x0, ror #18
	bcax v12.16b, v31.16b, v14.16b, v11.16b
	eor x15, x15, x5, ror #62
	eor x4, x2, x4, ror #15
	eor x13, x13, x5, ror #62
	eor x2, x16, x1, ror #5
	bcax v14.16b, v14.16b, v10.16b, v29.16b
	eor x25, x25, x5, ror #59
	xar v16.2d, v16.2d, v30.2d, #28
	bcax v11.16b, v10.16b, v11.16b, v31.16b
	bic x16, x1, x22, ror #10
	bic x5, x7, x9, ror #21
	eor x1, x22, x24, ror #5
	bcax v10.16b, v29.16b, v31.16b, v10.16b
	eor x5, x6, x5, ror #33
	xar v29.2d, v19.2d, v25.2d, #54
	eor x0, x0, x16, ror #36
	ldr x22, [x30, #0]
	eor x22, x22, x17
	bic x24, x6, x8, ror #10
	bic x16, x9, x6, ror #10
	bic x6, x22, x7, ror #50
	eor x6, x9, x6, ror #57
	eor x9, x8, x16, ror #44
	bic x12, x14, x11, ror #18
	bic x16, x8, x22, ror #37
	xar v31.2d, v15.2d, v27.2d, #8
	eor x7, x16, x7, ror #23
	eor x8, x24, x22, ror #47
	bic x24, x13, x10, ror #32
	bic x16, x11, x13, ror #39
	ldr x22, [x30, #8]
	bcax v15.16b, v18.16b, v29.16b, v16.16b
	eor x22, x22, x17, ror #18
	eor x12, x12, x13, ror #57
	bic x13, x22, x14, ror #34
	bcax v19.16b, v31.16b, v16.16b, v18.16b
	bcax v18.16b, v17.16b, v18.16b, v31.16b
	bcax v16.16b, v16.16b, v17.16b, v29.16b
	eor x13, x11, x13, ror #12
	eor x11, x16, x10, ror #7
	bic x16, x10, x22, ror #5
	eor x10, x24, x22, ror #37
	bcax v17.16b, v29.16b, v31.16b, v17.16b
	ldr x24, [x30, #16]
	bic x22, x19, x21, ror #4
	xar v31.2d, v22.2d, v27.2d, #9
	eor x14, x14, x16, ror #25
	eor x22, x15, x22, ror #23
	str x0, [x30, #0]
	xar v29.2d, v21.2d, v25.2d, #62
	bic x0, x21, x15, ror #37
	bcax v21.16b, v31.16b, v23.16b, v20.16b
	bic x16, x15, x20, ror #31
	eor x24, x24, x17, ror #31
	bic x15, x24, x19, ror #41
	eor x15, x21, x15, ror #19
	eor x21, x20, x0, ror #60
	bcax v22.16b, v20.16b, v29.16b, v23.16b
	bic x0, x20, x24, ror #15
	bcax v23.16b, v23.16b, v24.16b, v29.16b
	eor x20, x24, x16, ror #18
	ldr x16, [x30, #24]
	eor x19, x19, x0, ror #8
	ldr x0, [x30, #0]
	bic x24, x26, x23, ror #13
	bcax v20.16b, v24.16b, v20.16b, v31.16b
	bcax v24.16b, v29.16b, v31.16b, v24.16b
	str x0, [x30, #0]
	eor x16, x16, x17, ror #19
	bic x0, x23, x25, ror #5
	bic x17, x25, x27, ror #52
	eor x24, x25, x24, ror #46
	bic x25, x16, x26, ror #48
	eor x25, x25, x23, ror #61
	ldr q31, [x30, #48]
	eor x23, x27, x0, ror #7
	bic x0, x27, x16, ror #10
	eor x27, x17, x16, ror #62
	eor x26, x0, x26, ror #58
	ldr x0, [x30, #0]
	ldr x16, [x30, #88]
	eor x0, x0, x16
	trn2 v31.2d, v31.2d, v31.2d
	eor v0.16b, v0.16b, v31.16b
	ldr x16, [x30, #32]
	sub x16, x16, #1
	str x16, [x30, #80]
	add x30, x30, #48
	cbnz x16, 22b
	sub x17, x30, #288
	ldr x30, [x17, #40]
	ret
	.p2align 6
