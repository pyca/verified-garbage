// The functions of `src/internal/vg_keccak_f1600_x3.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_keccak_f1600_x3:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	dup v16.2d, x19
	dup v17.2d, x20
	dup v18.2d, x21
	dup v19.2d, x22
	dup v20.2d, x23
	dup v21.2d, x24
	dup v22.2d, x25
	dup v23.2d, x26
	dup v24.2d, x27
	dup v25.2d, x30
	dup v29.2d, x0
	dup v31.2d, x1
	umov x16, v29.d[0]
	ldr x0, [x16, #0]
	ldr x1, [x16, #16]
	ror x1, x1, #18
	ldr x2, [x16, #32]
	ror x2, x2, #33
	ldr x3, [x16, #48]
	ldr x4, [x16, #64]
	ror x4, x4, #33
	ldr x5, [x16, #80]
	ror x5, x5, #28
	ldr x6, [x16, #96]
	ror x6, x6, #38
	ldr x7, [x16, #112]
	ror x7, x7, #18
	ldr x8, [x16, #128]
	ror x8, x8, #28
	ldr x9, [x16, #144]
	ror x9, x9, #18
	ldr x10, [x16, #160]
	ror x10, x10, #56
	ldr x11, [x16, #176]
	ror x11, x11, #31
	ldr x12, [x16, #192]
	ror x12, x12, #49
	ldr x13, [x16, #208]
	ror x13, x13, #31
	ldr x14, [x16, #224]
	ror x14, x14, #49
	ldr x15, [x16, #240]
	ror x15, x15, #60
	ldr x19, [x16, #256]
	ldr x20, [x16, #272]
	ror x20, x20, #41
	ldr x21, [x16, #288]
	ror x21, x21, #56
	ldr x22, [x16, #304]
	ror x22, x22, #23
	ldr x23, [x16, #320]
	ror x23, x23, #31
	ldr x24, [x16, #336]
	ror x24, x24, #19
	ldr x25, [x16, #352]
	ror x25, x25, #21
	ldr x26, [x16, #368]
	ror x26, x26, #31
	ldr x27, [x16, #384]
	ror x27, x27, #19
	adrp x30, {VG_KECCAK_RC}
	add x30, x30, {VG_KECCAK_RC}
	ldr x17, [x30, #0]
	str x17, [x16, #0]
	ldr x17, [x30, #8]
	str x17, [x16, #16]
	ldr x17, [x30, #16]
	str x17, [x16, #32]
	ldr x17, [x30, #24]
	str x17, [x16, #48]
	ldr x17, [x30, #32]
	str x17, [x16, #64]
	ldr x17, [x30, #40]
	str x17, [x16, #80]
	ldr x17, [x30, #48]
	str x17, [x16, #96]
	ldr x17, [x30, #56]
	str x17, [x16, #112]
	ldr x17, [x30, #64]
	str x17, [x16, #128]
	ldr x17, [x30, #72]
	str x17, [x16, #144]
	ldr x17, [x30, #80]
	str x17, [x16, #160]
	ldr x17, [x30, #88]
	str x17, [x16, #176]
	ldr x17, [x30, #96]
	str x17, [x16, #192]
	ldr x17, [x30, #104]
	str x17, [x16, #208]
	ldr x17, [x30, #112]
	str x17, [x16, #224]
	ldr x17, [x30, #120]
	str x17, [x16, #240]
	ldr x17, [x30, #128]
	str x17, [x16, #256]
	ldr x17, [x30, #136]
	str x17, [x16, #272]
	ldr x17, [x30, #144]
	str x17, [x16, #288]
	ldr x17, [x30, #152]
	str x17, [x16, #304]
	ldr x17, [x30, #160]
	str x17, [x16, #320]
	ldr x17, [x30, #168]
	str x17, [x16, #336]
	ldr x17, [x30, #176]
	str x17, [x16, #352]
	ldr x17, [x30, #184]
	str x17, [x16, #368]
	add x17, x16, #0
	dup v28.2d, x17
20:
	umov x16, v28.d[0]
	ldr x17, [x16, #0]
	dup v26.2d, x17
	ldr x17, [x16, #16]
	dup v30.2d, x17
	add x16, x16, #32
	dup v28.2d, x16
	bl {vg_keccak_f1600_lanes}
	umov x16, v28.d[0]
	umov x17, v29.d[0]
	add x17, x17, #384
	sub x17, x17, x16
	cbnz x17, 20b
	umov x16, v29.d[0]
	str x0, [x16, #0]
	ror x1, x1, #46
	str x1, [x16, #16]
	ror x2, x2, #31
	str x2, [x16, #32]
	str x3, [x16, #48]
	ror x4, x4, #31
	str x4, [x16, #64]
	ror x5, x5, #36
	str x5, [x16, #80]
	ror x6, x6, #26
	str x6, [x16, #96]
	ror x7, x7, #46
	str x7, [x16, #112]
	ror x8, x8, #36
	str x8, [x16, #128]
	ror x9, x9, #46
	str x9, [x16, #144]
	ror x10, x10, #8
	str x10, [x16, #160]
	ror x11, x11, #33
	str x11, [x16, #176]
	ror x12, x12, #15
	str x12, [x16, #192]
	ror x13, x13, #33
	str x13, [x16, #208]
	ror x14, x14, #15
	str x14, [x16, #224]
	ror x15, x15, #4
	str x15, [x16, #240]
	str x19, [x16, #256]
	ror x20, x20, #23
	str x20, [x16, #272]
	ror x21, x21, #8
	str x21, [x16, #288]
	ror x22, x22, #41
	str x22, [x16, #304]
	ror x23, x23, #33
	str x23, [x16, #320]
	ror x24, x24, #45
	str x24, [x16, #336]
	ror x25, x25, #43
	str x25, [x16, #352]
	ror x26, x26, #33
	str x26, [x16, #368]
	ror x27, x27, #45
	str x27, [x16, #384]
	ldr x0, [x16, #8]
	ldr x1, [x16, #24]
	ror x1, x1, #18
	ldr x2, [x16, #40]
	ror x2, x2, #33
	ldr x3, [x16, #56]
	ldr x4, [x16, #72]
	ror x4, x4, #33
	ldr x5, [x16, #88]
	ror x5, x5, #28
	ldr x6, [x16, #104]
	ror x6, x6, #38
	ldr x7, [x16, #120]
	ror x7, x7, #18
	ldr x8, [x16, #136]
	ror x8, x8, #28
	ldr x9, [x16, #152]
	ror x9, x9, #18
	ldr x10, [x16, #168]
	ror x10, x10, #56
	ldr x11, [x16, #184]
	ror x11, x11, #31
	ldr x12, [x16, #200]
	ror x12, x12, #49
	ldr x13, [x16, #216]
	ror x13, x13, #31
	ldr x14, [x16, #232]
	ror x14, x14, #49
	ldr x15, [x16, #248]
	ror x15, x15, #60
	ldr x19, [x16, #264]
	ldr x20, [x16, #280]
	ror x20, x20, #41
	ldr x21, [x16, #296]
	ror x21, x21, #56
	ldr x22, [x16, #312]
	ror x22, x22, #23
	ldr x23, [x16, #328]
	ror x23, x23, #31
	ldr x24, [x16, #344]
	ror x24, x24, #19
	ldr x25, [x16, #360]
	ror x25, x25, #21
	ldr x26, [x16, #376]
	ror x26, x26, #31
	ldr x27, [x16, #392]
	ror x27, x27, #19
	adrp x30, {VG_KECCAK_RC}
	add x30, x30, {VG_KECCAK_RC}
	ldr x17, [x30, #0]
	str x17, [x16, #8]
	ldr x17, [x30, #8]
	str x17, [x16, #24]
	ldr x17, [x30, #16]
	str x17, [x16, #40]
	ldr x17, [x30, #24]
	str x17, [x16, #56]
	ldr x17, [x30, #32]
	str x17, [x16, #72]
	ldr x17, [x30, #40]
	str x17, [x16, #88]
	ldr x17, [x30, #48]
	str x17, [x16, #104]
	ldr x17, [x30, #56]
	str x17, [x16, #120]
	ldr x17, [x30, #64]
	str x17, [x16, #136]
	ldr x17, [x30, #72]
	str x17, [x16, #152]
	ldr x17, [x30, #80]
	str x17, [x16, #168]
	ldr x17, [x30, #88]
	str x17, [x16, #184]
	ldr x17, [x30, #96]
	str x17, [x16, #200]
	ldr x17, [x30, #104]
	str x17, [x16, #216]
	ldr x17, [x30, #112]
	str x17, [x16, #232]
	ldr x17, [x30, #120]
	str x17, [x16, #248]
	ldr x17, [x30, #128]
	str x17, [x16, #264]
	ldr x17, [x30, #136]
	str x17, [x16, #280]
	ldr x17, [x30, #144]
	str x17, [x16, #296]
	ldr x17, [x30, #152]
	str x17, [x16, #312]
	ldr x17, [x30, #160]
	str x17, [x16, #328]
	ldr x17, [x30, #168]
	str x17, [x16, #344]
	ldr x17, [x30, #176]
	str x17, [x16, #360]
	ldr x17, [x30, #184]
	str x17, [x16, #376]
	add x17, x16, #8
	dup v28.2d, x17
21:
	umov x16, v28.d[0]
	ldr x17, [x16, #0]
	dup v26.2d, x17
	ldr x17, [x16, #16]
	dup v30.2d, x17
	add x16, x16, #32
	dup v28.2d, x16
	bl {vg_keccak_f1600_lanes}
	umov x16, v28.d[0]
	umov x17, v29.d[0]
	add x17, x17, #392
	sub x17, x17, x16
	cbnz x17, 21b
	umov x16, v29.d[0]
	str x0, [x16, #8]
	ror x1, x1, #46
	str x1, [x16, #24]
	ror x2, x2, #31
	str x2, [x16, #40]
	str x3, [x16, #56]
	ror x4, x4, #31
	str x4, [x16, #72]
	ror x5, x5, #36
	str x5, [x16, #88]
	ror x6, x6, #26
	str x6, [x16, #104]
	ror x7, x7, #46
	str x7, [x16, #120]
	ror x8, x8, #36
	str x8, [x16, #136]
	ror x9, x9, #46
	str x9, [x16, #152]
	ror x10, x10, #8
	str x10, [x16, #168]
	ror x11, x11, #33
	str x11, [x16, #184]
	ror x12, x12, #15
	str x12, [x16, #200]
	ror x13, x13, #33
	str x13, [x16, #216]
	ror x14, x14, #15
	str x14, [x16, #232]
	ror x15, x15, #4
	str x15, [x16, #248]
	str x19, [x16, #264]
	ror x20, x20, #23
	str x20, [x16, #280]
	ror x21, x21, #8
	str x21, [x16, #296]
	ror x22, x22, #41
	str x22, [x16, #312]
	ror x23, x23, #33
	str x23, [x16, #328]
	ror x24, x24, #45
	str x24, [x16, #344]
	ror x25, x25, #43
	str x25, [x16, #360]
	ror x26, x26, #33
	str x26, [x16, #376]
	ror x27, x27, #45
	str x27, [x16, #392]
	umov x16, v31.d[0]
	ldr x0, [x16, #0]
	ldr x1, [x16, #8]
	ror x1, x1, #18
	ldr x2, [x16, #16]
	ror x2, x2, #33
	ldr x3, [x16, #24]
	ldr x4, [x16, #32]
	ror x4, x4, #33
	ldr x5, [x16, #40]
	ror x5, x5, #28
	ldr x6, [x16, #48]
	ror x6, x6, #38
	ldr x7, [x16, #56]
	ror x7, x7, #18
	ldr x8, [x16, #64]
	ror x8, x8, #28
	ldr x9, [x16, #72]
	ror x9, x9, #18
	ldr x10, [x16, #80]
	ror x10, x10, #56
	ldr x11, [x16, #88]
	ror x11, x11, #31
	ldr x12, [x16, #96]
	ror x12, x12, #49
	ldr x13, [x16, #104]
	ror x13, x13, #31
	ldr x14, [x16, #112]
	ror x14, x14, #49
	ldr x15, [x16, #120]
	ror x15, x15, #60
	ldr x19, [x16, #128]
	ldr x20, [x16, #136]
	ror x20, x20, #41
	ldr x21, [x16, #144]
	ror x21, x21, #56
	ldr x22, [x16, #152]
	ror x22, x22, #23
	ldr x23, [x16, #160]
	ror x23, x23, #31
	ldr x24, [x16, #168]
	ror x24, x24, #19
	ldr x25, [x16, #176]
	ror x25, x25, #21
	ldr x26, [x16, #184]
	ror x26, x26, #31
	ldr x27, [x16, #192]
	ror x27, x27, #19
	adrp x30, {VG_KECCAK_RC}
	add x30, x30, {VG_KECCAK_RC}
	ldr x17, [x30, #0]
	str x17, [x16, #0]
	ldr x17, [x30, #8]
	str x17, [x16, #8]
	ldr x17, [x30, #16]
	str x17, [x16, #16]
	ldr x17, [x30, #24]
	str x17, [x16, #24]
	ldr x17, [x30, #32]
	str x17, [x16, #32]
	ldr x17, [x30, #40]
	str x17, [x16, #40]
	ldr x17, [x30, #48]
	str x17, [x16, #48]
	ldr x17, [x30, #56]
	str x17, [x16, #56]
	ldr x17, [x30, #64]
	str x17, [x16, #64]
	ldr x17, [x30, #72]
	str x17, [x16, #72]
	ldr x17, [x30, #80]
	str x17, [x16, #80]
	ldr x17, [x30, #88]
	str x17, [x16, #88]
	ldr x17, [x30, #96]
	str x17, [x16, #96]
	ldr x17, [x30, #104]
	str x17, [x16, #104]
	ldr x17, [x30, #112]
	str x17, [x16, #112]
	ldr x17, [x30, #120]
	str x17, [x16, #120]
	ldr x17, [x30, #128]
	str x17, [x16, #128]
	ldr x17, [x30, #136]
	str x17, [x16, #136]
	ldr x17, [x30, #144]
	str x17, [x16, #144]
	ldr x17, [x30, #152]
	str x17, [x16, #152]
	ldr x17, [x30, #160]
	str x17, [x16, #160]
	ldr x17, [x30, #168]
	str x17, [x16, #168]
	ldr x17, [x30, #176]
	str x17, [x16, #176]
	ldr x17, [x30, #184]
	str x17, [x16, #184]
	add x17, x16, #0
	dup v28.2d, x17
22:
	umov x16, v28.d[0]
	ldr x17, [x16, #0]
	dup v26.2d, x17
	ldr x17, [x16, #8]
	dup v30.2d, x17
	add x16, x16, #16
	dup v28.2d, x16
	bl {vg_keccak_f1600_lanes}
	umov x16, v28.d[0]
	umov x17, v31.d[0]
	add x17, x17, #192
	sub x17, x17, x16
	cbnz x17, 22b
	umov x16, v31.d[0]
	str x0, [x16, #0]
	ror x1, x1, #46
	str x1, [x16, #8]
	ror x2, x2, #31
	str x2, [x16, #16]
	str x3, [x16, #24]
	ror x4, x4, #31
	str x4, [x16, #32]
	ror x5, x5, #36
	str x5, [x16, #40]
	ror x6, x6, #26
	str x6, [x16, #48]
	ror x7, x7, #46
	str x7, [x16, #56]
	ror x8, x8, #36
	str x8, [x16, #64]
	ror x9, x9, #46
	str x9, [x16, #72]
	ror x10, x10, #8
	str x10, [x16, #80]
	ror x11, x11, #33
	str x11, [x16, #88]
	ror x12, x12, #15
	str x12, [x16, #96]
	ror x13, x13, #33
	str x13, [x16, #104]
	ror x14, x14, #15
	str x14, [x16, #112]
	ror x15, x15, #4
	str x15, [x16, #120]
	str x19, [x16, #128]
	ror x20, x20, #23
	str x20, [x16, #136]
	ror x21, x21, #8
	str x21, [x16, #144]
	ror x22, x22, #41
	str x22, [x16, #152]
	ror x23, x23, #33
	str x23, [x16, #160]
	ror x24, x24, #45
	str x24, [x16, #168]
	ror x25, x25, #43
	str x25, [x16, #176]
	ror x26, x26, #33
	str x26, [x16, #184]
	ror x27, x27, #45
	str x27, [x16, #192]
	umov x19, v16.d[0]
	umov x20, v17.d[0]
	umov x21, v18.d[0]
	umov x22, v19.d[0]
	umov x23, v20.d[0]
	umov x24, v21.d[0]
	umov x25, v22.d[0]
	umov x26, v23.d[0]
	umov x27, v24.d[0]
	umov x30, v25.d[0]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
