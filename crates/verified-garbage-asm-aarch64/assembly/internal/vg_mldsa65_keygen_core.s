// The functions of `src/internal/vg_mldsa65_keygen_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_keygen_core:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	ldr x9, [x0, #0]
	str x9, [x3, #904]
	ldr x9, [x0, #8]
	str x9, [x3, #912]
	ldr x9, [x0, #16]
	str x9, [x3, #920]
	ldr x9, [x0, #24]
	str x9, [x3, #928]
	add x0, x1, #0
	str x24, [x3, #840]
	str x25, [x3, #848]
	str x26, [x3, #856]
	str x27, [x3, #864]
	str x30, [x3, #872]
	add x25, x0, #0
	add x27, x2, #0
	add x26, x3, #0
	movz x24, #1, lsl #0
	movz x9, #6, lsl #0
	strb w9, [x26, #896]
	movz x9, #5, lsl #0
	strb w9, [x26, #897]
	add x0, x26, #0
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
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x26, #904
	movz x4, #32, lsl #0
	ldr x16, [sp, #32]
	blr x16
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x26, #896
	movz x4, #2, lsl #0
	ldr x16, [sp, #32]
	blr x16
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x4, x26, #200
	movz x3, #31, lsl #0
	ldr x16, [sp, #40]
	blr x16
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x26, #1024
	movz x4, #128, lsl #0
	ldr x16, [sp, #48]
	blr x16
	ldr x9, [x26, #1024]
	str x9, [x26, #1152]
	ldr x9, [x26, #1032]
	str x9, [x26, #1160]
	ldr x9, [x26, #1040]
	str x9, [x26, #1168]
	ldr x9, [x26, #1048]
	str x9, [x26, #1176]
	ldr x9, [x26, #1056]
	str x9, [x26, #1216]
	ldr x9, [x26, #1064]
	str x9, [x26, #1224]
	ldr x9, [x26, #1072]
	str x9, [x26, #1232]
	ldr x9, [x26, #1080]
	str x9, [x26, #1240]
	ldr x9, [x26, #1088]
	str x9, [x26, #1248]
	ldr x9, [x26, #1096]
	str x9, [x26, #1256]
	ldr x9, [x26, #1104]
	str x9, [x26, #1264]
	ldr x9, [x26, #1112]
	str x9, [x26, #1272]
	movz x9, #0, lsl #0
	strb w9, [x26, #1281]
	movi v0.2d, #0
	str q0, [x26, #2048]
	str q0, [x26, #2064]
	str q0, [x26, #2080]
	str q0, [x26, #2096]
	str q0, [x26, #2112]
	str q0, [x26, #2128]
	str q0, [x26, #2144]
	str q0, [x26, #2160]
	str q0, [x26, #2176]
	str q0, [x26, #2192]
	str q0, [x26, #2208]
	str q0, [x26, #2224]
	str q0, [x26, #2240]
	str q0, [x26, #2256]
	str q0, [x26, #2272]
	str q0, [x26, #2288]
	str q0, [x26, #2304]
	str q0, [x26, #2320]
	str q0, [x26, #2336]
	str q0, [x26, #2352]
	str q0, [x26, #2368]
	str q0, [x26, #2384]
	str q0, [x26, #2400]
	str q0, [x26, #2416]
	str q0, [x26, #2432]
	str q0, [x26, #2448]
	str q0, [x26, #2464]
	str q0, [x26, #2480]
	str q0, [x26, #2496]
	str q0, [x26, #2512]
	str q0, [x26, #2528]
	str q0, [x26, #2544]
	str q0, [x26, #2560]
	str q0, [x26, #2576]
	str q0, [x26, #2592]
	str q0, [x26, #2608]
	str q0, [x26, #2624]
	str q0, [x26, #2640]
	str q0, [x26, #2656]
	str q0, [x26, #2672]
	str q0, [x26, #2688]
	str q0, [x26, #2704]
	movz x9, #0, lsl #0
	str x9, [x26, #2720]
	movz x9, #31, lsl #0
	strb w9, [x26, #2114]
	movz x9, #128, lsl #0
	strb w9, [x26, #2183]
	movz x9, #0, lsl #0
	strb w9, [x26, #1473]
	movz x9, #0, lsl #0
	strb w9, [x26, #1539]
	add x10, x26, #1408
	ldr x9, [x26, #1216]
	str x9, [x10, #0]
	ldr x9, [x26, #1224]
	str x9, [x10, #8]
	ldr x9, [x26, #1232]
	str x9, [x10, #16]
	ldr x9, [x26, #1240]
	str x9, [x10, #24]
	ldr x9, [x26, #1248]
	str x9, [x10, #32]
	ldr x9, [x26, #1256]
	str x9, [x10, #40]
	ldr x9, [x26, #1264]
	str x9, [x10, #48]
	ldr x9, [x26, #1272]
	str x9, [x10, #56]
	add x10, x26, #1474
	ldr x9, [x26, #1216]
	str x9, [x10, #0]
	ldr x9, [x26, #1224]
	str x9, [x10, #8]
	ldr x9, [x26, #1232]
	str x9, [x10, #16]
	ldr x9, [x26, #1240]
	str x9, [x10, #24]
	ldr x9, [x26, #1248]
	str x9, [x10, #32]
	ldr x9, [x26, #1256]
	str x9, [x10, #40]
	ldr x9, [x26, #1264]
	str x9, [x10, #48]
	ldr x9, [x26, #1272]
	str x9, [x10, #56]
	add x10, x26, #2048
	ldr x9, [x26, #1216]
	str x9, [x10, #0]
	ldr x9, [x26, #1224]
	str x9, [x10, #8]
	ldr x9, [x26, #1232]
	str x9, [x10, #16]
	ldr x9, [x26, #1240]
	str x9, [x10, #24]
	ldr x9, [x26, #1248]
	str x9, [x10, #32]
	ldr x9, [x26, #1256]
	str x9, [x10, #40]
	ldr x9, [x26, #1264]
	str x9, [x10, #48]
	ldr x9, [x26, #1272]
	str x9, [x10, #56]
	movz x9, #0, lsl #0
	strb w9, [x26, #1472]
	movz x9, #1, lsl #0
	strb w9, [x26, #1538]
	movz x9, #2, lsl #0
	strb w9, [x26, #2112]
	add x0, x26, #1408
	add x1, x26, #2048
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x26, #2736
	movz x4, #2, lsl #0
	ldr x16, [sp, #16]
	blr x16
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #4096, lsl #0
	add x1, x26, x1
	add x2, x26, #2736
	movz x3, #17, lsl #0
	movz x4, #2, lsl #0
	bl {vg_mldsa_rej_bounded_parse3}
	cbz x0, 20f
	b 21f
20:
	add x0, x26, #1408
	add x1, x26, #2048
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x26, #2736
	movz x4, #4, lsl #0
	ldr x16, [sp, #16]
	blr x16
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #4096, lsl #0
	add x1, x26, x1
	add x2, x26, #2736
	movz x3, #34, lsl #0
	movz x4, #2, lsl #0
	bl {vg_mldsa_rej_bounded_parse3}
21:
	and w24, w24, w0
	add x0, x26, #2736
	add x1, x27, #128
	bl {vg_mldsa_eta4_pack3}
	movz x9, #3, lsl #0
	strb w9, [x26, #1472]
	movz x9, #4, lsl #0
	strb w9, [x26, #1538]
	movz x9, #5, lsl #0
	strb w9, [x26, #2112]
	add x0, x26, #1408
	add x1, x26, #2048
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x26, #2736
	movz x4, #2, lsl #0
	ldr x16, [sp, #16]
	blr x16
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	add x2, x26, #2736
	movz x3, #17, lsl #0
	movz x4, #2, lsl #0
	bl {vg_mldsa_rej_bounded_parse3}
	cbz x0, 22f
	b 23f
22:
	add x0, x26, #1408
	add x1, x26, #2048
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x26, #2736
	movz x4, #4, lsl #0
	ldr x16, [sp, #16]
	blr x16
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #7168, lsl #0
	add x1, x26, x1
	add x2, x26, #2736
	movz x3, #34, lsl #0
	movz x4, #2, lsl #0
	bl {vg_mldsa_rej_bounded_parse3}
23:
	and w24, w24, w0
	add x0, x26, #2736
	add x1, x27, #512
	bl {vg_mldsa_eta4_pack3}
	movz x9, #6, lsl #0
	strb w9, [x26, #1472]
	movz x9, #7, lsl #0
	strb w9, [x26, #1538]
	movz x9, #8, lsl #0
	strb w9, [x26, #2112]
	add x0, x26, #1408
	add x1, x26, #2048
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x26, #2736
	movz x4, #2, lsl #0
	ldr x16, [sp, #16]
	blr x16
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #10240, lsl #0
	add x1, x26, x1
	add x2, x26, #2736
	movz x3, #17, lsl #0
	movz x4, #2, lsl #0
	bl {vg_mldsa_rej_bounded_parse3}
	cbz x0, 24f
	b 25f
24:
	add x0, x26, #1408
	add x1, x26, #2048
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x26, #2736
	movz x4, #4, lsl #0
	ldr x16, [sp, #16]
	blr x16
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #10240, lsl #0
	add x1, x26, x1
	add x2, x26, #2736
	movz x3, #34, lsl #0
	movz x4, #2, lsl #0
	bl {vg_mldsa_rej_bounded_parse3}
25:
	and w24, w24, w0
	add x0, x26, #2736
	add x1, x27, #896
	bl {vg_mldsa_eta4_pack3}
	movz x9, #8, lsl #0
	strb w9, [x26, #1472]
	movz x9, #9, lsl #0
	strb w9, [x26, #1538]
	movz x9, #10, lsl #0
	strb w9, [x26, #2112]
	add x0, x26, #1408
	add x1, x26, #2048
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x26, #2736
	movz x4, #2, lsl #0
	ldr x16, [sp, #16]
	blr x16
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #12288, lsl #0
	add x1, x26, x1
	add x2, x26, #2736
	movz x3, #17, lsl #0
	movz x4, #2, lsl #0
	bl {vg_mldsa_rej_bounded_parse3}
	cbz x0, 26f
	b 27f
26:
	add x0, x26, #1408
	add x1, x26, #2048
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x26, #2736
	movz x4, #4, lsl #0
	ldr x16, [sp, #16]
	blr x16
	movz x0, #30720, lsl #0
	add x0, x26, x0
	movz x1, #12288, lsl #0
	add x1, x26, x1
	add x2, x26, #2736
	movz x3, #34, lsl #0
	movz x4, #2, lsl #0
	bl {vg_mldsa_rej_bounded_parse3}
27:
	and w24, w24, w0
	add x0, x26, #2736
	add x1, x27, #1152
	bl {vg_mldsa_eta4_pack3}
	add x10, x26, #1408
	ldr x9, [x26, #1152]
	str x9, [x10, #0]
	ldr x9, [x26, #1160]
	str x9, [x10, #8]
	ldr x9, [x26, #1168]
	str x9, [x10, #16]
	ldr x9, [x26, #1176]
	str x9, [x10, #24]
	add x10, x26, #1442
	ldr x9, [x26, #1152]
	str x9, [x10, #0]
	ldr x9, [x26, #1160]
	str x9, [x10, #8]
	ldr x9, [x26, #1168]
	str x9, [x10, #16]
	ldr x9, [x26, #1176]
	str x9, [x10, #24]
	add x10, x26, #1476
	ldr x9, [x26, #1152]
	str x9, [x10, #0]
	ldr x9, [x26, #1160]
	str x9, [x10, #8]
	ldr x9, [x26, #1168]
	str x9, [x10, #16]
	ldr x9, [x26, #1176]
	str x9, [x10, #24]
	ldr x9, [x26, #1024]
	str x9, [x25, #0]
	ldr x9, [x26, #1032]
	str x9, [x25, #8]
	ldr x9, [x26, #1040]
	str x9, [x25, #16]
	ldr x9, [x26, #1048]
	str x9, [x25, #24]
	ldr x9, [x26, #1024]
	str x9, [x27, #0]
	ldr x9, [x26, #1032]
	str x9, [x27, #8]
	ldr x9, [x26, #1040]
	str x9, [x27, #16]
	ldr x9, [x26, #1048]
	str x9, [x27, #24]
	ldr x9, [x26, #1120]
	str x9, [x27, #32]
	ldr x9, [x26, #1128]
	str x9, [x27, #40]
	ldr x9, [x26, #1136]
	str x9, [x27, #48]
	ldr x9, [x26, #1144]
	str x9, [x27, #56]
	movz x0, #4096, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #5120, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #6144, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #7168, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x0, #8192, lsl #0
	add x0, x26, x0
	bl {vg_mldsa_ntt_lazy}
	movz x9, #0, lsl #0
	movk x9, #1, lsl #16
	movk x9, #2, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
	movz x9, #3, lsl #0
	movk x9, #4, lsl #16
	movk x9, #256, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	cbnz w0, 29f
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
29:
	movz x9, #257, lsl #0
	movk x9, #258, lsl #16
	movk x9, #259, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	cbnz w0, 210f
	movz x1, #22528, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
210:
	movz x9, #260, lsl #0
	movk x9, #512, lsl #16
	movk x9, #513, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #25600, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	cbnz w0, 211f
	movz x1, #25600, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
211:
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	add x3, x26, #2048
	bl {vg_mldsa_dot_inverse5}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #9216, lsl #0
	add x1, x26, x1
	add x2, x25, #32
	add x3, x27, #1536
	bl {vg_mldsa_row_pack}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #21504, lsl #0
	add x1, x26, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	add x3, x26, #2048
	bl {vg_mldsa_dot_inverse5}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #10240, lsl #0
	add x1, x26, x1
	add x2, x25, #352
	add x3, x27, #1952
	bl {vg_mldsa_row_pack}
	movz x0, #16384, lsl #0
	add x0, x26, x0
	movz x1, #26624, lsl #0
	add x1, x26, x1
	movz x2, #128, lsl #0
212:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 212b
	movz x9, #514, lsl #0
	movk x9, #515, lsl #16
	movk x9, #516, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #18432, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	cbnz w0, 213f
	movz x1, #18432, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
213:
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #21504, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	cbnz w0, 214f
	movz x1, #21504, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
214:
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #1024, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #24576, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	cbnz w0, 215f
	movz x1, #24576, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
215:
	movz x9, #1025, lsl #0
	movk x9, #1026, lsl #16
	movk x9, #1027, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #27648, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	ldr x16, [sp, #24]
	blr x16
	and w24, w24, w0
	cbnz w0, 216f
	movz x1, #27648, lsl #0
	add x1, x26, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
216:
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	add x3, x26, #2048
	bl {vg_mldsa_dot_inverse5}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #11264, lsl #0
	add x1, x26, x1
	add x2, x25, #672
	add x3, x27, #2368
	bl {vg_mldsa_row_pack}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #21504, lsl #0
	add x1, x26, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	add x3, x26, #2048
	bl {vg_mldsa_dot_inverse5}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #12288, lsl #0
	add x1, x26, x1
	add x2, x25, #992
	add x3, x27, #2784
	bl {vg_mldsa_row_pack}
	movz x0, #16384, lsl #0
	add x0, x26, x0
	movz x1, #26624, lsl #0
	add x1, x26, x1
	movz x2, #256, lsl #0
217:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 217b
	movz x10, #34736, lsl #0
	add x10, x26, x10
	movz x9, #0, lsl #0
	stp x9, x9, [x10, #0]
	stp x9, x9, [x10, #16]
	stp x9, x9, [x10, #32]
	stp x9, x9, [x10, #48]
	stp x9, x9, [x10, #64]
	stp x9, x9, [x10, #80]
	stp x9, x9, [x10, #96]
	stp x9, x9, [x10, #112]
	stp x9, x9, [x10, #128]
	stp x9, x9, [x10, #144]
	stp x9, x9, [x10, #160]
	stp x9, x9, [x10, #176]
	str x9, [x10, #192]
	movz x9, #1028, lsl #0
	movk x9, #1280, lsl #16
	movk x9, #1281, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #20480, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x25, #0
	movz x4, #5, lsl #0
	ldr x16, [sp, #56]
	blr x16
	and w24, w24, w0
	cbnz w0, 218f
	movz x1, #20480, lsl #0
	add x1, x26, x1
	movz x2, #32, lsl #0
	bl {vg_mldsa_mask_polys}
218:
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	add x3, x26, #2048
	bl {vg_mldsa_dot_inverse5}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #13312, lsl #0
	add x1, x26, x1
	add x2, x25, #1312
	add x3, x27, #3200
	bl {vg_mldsa_row_pack}
	movz x0, #16384, lsl #0
	add x0, x26, x0
	movz x1, #21504, lsl #0
	add x1, x26, x1
	movz x2, #64, lsl #0
219:
	ldr q0, [x1, #0]
	str q0, [x0, #0]
	add x0, x0, #16
	add x1, x1, #16
	sub x2, x2, #1
	cbnz x2, 219b
	movz x9, #1281, lsl #0
	movk x9, #1282, lsl #16
	movk x9, #1283, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #17408, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x25, #680
	movz x4, #5, lsl #0
	ldr x16, [sp, #56]
	blr x16
	and w24, w24, w0
	cbnz w0, 220f
	movz x1, #17408, lsl #0
	add x1, x26, x1
	movz x2, #32, lsl #0
	bl {vg_mldsa_mask_polys}
220:
	movz x9, #1283, lsl #0
	movk x9, #1284, lsl #16
	movk x9, #1536, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x26, #1408
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #30720, lsl #0
	add x2, x26, x2
	add x3, x25, #1360
	movz x4, #2, lsl #0
	ldr x16, [sp, #56]
	blr x16
	and w24, w24, w0
	cbnz w0, 221f
	movz x1, #19456, lsl #0
	add x1, x26, x1
	movz x2, #32, lsl #0
	bl {vg_mldsa_mask_polys}
221:
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #16384, lsl #0
	add x1, x26, x1
	movz x2, #4096, lsl #0
	add x2, x26, x2
	add x3, x26, #2048
	bl {vg_mldsa_dot_inverse5}
	movz x0, #15360, lsl #0
	add x0, x26, x0
	movz x1, #14336, lsl #0
	add x1, x26, x1
	add x2, x25, #1632
	add x3, x27, #3616
	bl {vg_mldsa_row_pack}
	movz x10, #34736, lsl #0
	add x10, x26, x10
	ldp x6, x7, [x10, #0]
	stp x6, x7, [x26, #0]
	ldp x6, x7, [x10, #16]
	stp x6, x7, [x26, #16]
	ldp x6, x7, [x10, #32]
	stp x6, x7, [x26, #32]
	ldp x6, x7, [x10, #48]
	stp x6, x7, [x26, #48]
	ldp x6, x7, [x10, #64]
	stp x6, x7, [x26, #64]
	ldp x6, x7, [x10, #80]
	stp x6, x7, [x26, #80]
	ldp x6, x7, [x10, #96]
	stp x6, x7, [x26, #96]
	ldp x6, x7, [x10, #112]
	stp x6, x7, [x26, #112]
	ldp x6, x7, [x10, #128]
	stp x6, x7, [x26, #128]
	ldp x6, x7, [x10, #144]
	stp x6, x7, [x26, #144]
	ldp x6, x7, [x10, #160]
	stp x6, x7, [x26, #160]
	ldp x6, x7, [x10, #176]
	stp x6, x7, [x26, #176]
	ldr x6, [x10, #192]
	str x6, [x26, #192]
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x25, #1632
	movz x4, #320, lsl #0
	ldr x16, [sp, #32]
	blr x16
	add x2, x0, #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x4, x26, #200
	movz x3, #31, lsl #0
	ldr x16, [sp, #40]
	blr x16
	movz x2, #0, lsl #0
	add x0, x26, #0
	movz x1, #136, lsl #0
	add x5, x26, #200
	add x3, x27, #64
	movz x4, #64, lsl #0
	ldr x16, [sp, #48]
	blr x16
	add x0, x24, #0
	ldr x30, [x26, #872]
	ldr x24, [x26, #840]
	ldr x25, [x26, #848]
	ldr x27, [x26, #864]
	ldr x26, [x26, #856]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
