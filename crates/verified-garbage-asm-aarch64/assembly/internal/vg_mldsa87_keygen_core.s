// The functions of `src/internal/vg_mldsa87_keygen_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa87_keygen_core:
	str x24, [x3, #840]
	str x25, [x3, #848]
	str x26, [x3, #856]
	str x27, [x3, #864]
	str x28, [x3, #872]
	str x30, [x3, #880]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x2, #0
	add x28, x3, #0
	movz x24, #1, lsl #0
	movz x9, #8, lsl #0
	strb w9, [x28, #896]
	movz x9, #7, lsl #0
	strb w9, [x28, #897]
	add x0, x28, #0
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
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x5, x28, #200
	add x3, x25, #0
	movz x4, #32, lsl #0
	ldr x16, [sp, #16]
	blr x16
	add x2, x0, #0
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x5, x28, #200
	add x3, x28, #896
	movz x4, #2, lsl #0
	ldr x16, [sp, #16]
	blr x16
	add x2, x0, #0
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x4, x28, #200
	movz x3, #31, lsl #0
	ldr x16, [sp, #24]
	blr x16
	movz x2, #0, lsl #0
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x5, x28, #200
	add x3, x28, #1024
	movz x4, #128, lsl #0
	ldr x16, [sp, #32]
	blr x16
	ldr x9, [x28, #1024]
	str x9, [x28, #1152]
	ldr x9, [x28, #1032]
	str x9, [x28, #1160]
	ldr x9, [x28, #1040]
	str x9, [x28, #1168]
	ldr x9, [x28, #1048]
	str x9, [x28, #1176]
	ldr x9, [x28, #1056]
	str x9, [x28, #1216]
	ldr x9, [x28, #1064]
	str x9, [x28, #1224]
	ldr x9, [x28, #1072]
	str x9, [x28, #1232]
	ldr x9, [x28, #1080]
	str x9, [x28, #1240]
	ldr x9, [x28, #1088]
	str x9, [x28, #1248]
	ldr x9, [x28, #1096]
	str x9, [x28, #1256]
	ldr x9, [x28, #1104]
	str x9, [x28, #1264]
	ldr x9, [x28, #1112]
	str x9, [x28, #1272]
	movz x9, #0, lsl #0
	strb w9, [x28, #1281]
	add x10, x28, #1408
	ldr x9, [x28, #1152]
	str x9, [x10, #0]
	ldr x9, [x28, #1160]
	str x9, [x10, #8]
	ldr x9, [x28, #1168]
	str x9, [x10, #16]
	ldr x9, [x28, #1176]
	str x9, [x10, #24]
	add x10, x28, #1442
	ldr x9, [x28, #1152]
	str x9, [x10, #0]
	ldr x9, [x28, #1160]
	str x9, [x10, #8]
	ldr x9, [x28, #1168]
	str x9, [x10, #16]
	ldr x9, [x28, #1176]
	str x9, [x10, #24]
	add x10, x28, #1476
	ldr x9, [x28, #1152]
	str x9, [x10, #0]
	ldr x9, [x28, #1160]
	str x9, [x10, #8]
	ldr x9, [x28, #1168]
	str x9, [x10, #16]
	ldr x9, [x28, #1176]
	str x9, [x10, #24]
	movz x9, #0, lsl #0
	movk x9, #1, lsl #16
	movk x9, #2, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #4096, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 20f
	movz x1, #4096, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
20:
	movz x9, #3, lsl #0
	movk x9, #4, lsl #16
	movk x9, #5, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #7168, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 21f
	movz x1, #7168, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
21:
	movz x9, #6, lsl #0
	movk x9, #256, lsl #16
	movk x9, #257, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #10240, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 22f
	movz x1, #10240, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
22:
	movz x9, #258, lsl #0
	movk x9, #259, lsl #16
	movk x9, #260, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #13312, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 23f
	movz x1, #13312, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
23:
	movz x9, #261, lsl #0
	movk x9, #262, lsl #16
	movk x9, #512, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #16384, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 24f
	movz x1, #16384, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
24:
	movz x9, #513, lsl #0
	movk x9, #514, lsl #16
	movk x9, #515, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #19456, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 25f
	movz x1, #19456, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
25:
	movz x9, #516, lsl #0
	movk x9, #517, lsl #16
	movk x9, #518, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #22528, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 26f
	movz x1, #22528, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
26:
	movz x9, #768, lsl #0
	movk x9, #769, lsl #16
	movk x9, #770, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #25600, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 27f
	movz x1, #25600, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
27:
	movz x9, #771, lsl #0
	movk x9, #772, lsl #16
	movk x9, #773, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #28672, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 28f
	movz x1, #28672, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
28:
	movz x9, #774, lsl #0
	movk x9, #1024, lsl #16
	movk x9, #1025, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #31744, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 29f
	movz x1, #31744, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
29:
	movz x9, #1026, lsl #0
	movk x9, #1027, lsl #16
	movk x9, #1028, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #34816, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 210f
	movz x1, #34816, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
210:
	movz x9, #1029, lsl #0
	movk x9, #1030, lsl #16
	movk x9, #1280, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #37888, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 211f
	movz x1, #37888, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
211:
	movz x9, #1281, lsl #0
	movk x9, #1282, lsl #16
	movk x9, #1283, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #40960, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 212f
	movz x1, #40960, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
212:
	movz x9, #1284, lsl #0
	movk x9, #1285, lsl #16
	movk x9, #1286, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #44032, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 213f
	movz x1, #44032, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
213:
	movz x9, #1536, lsl #0
	movk x9, #1537, lsl #16
	movk x9, #1538, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 214f
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
214:
	movz x9, #1539, lsl #0
	movk x9, #1540, lsl #16
	movk x9, #1541, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #50176, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 215f
	movz x1, #50176, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
215:
	movz x9, #1542, lsl #0
	movk x9, #1792, lsl #16
	movk x9, #1793, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #53248, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 216f
	movz x1, #53248, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
216:
	movz x9, #1794, lsl #0
	movk x9, #1795, lsl #16
	movk x9, #1796, lsl #32
	movk x9, #0, lsl #48
	bl {vg_mldsa_seed_indices}
	add x0, x28, #1408
	movz x1, #56320, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	ldr x16, [sp, #8]
	blr x16
	and w24, w24, w0
	cbnz w0, 217f
	movz x1, #56320, lsl #0
	add x1, x28, x1
	movz x2, #48, lsl #0
	bl {vg_mldsa_mask_polys}
217:
	movz x9, #5, lsl #0
	strb w9, [x28, #1184]
	movz x9, #7, lsl #0
	strb w9, [x28, #1185]
	add x0, x28, #1152
	movz x1, #59392, lsl #0
	add x1, x28, x1
	add x2, x28, #2048
	ldr x16, [sp, #40]
	blr x16
	and w24, w24, w0
	movz x1, #59392, lsl #0
	add x1, x28, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	movz x9, #6, lsl #0
	strb w9, [x28, #1184]
	movz x9, #7, lsl #0
	strb w9, [x28, #1185]
	add x0, x28, #1152
	movz x1, #60416, lsl #0
	add x1, x28, x1
	add x2, x28, #2048
	ldr x16, [sp, #40]
	blr x16
	and w24, w24, w0
	movz x1, #60416, lsl #0
	add x1, x28, x1
	movz x2, #16, lsl #0
	bl {vg_mldsa_mask_polys}
	add x10, x28, #1408
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #0, lsl #0
	strb w9, [x28, #1472]
	movz x9, #0, lsl #0
	strb w9, [x28, #1473]
	add x10, x28, #1474
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #1, lsl #0
	strb w9, [x28, #1538]
	movz x9, #0, lsl #0
	strb w9, [x28, #1539]
	add x10, x28, #1540
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #2, lsl #0
	strb w9, [x28, #1604]
	movz x9, #0, lsl #0
	strb w9, [x28, #1605]
	add x10, x28, #1606
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #3, lsl #0
	strb w9, [x28, #1670]
	movz x9, #0, lsl #0
	strb w9, [x28, #1671]
	add x0, x28, #1408
	movz x1, #61440, lsl #0
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_bounded_poly4_eta2}
	and w24, w24, w0
	add x10, x28, #1408
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #4, lsl #0
	strb w9, [x28, #1472]
	movz x9, #0, lsl #0
	strb w9, [x28, #1473]
	add x10, x28, #1474
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #5, lsl #0
	strb w9, [x28, #1538]
	movz x9, #0, lsl #0
	strb w9, [x28, #1539]
	add x10, x28, #1540
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #6, lsl #0
	strb w9, [x28, #1604]
	movz x9, #0, lsl #0
	strb w9, [x28, #1605]
	add x10, x28, #1606
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #7, lsl #0
	strb w9, [x28, #1670]
	movz x9, #0, lsl #0
	strb w9, [x28, #1671]
	add x0, x28, #1408
	movz w1, #0, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_bounded_poly4_eta2}
	and w24, w24, w0
	add x10, x28, #1408
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #8, lsl #0
	strb w9, [x28, #1472]
	movz x9, #0, lsl #0
	strb w9, [x28, #1473]
	add x10, x28, #1474
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #9, lsl #0
	strb w9, [x28, #1538]
	movz x9, #0, lsl #0
	strb w9, [x28, #1539]
	add x10, x28, #1540
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #10, lsl #0
	strb w9, [x28, #1604]
	movz x9, #0, lsl #0
	strb w9, [x28, #1605]
	add x10, x28, #1606
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #11, lsl #0
	strb w9, [x28, #1670]
	movz x9, #0, lsl #0
	strb w9, [x28, #1671]
	add x0, x28, #1408
	movz w1, #4096, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_bounded_poly4_eta2}
	and w24, w24, w0
	add x10, x28, #1408
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #12, lsl #0
	strb w9, [x28, #1472]
	movz x9, #0, lsl #0
	strb w9, [x28, #1473]
	add x10, x28, #1474
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #13, lsl #0
	strb w9, [x28, #1538]
	movz x9, #0, lsl #0
	strb w9, [x28, #1539]
	add x10, x28, #1540
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #14, lsl #0
	strb w9, [x28, #1604]
	movz x9, #0, lsl #0
	strb w9, [x28, #1605]
	add x10, x28, #1606
	ldr x9, [x28, #1216]
	str x9, [x10, #0]
	ldr x9, [x28, #1224]
	str x9, [x10, #8]
	ldr x9, [x28, #1232]
	str x9, [x10, #16]
	ldr x9, [x28, #1240]
	str x9, [x10, #24]
	ldr x9, [x28, #1248]
	str x9, [x10, #32]
	ldr x9, [x28, #1256]
	str x9, [x10, #40]
	ldr x9, [x28, #1264]
	str x9, [x10, #48]
	ldr x9, [x28, #1272]
	str x9, [x10, #56]
	movz x9, #12, lsl #0
	strb w9, [x28, #1670]
	movz x9, #0, lsl #0
	strb w9, [x28, #1671]
	add x0, x28, #1408
	movz w1, #8192, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #14336, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_rej_bounded_poly4_eta2}
	and w24, w24, w0
	ldr x9, [x28, #1024]
	str x9, [x26, #0]
	ldr x9, [x28, #1032]
	str x9, [x26, #8]
	ldr x9, [x28, #1040]
	str x9, [x26, #16]
	ldr x9, [x28, #1048]
	str x9, [x26, #24]
	ldr x9, [x28, #1024]
	str x9, [x27, #0]
	ldr x9, [x28, #1032]
	str x9, [x27, #8]
	ldr x9, [x28, #1040]
	str x9, [x27, #16]
	ldr x9, [x28, #1048]
	str x9, [x27, #24]
	ldr x9, [x28, #1120]
	str x9, [x27, #32]
	ldr x9, [x28, #1128]
	str x9, [x27, #40]
	ldr x9, [x28, #1136]
	str x9, [x27, #48]
	ldr x9, [x28, #1144]
	str x9, [x27, #56]
	movz x0, #61440, lsl #0
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #128
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #62464, lsl #0
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #224
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #63488, lsl #0
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #320
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #64512, lsl #0
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #416
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #0, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #512
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #1024, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #608
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #2048, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #704
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #3072, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #800
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #4096, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #896
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #5120, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #992
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #6144, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #1088
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #7168, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #1184
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #8192, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #1280
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #9216, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #1376
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #10240, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #2, lsl #0
	movz x2, #2, lsl #0
	add x3, x27, #1472
	movz x4, #96, lsl #0
	bl {vg_mldsa_bit_pack}
	movz x0, #61440, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #62464, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #63488, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz x0, #64512, lsl #0
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #0, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #1024, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #2048, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	bl {vg_mldsa_ntt_positive}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4096, lsl #0
	add x1, x28, x1
	movz x2, #61440, lsl #0
	add x2, x28, x2
	add x3, x28, #2048
	bl {vg_mldsa_dot_inverse7}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #3072, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_add}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_power2round}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #1023, lsl #0
	add x2, x26, #32
	movz x3, #320, lsl #0
	bl {vg_mldsa_simple_bit_pack}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4095, lsl #0
	movz x2, #4096, lsl #0
	add x3, x27, #1568
	movz x4, #416, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #11264, lsl #0
	add x1, x28, x1
	movz x2, #61440, lsl #0
	add x2, x28, x2
	add x3, x28, #2048
	bl {vg_mldsa_dot_inverse7}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #4096, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_add}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_power2round}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #1023, lsl #0
	add x2, x26, #352
	movz x3, #320, lsl #0
	bl {vg_mldsa_simple_bit_pack}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4095, lsl #0
	movz x2, #4096, lsl #0
	add x3, x27, #1984
	movz x4, #416, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #18432, lsl #0
	add x1, x28, x1
	movz x2, #61440, lsl #0
	add x2, x28, x2
	add x3, x28, #2048
	bl {vg_mldsa_dot_inverse7}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #5120, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_add}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_power2round}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #1023, lsl #0
	add x2, x26, #672
	movz x3, #320, lsl #0
	bl {vg_mldsa_simple_bit_pack}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4095, lsl #0
	movz x2, #4096, lsl #0
	add x3, x27, #2400
	movz x4, #416, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #25600, lsl #0
	add x1, x28, x1
	movz x2, #61440, lsl #0
	add x2, x28, x2
	add x3, x28, #2048
	bl {vg_mldsa_dot_inverse7}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #6144, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_add}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_power2round}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #1023, lsl #0
	add x2, x26, #992
	movz x3, #320, lsl #0
	bl {vg_mldsa_simple_bit_pack}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4095, lsl #0
	movz x2, #4096, lsl #0
	add x3, x27, #2816
	movz x4, #416, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #32768, lsl #0
	add x1, x28, x1
	movz x2, #61440, lsl #0
	add x2, x28, x2
	add x3, x28, #2048
	bl {vg_mldsa_dot_inverse7}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #7168, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_add}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_power2round}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #1023, lsl #0
	add x2, x26, #1312
	movz x3, #320, lsl #0
	bl {vg_mldsa_simple_bit_pack}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4095, lsl #0
	movz x2, #4096, lsl #0
	add x3, x27, #3232
	movz x4, #416, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #39936, lsl #0
	add x1, x28, x1
	movz x2, #61440, lsl #0
	add x2, x28, x2
	add x3, x28, #2048
	bl {vg_mldsa_dot_inverse7}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #8192, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_add}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_power2round}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #1023, lsl #0
	add x2, x26, #1632
	movz x3, #320, lsl #0
	bl {vg_mldsa_simple_bit_pack}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4095, lsl #0
	movz x2, #4096, lsl #0
	add x3, x27, #3648
	movz x4, #416, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #47104, lsl #0
	add x1, x28, x1
	movz x2, #61440, lsl #0
	add x2, x28, x2
	add x3, x28, #2048
	bl {vg_mldsa_dot_inverse7}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #9216, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_add}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_power2round}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #1023, lsl #0
	add x2, x26, #1952
	movz x3, #320, lsl #0
	bl {vg_mldsa_simple_bit_pack}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4095, lsl #0
	movz x2, #4096, lsl #0
	add x3, x27, #4064
	movz x4, #416, lsl #0
	bl {vg_mldsa_bit_pack}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #54272, lsl #0
	add x1, x28, x1
	movz x2, #61440, lsl #0
	add x2, x28, x2
	add x3, x28, #2048
	bl {vg_mldsa_dot_inverse7}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #10240, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	bl {vg_mldsa_add}
	movz w0, #11264, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz w1, #12288, lsl #0
	movk w1, #1, lsl #16
	add x1, x28, x1
	movz w2, #13312, lsl #0
	movk w2, #1, lsl #16
	add x2, x28, x2
	bl {vg_mldsa_power2round}
	movz w0, #12288, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #1023, lsl #0
	add x2, x26, #2272
	movz x3, #320, lsl #0
	bl {vg_mldsa_simple_bit_pack}
	movz w0, #13312, lsl #0
	movk w0, #1, lsl #16
	add x0, x28, x0
	movz x1, #4095, lsl #0
	movz x2, #4096, lsl #0
	movz x3, #4480, lsl #0
	add x3, x27, x3
	movz x4, #416, lsl #0
	bl {vg_mldsa_bit_pack}
	add x0, x28, #0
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
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x5, x28, #200
	add x3, x26, #0
	movz x4, #2592, lsl #0
	ldr x16, [sp, #16]
	blr x16
	add x2, x0, #0
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x4, x28, #200
	movz x3, #31, lsl #0
	ldr x16, [sp, #24]
	blr x16
	movz x2, #0, lsl #0
	add x0, x28, #0
	movz x1, #136, lsl #0
	add x5, x28, #200
	add x3, x27, #64
	movz x4, #64, lsl #0
	ldr x16, [sp, #32]
	blr x16
	add x0, x24, #0
	ldr x30, [x28, #880]
	ldr x24, [x28, #840]
	ldr x25, [x28, #848]
	ldr x26, [x28, #856]
	ldr x27, [x28, #864]
	ldr x28, [x28, #872]
	ret
	.p2align 6
