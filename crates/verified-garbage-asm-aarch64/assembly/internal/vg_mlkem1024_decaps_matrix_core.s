// The functions of `src/internal/vg_mlkem1024_decaps_matrix_core.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem1024_decaps_matrix_core:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x24, [x3, #18472]
	str x30, [x3, #18480]
	str x25, [x3, #18488]
	str x26, [x3, #18496]
	str x27, [x3, #18504]
	str x2, [x3, #18512]
	add x25, x0, #0
	add x26, x1, #0
	add x27, x3, #0
	movz x24, #1, lsl #0
	add x0, x26, #0
	movz x1, #12472, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decompress11}
	movz x0, #12472, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #352
	movz x1, #13016, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decompress11}
	movz x0, #13016, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #704
	movz x1, #13560, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decompress11}
	movz x0, #13560, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	add x0, x26, #1056
	movz x1, #14104, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decompress11}
	movz x0, #14104, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_ntt}
	add x0, x25, #0
	add x1, x27, #3768
	bl {vg_mlkem_decode12}
	add x0, x25, #384
	movz x1, #4312, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decode12}
	add x0, x25, #768
	movz x1, #4856, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decode12}
	add x0, x25, #1152
	movz x1, #5400, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decode12}
	add x13, x27, #3768
	movz x14, #12472, lsl #0
	add x14, x27, x14
	movz x15, #15192, lsl #0
	add x15, x27, x15
	bl {vg_mlkem_dot4_544_544}
	movz x0, #15192, lsl #0
	add x0, x27, x0
	bl {vg_mlkem16_inv_ntt}
	add x0, x26, #1408
	movz x1, #14648, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_decompress5}
	movz x0, #14648, lsl #0
	add x0, x27, x0
	movz x1, #15192, lsl #0
	add x1, x27, x1
	add x2, x27, #912
	bl {vg_mlkem_sub_compress1}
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
	add x2, x27, #912
	ldr x9, [x2, #0]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	add x2, x27, #920
	ldr x9, [x2, #0]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	add x2, x27, #928
	ldr x9, [x2, #0]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	add x2, x27, #936
	ldr x9, [x2, #0]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	add x2, x25, #3104
	ldr x9, [x2, #0]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	add x2, x25, #3112
	ldr x9, [x2, #0]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	add x2, x25, #3120
	ldr x9, [x2, #0]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	add x2, x25, #3128
	ldr x9, [x2, #0]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldrb w9, [x27, #64]
	movz x10, #6, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #64]
	ldrb w9, [x27, #71]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #71]
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x27, #0]
	add x2, x27, #984
	str x9, [x2, #0]
	ldr x9, [x27, #8]
	add x2, x27, #992
	str x9, [x2, #0]
	ldr x9, [x27, #16]
	add x2, x27, #1000
	str x9, [x2, #0]
	ldr x9, [x27, #24]
	add x2, x27, #1008
	str x9, [x2, #0]
	ldr x9, [x27, #32]
	add x2, x27, #944
	str x9, [x2, #0]
	ldr x9, [x27, #40]
	add x2, x27, #952
	str x9, [x2, #0]
	ldr x9, [x27, #48]
	add x2, x27, #960
	str x9, [x2, #0]
	ldr x9, [x27, #56]
	add x2, x27, #968
	str x9, [x2, #0]
	ldr x30, [x27, #800]
	ldr x9, [x25, #3072]
	str x9, [x27, #840]
	ldr x9, [x25, #3080]
	str x9, [x27, #848]
	ldr x9, [x25, #3088]
	str x9, [x27, #856]
	ldr x9, [x25, #3096]
	str x9, [x27, #864]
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
	ldr x9, [x25, #3136]
	str x9, [x27, #16872]
	ldr x9, [x25, #3144]
	str x9, [x27, #16880]
	ldr x9, [x25, #3152]
	str x9, [x27, #16888]
	ldr x9, [x25, #3160]
	str x9, [x27, #16896]
	ldr x9, [x26, #0]
	str x9, [x27, #16904]
	ldr x9, [x26, #8]
	str x9, [x27, #16912]
	ldr x9, [x26, #16]
	str x9, [x27, #16920]
	ldr x9, [x26, #24]
	str x9, [x27, #16928]
	ldr x9, [x26, #32]
	str x9, [x27, #16936]
	ldr x9, [x26, #40]
	str x9, [x27, #16944]
	ldr x9, [x26, #48]
	str x9, [x27, #16952]
	ldr x9, [x26, #56]
	str x9, [x27, #16960]
	ldr x9, [x26, #64]
	str x9, [x27, #16968]
	ldr x9, [x26, #72]
	str x9, [x27, #16976]
	ldr x9, [x26, #80]
	str x9, [x27, #16984]
	ldr x9, [x26, #88]
	str x9, [x27, #16992]
	ldr x9, [x26, #96]
	str x9, [x27, #17000]
	ldr x9, [x26, #104]
	str x9, [x27, #17008]
	ldr x9, [x26, #112]
	str x9, [x27, #17016]
	ldr x9, [x26, #120]
	str x9, [x27, #17024]
	ldr x9, [x26, #128]
	str x9, [x27, #17032]
	ldr x9, [x26, #136]
	str x9, [x27, #17040]
	ldr x9, [x26, #144]
	str x9, [x27, #17048]
	ldr x9, [x26, #152]
	str x9, [x27, #17056]
	ldr x9, [x26, #160]
	str x9, [x27, #17064]
	ldr x9, [x26, #168]
	str x9, [x27, #17072]
	ldr x9, [x26, #176]
	str x9, [x27, #17080]
	ldr x9, [x26, #184]
	str x9, [x27, #17088]
	ldr x9, [x26, #192]
	str x9, [x27, #17096]
	ldr x9, [x26, #200]
	str x9, [x27, #17104]
	ldr x9, [x26, #208]
	str x9, [x27, #17112]
	ldr x9, [x26, #216]
	str x9, [x27, #17120]
	ldr x9, [x26, #224]
	str x9, [x27, #17128]
	ldr x9, [x26, #232]
	str x9, [x27, #17136]
	ldr x9, [x26, #240]
	str x9, [x27, #17144]
	ldr x9, [x26, #248]
	str x9, [x27, #17152]
	ldr x9, [x26, #256]
	str x9, [x27, #17160]
	ldr x9, [x26, #264]
	str x9, [x27, #17168]
	ldr x9, [x26, #272]
	str x9, [x27, #17176]
	ldr x9, [x26, #280]
	str x9, [x27, #17184]
	ldr x9, [x26, #288]
	str x9, [x27, #17192]
	ldr x9, [x26, #296]
	str x9, [x27, #17200]
	ldr x9, [x26, #304]
	str x9, [x27, #17208]
	ldr x9, [x26, #312]
	str x9, [x27, #17216]
	ldr x9, [x26, #320]
	str x9, [x27, #17224]
	ldr x9, [x26, #328]
	str x9, [x27, #17232]
	ldr x9, [x26, #336]
	str x9, [x27, #17240]
	ldr x9, [x26, #344]
	str x9, [x27, #17248]
	ldr x9, [x26, #352]
	str x9, [x27, #17256]
	ldr x9, [x26, #360]
	str x9, [x27, #17264]
	ldr x9, [x26, #368]
	str x9, [x27, #17272]
	ldr x9, [x26, #376]
	str x9, [x27, #17280]
	ldr x9, [x26, #384]
	str x9, [x27, #17288]
	ldr x9, [x26, #392]
	str x9, [x27, #17296]
	ldr x9, [x26, #400]
	str x9, [x27, #17304]
	ldr x9, [x26, #408]
	str x9, [x27, #17312]
	ldr x9, [x26, #416]
	str x9, [x27, #17320]
	ldr x9, [x26, #424]
	str x9, [x27, #17328]
	ldr x9, [x26, #432]
	str x9, [x27, #17336]
	ldr x9, [x26, #440]
	str x9, [x27, #17344]
	ldr x9, [x26, #448]
	str x9, [x27, #17352]
	ldr x9, [x26, #456]
	str x9, [x27, #17360]
	ldr x9, [x26, #464]
	str x9, [x27, #17368]
	ldr x9, [x26, #472]
	str x9, [x27, #17376]
	ldr x9, [x26, #480]
	str x9, [x27, #17384]
	ldr x9, [x26, #488]
	str x9, [x27, #17392]
	ldr x9, [x26, #496]
	str x9, [x27, #17400]
	ldr x9, [x26, #504]
	str x9, [x27, #17408]
	ldr x9, [x26, #512]
	str x9, [x27, #17416]
	ldr x9, [x26, #520]
	str x9, [x27, #17424]
	ldr x9, [x26, #528]
	str x9, [x27, #17432]
	ldr x9, [x26, #536]
	str x9, [x27, #17440]
	ldr x9, [x26, #544]
	str x9, [x27, #17448]
	ldr x9, [x26, #552]
	str x9, [x27, #17456]
	ldr x9, [x26, #560]
	str x9, [x27, #17464]
	ldr x9, [x26, #568]
	str x9, [x27, #17472]
	ldr x9, [x26, #576]
	str x9, [x27, #17480]
	ldr x9, [x26, #584]
	str x9, [x27, #17488]
	ldr x9, [x26, #592]
	str x9, [x27, #17496]
	ldr x9, [x26, #600]
	str x9, [x27, #17504]
	ldr x9, [x26, #608]
	str x9, [x27, #17512]
	ldr x9, [x26, #616]
	str x9, [x27, #17520]
	ldr x9, [x26, #624]
	str x9, [x27, #17528]
	ldr x9, [x26, #632]
	str x9, [x27, #17536]
	ldr x9, [x26, #640]
	str x9, [x27, #17544]
	ldr x9, [x26, #648]
	str x9, [x27, #17552]
	ldr x9, [x26, #656]
	str x9, [x27, #17560]
	ldr x9, [x26, #664]
	str x9, [x27, #17568]
	ldr x9, [x26, #672]
	str x9, [x27, #17576]
	ldr x9, [x26, #680]
	str x9, [x27, #17584]
	ldr x9, [x26, #688]
	str x9, [x27, #17592]
	ldr x9, [x26, #696]
	str x9, [x27, #17600]
	ldr x9, [x26, #704]
	str x9, [x27, #17608]
	ldr x9, [x26, #712]
	str x9, [x27, #17616]
	ldr x9, [x26, #720]
	str x9, [x27, #17624]
	ldr x9, [x26, #728]
	str x9, [x27, #17632]
	ldr x9, [x26, #736]
	str x9, [x27, #17640]
	ldr x9, [x26, #744]
	str x9, [x27, #17648]
	ldr x9, [x26, #752]
	str x9, [x27, #17656]
	ldr x9, [x26, #760]
	str x9, [x27, #17664]
	ldr x9, [x26, #768]
	str x9, [x27, #17672]
	ldr x9, [x26, #776]
	str x9, [x27, #17680]
	ldr x9, [x26, #784]
	str x9, [x27, #17688]
	ldr x9, [x26, #792]
	str x9, [x27, #17696]
	ldr x9, [x26, #800]
	str x9, [x27, #17704]
	ldr x9, [x26, #808]
	str x9, [x27, #17712]
	ldr x9, [x26, #816]
	str x9, [x27, #17720]
	ldr x9, [x26, #824]
	str x9, [x27, #17728]
	ldr x9, [x26, #832]
	str x9, [x27, #17736]
	ldr x9, [x26, #840]
	str x9, [x27, #17744]
	ldr x9, [x26, #848]
	str x9, [x27, #17752]
	ldr x9, [x26, #856]
	str x9, [x27, #17760]
	ldr x9, [x26, #864]
	str x9, [x27, #17768]
	ldr x9, [x26, #872]
	str x9, [x27, #17776]
	ldr x9, [x26, #880]
	str x9, [x27, #17784]
	ldr x9, [x26, #888]
	str x9, [x27, #17792]
	ldr x9, [x26, #896]
	str x9, [x27, #17800]
	ldr x9, [x26, #904]
	str x9, [x27, #17808]
	ldr x9, [x26, #912]
	str x9, [x27, #17816]
	ldr x9, [x26, #920]
	str x9, [x27, #17824]
	ldr x9, [x26, #928]
	str x9, [x27, #17832]
	ldr x9, [x26, #936]
	str x9, [x27, #17840]
	ldr x9, [x26, #944]
	str x9, [x27, #17848]
	ldr x9, [x26, #952]
	str x9, [x27, #17856]
	ldr x9, [x26, #960]
	str x9, [x27, #17864]
	ldr x9, [x26, #968]
	str x9, [x27, #17872]
	ldr x9, [x26, #976]
	str x9, [x27, #17880]
	ldr x9, [x26, #984]
	str x9, [x27, #17888]
	ldr x9, [x26, #992]
	str x9, [x27, #17896]
	ldr x9, [x26, #1000]
	str x9, [x27, #17904]
	ldr x9, [x26, #1008]
	str x9, [x27, #17912]
	ldr x9, [x26, #1016]
	str x9, [x27, #17920]
	ldr x9, [x26, #1024]
	str x9, [x27, #17928]
	ldr x9, [x26, #1032]
	str x9, [x27, #17936]
	ldr x9, [x26, #1040]
	str x9, [x27, #17944]
	ldr x9, [x26, #1048]
	str x9, [x27, #17952]
	ldr x9, [x26, #1056]
	str x9, [x27, #17960]
	ldr x9, [x26, #1064]
	str x9, [x27, #17968]
	ldr x9, [x26, #1072]
	str x9, [x27, #17976]
	ldr x9, [x26, #1080]
	str x9, [x27, #17984]
	ldr x9, [x26, #1088]
	str x9, [x27, #17992]
	ldr x9, [x26, #1096]
	str x9, [x27, #18000]
	ldr x9, [x26, #1104]
	str x9, [x27, #18008]
	ldr x9, [x26, #1112]
	str x9, [x27, #18016]
	ldr x9, [x26, #1120]
	str x9, [x27, #18024]
	ldr x9, [x26, #1128]
	str x9, [x27, #18032]
	ldr x9, [x26, #1136]
	str x9, [x27, #18040]
	ldr x9, [x26, #1144]
	str x9, [x27, #18048]
	ldr x9, [x26, #1152]
	str x9, [x27, #18056]
	ldr x9, [x26, #1160]
	str x9, [x27, #18064]
	ldr x9, [x26, #1168]
	str x9, [x27, #18072]
	ldr x9, [x26, #1176]
	str x9, [x27, #18080]
	ldr x9, [x26, #1184]
	str x9, [x27, #18088]
	ldr x9, [x26, #1192]
	str x9, [x27, #18096]
	ldr x9, [x26, #1200]
	str x9, [x27, #18104]
	ldr x9, [x26, #1208]
	str x9, [x27, #18112]
	ldr x9, [x26, #1216]
	str x9, [x27, #18120]
	ldr x9, [x26, #1224]
	str x9, [x27, #18128]
	ldr x9, [x26, #1232]
	str x9, [x27, #18136]
	ldr x9, [x26, #1240]
	str x9, [x27, #18144]
	ldr x9, [x26, #1248]
	str x9, [x27, #18152]
	ldr x9, [x26, #1256]
	str x9, [x27, #18160]
	ldr x9, [x26, #1264]
	str x9, [x27, #18168]
	ldr x9, [x26, #1272]
	str x9, [x27, #18176]
	ldr x9, [x26, #1280]
	str x9, [x27, #18184]
	ldr x9, [x26, #1288]
	str x9, [x27, #18192]
	ldr x9, [x26, #1296]
	str x9, [x27, #18200]
	ldr x9, [x26, #1304]
	str x9, [x27, #18208]
	ldr x9, [x26, #1312]
	str x9, [x27, #18216]
	ldr x9, [x26, #1320]
	str x9, [x27, #18224]
	ldr x9, [x26, #1328]
	str x9, [x27, #18232]
	ldr x9, [x26, #1336]
	str x9, [x27, #18240]
	ldr x9, [x26, #1344]
	str x9, [x27, #18248]
	ldr x9, [x26, #1352]
	str x9, [x27, #18256]
	ldr x9, [x26, #1360]
	str x9, [x27, #18264]
	ldr x9, [x26, #1368]
	str x9, [x27, #18272]
	ldr x9, [x26, #1376]
	str x9, [x27, #18280]
	ldr x9, [x26, #1384]
	str x9, [x27, #18288]
	ldr x9, [x26, #1392]
	str x9, [x27, #18296]
	ldr x9, [x26, #1400]
	str x9, [x27, #18304]
	ldr x9, [x26, #1408]
	str x9, [x27, #18312]
	ldr x9, [x26, #1416]
	str x9, [x27, #18320]
	ldr x9, [x26, #1424]
	str x9, [x27, #18328]
	ldr x9, [x26, #1432]
	str x9, [x27, #18336]
	ldr x9, [x26, #1440]
	str x9, [x27, #18344]
	ldr x9, [x26, #1448]
	str x9, [x27, #18352]
	ldr x9, [x26, #1456]
	str x9, [x27, #18360]
	ldr x9, [x26, #1464]
	str x9, [x27, #18368]
	ldr x9, [x26, #1472]
	str x9, [x27, #18376]
	ldr x9, [x26, #1480]
	str x9, [x27, #18384]
	ldr x9, [x26, #1488]
	str x9, [x27, #18392]
	ldr x9, [x26, #1496]
	str x9, [x27, #18400]
	ldr x9, [x26, #1504]
	str x9, [x27, #18408]
	ldr x9, [x26, #1512]
	str x9, [x27, #18416]
	ldr x9, [x26, #1520]
	str x9, [x27, #18424]
	ldr x9, [x26, #1528]
	str x9, [x27, #18432]
	ldr x9, [x26, #1536]
	str x9, [x27, #18440]
	ldr x9, [x26, #1544]
	str x9, [x27, #18448]
	ldr x9, [x26, #1552]
	str x9, [x27, #18456]
	ldr x9, [x26, #1560]
	str x9, [x27, #18464]
	ldr x9, [x25, #11360]
	cbz x9, 20f
	add x0, x27, #1176
	add x1, x27, #944
	movz x2, #7936, lsl #0
	movz x3, #16872, lsl #0
	add x3, x27, x3
	movz x4, #15192, lsl #0
	add x4, x27, x4
	bl {vg_mlkem_jprf2}
	add x0, x27, #1176
	add x1, x27, #944
	movz x2, #7938, lsl #0
	movz x3, #17008, lsl #0
	add x3, x27, x3
	movz x4, #15528, lsl #0
	add x4, x27, x4
	bl {vg_mlkem_jprf2}
	add x0, x27, #1176
	add x1, x27, #944
	movz x2, #7940, lsl #0
	movz x3, #17144, lsl #0
	add x3, x27, x3
	movz x4, #15864, lsl #0
	add x4, x27, x4
	bl {vg_mlkem_jprf2}
	add x0, x27, #1176
	add x1, x27, #944
	movz x2, #7942, lsl #0
	movz x3, #17280, lsl #0
	add x3, x27, x3
	movz x4, #16200, lsl #0
	add x4, x27, x4
	bl {vg_mlkem_jprf2}
	add x0, x27, #1176
	add x1, x27, #944
	movz x2, #7944, lsl #0
	movz x3, #17416, lsl #0
	add x3, x27, x3
	movz x4, #16536, lsl #0
	add x4, x27, x4
	bl {vg_mlkem_jprf2}
	movz x1, #17552, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_absorb_136}
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #17688, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_absorb_136}
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #17824, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_absorb_136}
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #17960, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_absorb_136}
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #18096, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_absorb_136}
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	movz x1, #18232, lsl #0
	add x1, x27, x1
	bl {vg_mlkem_absorb_136}
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x27, #18368]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	ldr x9, [x27, #18376]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	ldr x9, [x27, #18384]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	ldr x9, [x27, #18392]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	ldr x9, [x27, #18400]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	ldr x9, [x27, #18408]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	ldr x9, [x27, #18416]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	ldr x9, [x27, #18424]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldr x9, [x27, #18432]
	ldr x10, [x27, #64]
	eor x9, x9, x10
	str x9, [x27, #64]
	ldr x9, [x27, #18440]
	ldr x10, [x27, #72]
	eor x9, x9, x10
	str x9, [x27, #72]
	ldr x9, [x27, #18448]
	ldr x10, [x27, #80]
	eor x9, x9, x10
	str x9, [x27, #80]
	ldr x9, [x27, #18456]
	ldr x10, [x27, #88]
	eor x9, x9, x10
	str x9, [x27, #88]
	ldr x9, [x27, #18464]
	ldr x10, [x27, #96]
	eor x9, x9, x10
	str x9, [x27, #96]
	ldrb w9, [x27, #104]
	movz x10, #31, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #104]
	ldrb w9, [x27, #135]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #135]
	add x0, x27, #0
	add x1, x27, #200
	umov x16, v8.d[0]
	blr x16
	ldr x9, [x27, #0]
	str x9, [x27, #1016]
	ldr x9, [x27, #8]
	str x9, [x27, #1024]
	ldr x9, [x27, #16]
	str x9, [x27, #1032]
	ldr x9, [x27, #24]
	str x9, [x27, #1040]
	add x0, x25, #1536
	movz x1, #16904, lsl #0
	add x1, x27, x1
	bl {vg_mlkem1024_enc_rest_dk_9}
	add x0, x26, #0
	movz x1, #16904, lsl #0
	add x1, x27, x1
	movz x2, #196, lsl #0
	movz x10, #0, lsl #0
22:
	ldr x9, [x0, #0]
	ldr x11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #8
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 22b
	movz x11, #0, lsl #0
	sub x11, x11, x10
	orr x10, x10, x11
	lsr x10, x10, #63
	sub x10, x10, #1
	ldr x14, [x27, #18512]
	ldr x12, [x27, #984]
	ldr x13, [x27, #1016]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x14, #0]
	ldr x12, [x27, #992]
	ldr x13, [x27, #1024]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x14, #8]
	ldr x12, [x27, #1000]
	ldr x13, [x27, #1032]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x14, #16]
	ldr x12, [x27, #1008]
	ldr x13, [x27, #1040]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x14, #24]
	add x0, x24, #0
	ldr x24, [x27, #18472]
	ldr x30, [x27, #18480]
	ldr x25, [x27, #18488]
	ldr x26, [x27, #18496]
	ldr x27, [x27, #18504]
21:
	ldp x29, x30, [sp], #16
	ret
20:
	add x2, x27, #1176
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
	movz x1, #16872, lsl #0
	add x1, x27, x1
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
	movz x1, #17008, lsl #0
	add x1, x27, x1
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
	movz x1, #17144, lsl #0
	add x1, x27, x1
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
	add x21, x27, #3768
	movz x23, #4312, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 23f
	b 24f
23:
	bl {vg_mlkem_extra_pair_w16}
24:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x27, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #2, lsl #0
	movz x10, #3, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #17280, lsl #0
	add x1, x27, x1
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
	movz x1, #17416, lsl #0
	add x1, x27, x1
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
	movz x1, #17552, lsl #0
	add x1, x27, x1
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
	movz x21, #4856, lsl #0
	add x21, x27, x21
	movz x23, #5400, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 25f
	b 26f
25:
	bl {vg_mlkem_extra_pair_w16}
26:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x27, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #256, lsl #0
	movz x10, #257, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #17688, lsl #0
	add x1, x27, x1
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
	movz x1, #17824, lsl #0
	add x1, x27, x1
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
	movz x1, #17960, lsl #0
	add x1, x27, x1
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
	movz x21, #5944, lsl #0
	add x21, x27, x21
	movz x23, #6488, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 27f
	b 28f
27:
	bl {vg_mlkem_extra_pair_w16}
28:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	add x2, x27, #1176
	str x19, [x2, #1800]
	str x20, [x2, #1808]
	str x21, [x2, #1816]
	str x22, [x2, #1824]
	str x23, [x2, #1832]
	str x30, [x2, #1840]
	add x19, x2, #0
	add x8, x27, #840
	movz x9, #258, lsl #0
	movz x10, #259, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_pair_init}
	ldr x30, [x19, #1664]
	movz x1, #18096, lsl #0
	add x1, x27, x1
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
	movz x1, #18232, lsl #0
	add x1, x27, x1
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
	ldr x9, [x27, #18368]
	ldr x10, [x27, #0]
	eor x9, x9, x10
	str x9, [x27, #0]
	ldr x9, [x27, #18376]
	ldr x10, [x27, #8]
	eor x9, x9, x10
	str x9, [x27, #8]
	ldr x9, [x27, #18384]
	ldr x10, [x27, #16]
	eor x9, x9, x10
	str x9, [x27, #16]
	ldr x9, [x27, #18392]
	ldr x10, [x27, #24]
	eor x9, x9, x10
	str x9, [x27, #24]
	ldr x9, [x27, #18400]
	ldr x10, [x27, #32]
	eor x9, x9, x10
	str x9, [x27, #32]
	ldr x9, [x27, #18408]
	ldr x10, [x27, #40]
	eor x9, x9, x10
	str x9, [x27, #40]
	ldr x9, [x27, #18416]
	ldr x10, [x27, #48]
	eor x9, x9, x10
	str x9, [x27, #48]
	ldr x9, [x27, #18424]
	ldr x10, [x27, #56]
	eor x9, x9, x10
	str x9, [x27, #56]
	ldr x9, [x27, #18432]
	ldr x10, [x27, #64]
	eor x9, x9, x10
	str x9, [x27, #64]
	ldr x9, [x27, #18440]
	ldr x10, [x27, #72]
	eor x9, x9, x10
	str x9, [x27, #72]
	ldr x9, [x27, #18448]
	ldr x10, [x27, #80]
	eor x9, x9, x10
	str x9, [x27, #80]
	ldr x9, [x27, #18456]
	ldr x10, [x27, #88]
	eor x9, x9, x10
	str x9, [x27, #88]
	ldr x9, [x27, #18464]
	ldr x10, [x27, #96]
	eor x9, x9, x10
	str x9, [x27, #96]
	ldrb w9, [x27, #104]
	movz x10, #31, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #104]
	ldrb w9, [x27, #135]
	movz x10, #128, lsl #0
	eor x9, x9, x10
	strb w9, [x27, #135]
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
	movz x21, #7032, lsl #0
	add x21, x27, x21
	movz x23, #7576, lsl #0
	add x23, x27, x23
	add x20, x19, #400
	add x1, x19, #1680
	movz x22, #1, lsl #0
	str x30, [x19, #1664]
	bl {vg_mlkem_reject_both_w16}
	ldr x30, [x19, #1664]
	cbz x6, 29f
	b 210f
29:
	bl {vg_mlkem_extra_pair_w16}
210:
	ldr x30, [x19, #1840]
	ldr x23, [x19, #1832]
	ldr x22, [x19, #1824]
	ldr x21, [x19, #1816]
	ldr x20, [x19, #1808]
	ldr x19, [x19, #1800]
	ldr x9, [x27, #0]
	str x9, [x27, #1016]
	ldr x9, [x27, #8]
	str x9, [x27, #1024]
	ldr x9, [x27, #16]
	str x9, [x27, #1032]
	ldr x9, [x27, #24]
	str x9, [x27, #1040]
	bl {vg_mlkem1024_pair_prf_840_1176_3768_944_15192_8_0_2}
	bl {vg_mlkem1024_pair_prf_840_1176_3768_944_15192_10_2_3}
	bl {vg_mlkem1024_pair_prf_840_1176_3768_944_15192_12_5_2}
	bl {vg_mlkem1024_pair_prf_840_1176_3768_944_15192_14_7_2}
	add x0, x25, #1536
	movz x1, #16904, lsl #0
	add x1, x27, x1
	bl {vg_mlkem1024_enc_rest_9}
	add x0, x26, #0
	movz x1, #16904, lsl #0
	add x1, x27, x1
	movz x2, #196, lsl #0
	movz x10, #0, lsl #0
211:
	ldr x9, [x0, #0]
	ldr x11, [x1, #0]
	eor x9, x9, x11
	orr x10, x10, x9
	add x0, x0, #8
	add x1, x1, #8
	sub x2, x2, #1
	cbnz x2, 211b
	movz x11, #0, lsl #0
	sub x11, x11, x10
	orr x10, x10, x11
	lsr x10, x10, #63
	sub x10, x10, #1
	ldr x14, [x27, #18512]
	ldr x12, [x27, #984]
	ldr x13, [x27, #1016]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x14, #0]
	ldr x12, [x27, #992]
	ldr x13, [x27, #1024]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x14, #8]
	ldr x12, [x27, #1000]
	ldr x13, [x27, #1032]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x14, #16]
	ldr x12, [x27, #1008]
	ldr x13, [x27, #1040]
	eor x12, x12, x13
	and x12, x12, x10
	eor x12, x12, x13
	str x12, [x14, #24]
	add x0, x24, #0
	ldr x24, [x27, #18472]
	ldr x30, [x27, #18480]
	ldr x25, [x27, #18488]
	ldr x26, [x27, #18496]
	ldr x27, [x27, #18504]
	b 21b
	.p2align 6
