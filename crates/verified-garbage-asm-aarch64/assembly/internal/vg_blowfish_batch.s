// The functions of `src/internal/vg_blowfish_batch.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_batch:
	ldr q20, [x4, #0]
	ldr q21, [x4, #16]
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	uzp1 v4.4s, v20.4s, v21.4s
	uzp2 v8.4s, v20.4s, v21.4s
	ldr q20, [x4, #32]
	ldr q21, [x4, #48]
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	uzp1 v5.4s, v20.4s, v21.4s
	uzp2 v9.4s, v20.4s, v21.4s
	ldr q20, [x4, #64]
	ldr q21, [x4, #80]
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	uzp1 v6.4s, v20.4s, v21.4s
	uzp2 v10.4s, v20.4s, v21.4s
	ldr q20, [x4, #96]
	ldr q21, [x4, #112]
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	uzp1 v7.4s, v20.4s, v21.4s
	uzp2 v11.4s, v20.4s, v21.4s
	add x17, x7, #0
	movz x7, #16, lsl #0
20:
	ldr w6, [x5, #4096]
	dup v0.4s, w6
	eor v4.16b, v4.16b, v0.16b
	eor v5.16b, v5.16b, v0.16b
	eor v6.16b, v6.16b, v0.16b
	eor v7.16b, v7.16b, v0.16b
	uzp1 v0.16b, v4.16b, v5.16b
	uzp2 v1.16b, v4.16b, v5.16b
	uzp1 v20.16b, v6.16b, v7.16b
	uzp2 v21.16b, v6.16b, v7.16b
	uzp1 v19.16b, v0.16b, v20.16b
	uzp2 v17.16b, v0.16b, v20.16b
	uzp1 v18.16b, v1.16b, v21.16b
	uzp2 v16.16b, v1.16b, v21.16b
	movi v12.2d, #0
	movi v13.2d, #0
	movi v14.2d, #0
	movi v15.2d, #0
	add x16, x0, #0
	movz x6, #2, lsl #0
	add x5, x5, x17
21:
	eor v24.16b, v16.16b, v2.16b
	eor v25.16b, v16.16b, v3.16b
	eor v26.16b, v24.16b, v3.16b
	ldr q28, [x16, #0]
	ldr q29, [x16, #16]
	ldr q30, [x16, #32]
	ldr q31, [x16, #48]
	tbl v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v16.16b
	ldr q28, [x16, #64]
	ldr q29, [x16, #80]
	ldr q30, [x16, #96]
	ldr q31, [x16, #112]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x16, #128]
	ldr q29, [x16, #144]
	ldr q30, [x16, #160]
	ldr q31, [x16, #176]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x16, #192]
	ldr q29, [x16, #208]
	ldr q30, [x16, #224]
	ldr q31, [x16, #240]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x16, #256]
	ldr q29, [x16, #272]
	ldr q30, [x16, #288]
	ldr q31, [x16, #304]
	tbl v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v16.16b
	ldr q28, [x16, #320]
	ldr q29, [x16, #336]
	ldr q30, [x16, #352]
	ldr q31, [x16, #368]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x16, #384]
	ldr q29, [x16, #400]
	ldr q30, [x16, #416]
	ldr q31, [x16, #432]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x16, #448]
	ldr q29, [x16, #464]
	ldr q30, [x16, #480]
	ldr q31, [x16, #496]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x16, #512]
	ldr q29, [x16, #528]
	ldr q30, [x16, #544]
	ldr q31, [x16, #560]
	tbl v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v16.16b
	ldr q28, [x16, #576]
	ldr q29, [x16, #592]
	ldr q30, [x16, #608]
	ldr q31, [x16, #624]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x16, #640]
	ldr q29, [x16, #656]
	ldr q30, [x16, #672]
	ldr q31, [x16, #688]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x16, #704]
	ldr q29, [x16, #720]
	ldr q30, [x16, #736]
	ldr q31, [x16, #752]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x16, #768]
	ldr q29, [x16, #784]
	ldr q30, [x16, #800]
	ldr q31, [x16, #816]
	tbl v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v16.16b
	ldr q28, [x16, #832]
	ldr q29, [x16, #848]
	ldr q30, [x16, #864]
	ldr q31, [x16, #880]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x16, #896]
	ldr q29, [x16, #912]
	ldr q30, [x16, #928]
	ldr q31, [x16, #944]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x16, #960]
	ldr q29, [x16, #976]
	ldr q30, [x16, #992]
	ldr q31, [x16, #1008]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	zip1 v0.16b, v20.16b, v22.16b
	zip2 v1.16b, v20.16b, v22.16b
	zip1 v20.16b, v21.16b, v23.16b
	zip2 v22.16b, v21.16b, v23.16b
	zip1 v21.16b, v0.16b, v20.16b
	zip2 v23.16b, v0.16b, v20.16b
	zip1 v0.16b, v1.16b, v22.16b
	zip2 v1.16b, v1.16b, v22.16b
	eor v12.16b, v12.16b, v21.16b
	eor v13.16b, v13.16b, v23.16b
	eor v14.16b, v14.16b, v0.16b
	eor v15.16b, v15.16b, v1.16b
	eor v24.16b, v17.16b, v2.16b
	eor v25.16b, v17.16b, v3.16b
	eor v26.16b, v24.16b, v3.16b
	ldr q28, [x16, #1024]
	ldr q29, [x16, #1040]
	ldr q30, [x16, #1056]
	ldr q31, [x16, #1072]
	tbl v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v17.16b
	ldr q28, [x16, #1088]
	ldr q29, [x16, #1104]
	ldr q30, [x16, #1120]
	ldr q31, [x16, #1136]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x16, #1152]
	ldr q29, [x16, #1168]
	ldr q30, [x16, #1184]
	ldr q31, [x16, #1200]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x16, #1216]
	ldr q29, [x16, #1232]
	ldr q30, [x16, #1248]
	ldr q31, [x16, #1264]
	tbx v20.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x16, #1280]
	ldr q29, [x16, #1296]
	ldr q30, [x16, #1312]
	ldr q31, [x16, #1328]
	tbl v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v17.16b
	ldr q28, [x16, #1344]
	ldr q29, [x16, #1360]
	ldr q30, [x16, #1376]
	ldr q31, [x16, #1392]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x16, #1408]
	ldr q29, [x16, #1424]
	ldr q30, [x16, #1440]
	ldr q31, [x16, #1456]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x16, #1472]
	ldr q29, [x16, #1488]
	ldr q30, [x16, #1504]
	ldr q31, [x16, #1520]
	tbx v21.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x16, #1536]
	ldr q29, [x16, #1552]
	ldr q30, [x16, #1568]
	ldr q31, [x16, #1584]
	tbl v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v17.16b
	ldr q28, [x16, #1600]
	ldr q29, [x16, #1616]
	ldr q30, [x16, #1632]
	ldr q31, [x16, #1648]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x16, #1664]
	ldr q29, [x16, #1680]
	ldr q30, [x16, #1696]
	ldr q31, [x16, #1712]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x16, #1728]
	ldr q29, [x16, #1744]
	ldr q30, [x16, #1760]
	ldr q31, [x16, #1776]
	tbx v22.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	ldr q28, [x16, #1792]
	ldr q29, [x16, #1808]
	ldr q30, [x16, #1824]
	ldr q31, [x16, #1840]
	tbl v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v17.16b
	ldr q28, [x16, #1856]
	ldr q29, [x16, #1872]
	ldr q30, [x16, #1888]
	ldr q31, [x16, #1904]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v24.16b
	ldr q28, [x16, #1920]
	ldr q29, [x16, #1936]
	ldr q30, [x16, #1952]
	ldr q31, [x16, #1968]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v25.16b
	ldr q28, [x16, #1984]
	ldr q29, [x16, #2000]
	ldr q30, [x16, #2016]
	ldr q31, [x16, #2032]
	tbx v23.16b, {v28.16b, v29.16b, v30.16b, v31.16b}, v26.16b
	zip1 v0.16b, v20.16b, v22.16b
	zip2 v1.16b, v20.16b, v22.16b
	zip1 v20.16b, v21.16b, v23.16b
	zip2 v22.16b, v21.16b, v23.16b
	zip1 v21.16b, v0.16b, v20.16b
	zip2 v23.16b, v0.16b, v20.16b
	zip1 v0.16b, v1.16b, v22.16b
	zip2 v1.16b, v1.16b, v22.16b
	add v12.4s, v12.4s, v21.4s
	add v13.4s, v13.4s, v23.4s
	add v14.4s, v14.4s, v0.4s
	add v15.4s, v15.4s, v1.4s
	mov v16.16b, v18.16b
	mov v17.16b, v19.16b
	add x16, x16, #2048
	sub x6, x6, #1
	cbnz x6, 21b
	eor v12.16b, v8.16b, v12.16b
	mov v8.16b, v4.16b
	mov v4.16b, v12.16b
	eor v13.16b, v9.16b, v13.16b
	mov v9.16b, v5.16b
	mov v5.16b, v13.16b
	eor v14.16b, v10.16b, v14.16b
	mov v10.16b, v6.16b
	mov v6.16b, v14.16b
	eor v15.16b, v11.16b, v15.16b
	mov v11.16b, v7.16b
	mov v7.16b, v15.16b
	sub x7, x7, #1
	cbnz x7, 20b
	ldr w6, [x5, #4096]
	dup v0.4s, w6
	eor v4.16b, v4.16b, v0.16b
	eor v5.16b, v5.16b, v0.16b
	eor v6.16b, v6.16b, v0.16b
	eor v7.16b, v7.16b, v0.16b
	add x5, x5, x17
	ldr w6, [x5, #4096]
	dup v0.4s, w6
	eor v8.16b, v8.16b, v0.16b
	eor v9.16b, v9.16b, v0.16b
	eor v10.16b, v10.16b, v0.16b
	eor v11.16b, v11.16b, v0.16b
	zip1 v20.4s, v8.4s, v4.4s
	zip2 v21.4s, v8.4s, v4.4s
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	str q20, [x4, #0]
	str q21, [x4, #16]
	zip1 v20.4s, v9.4s, v5.4s
	zip2 v21.4s, v9.4s, v5.4s
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	str q20, [x4, #32]
	str q21, [x4, #48]
	zip1 v20.4s, v10.4s, v6.4s
	zip2 v21.4s, v10.4s, v6.4s
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	str q20, [x4, #64]
	str q21, [x4, #80]
	zip1 v20.4s, v11.4s, v7.4s
	zip2 v21.4s, v11.4s, v7.4s
	rev32 v20.16b, v20.16b
	rev32 v21.16b, v21.16b
	str q20, [x4, #96]
	str q21, [x4, #112]
	ret
	.p2align 6
