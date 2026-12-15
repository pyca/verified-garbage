// The functions of `src/internal/vg_ec256_select_on_curve.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec256_select_on_curve:
	mov r12, r0
	ldr r5, [r12, #1376]
	ldr r4, [r12, #1380]
	orr r5, r5, r4
	ldr r4, [r12, #1384]
	orr r5, r5, r4
	ldr r4, [r12, #1388]
	orr r5, r5, r4
	ldr r4, [r12, #1392]
	orr r5, r5, r4
	ldr r4, [r12, #1396]
	orr r5, r5, r4
	ldr r4, [r12, #1400]
	orr r5, r5, r4
	ldr r4, [r12, #1404]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r4, #0
	sub r5, r4, r5
	sub r5, r5, #1
	ldr r4, [r12, #1472]
	and r4, r4, r5
	str r4, [r12, #1472]
	ldr r10, [r12, #1472]
	ldr r4, [r12, #320]
	ldr r5, [r12, #1152]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1280]
	ldr r4, [r12, #324]
	ldr r5, [r12, #1156]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1284]
	ldr r4, [r12, #328]
	ldr r5, [r12, #1160]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1288]
	ldr r4, [r12, #332]
	ldr r5, [r12, #1164]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1292]
	ldr r4, [r12, #336]
	ldr r5, [r12, #1168]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1296]
	ldr r4, [r12, #340]
	ldr r5, [r12, #1172]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1300]
	ldr r4, [r12, #344]
	ldr r5, [r12, #1176]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1304]
	ldr r4, [r12, #348]
	ldr r5, [r12, #1180]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1308]
	ldr r4, [r12, #352]
	ldr r5, [r12, #1184]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1440]
	ldr r4, [r12, #356]
	ldr r5, [r12, #1188]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1444]
	ldr r4, [r12, #360]
	ldr r5, [r12, #1192]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1448]
	ldr r4, [r12, #364]
	ldr r5, [r12, #1196]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1452]
	ldr r4, [r12, #368]
	ldr r5, [r12, #1200]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1456]
	ldr r4, [r12, #372]
	ldr r5, [r12, #1204]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1460]
	ldr r4, [r12, #376]
	ldr r5, [r12, #1208]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1464]
	ldr r4, [r12, #380]
	ldr r5, [r12, #1212]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1468]
	bx lr
	.p2align 6
