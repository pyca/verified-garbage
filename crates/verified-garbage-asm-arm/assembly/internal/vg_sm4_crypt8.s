// The functions of `src/internal/vg_sm4_crypt8.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_crypt8:
	str lr, [r8, #1452]
	ldr r0, [r8, #256]
	ldr r1, [r8, #272]
	ldr r2, [r8, #288]
	ldr r3, [r8, #304]
	ldr r4, [r8, #320]
	ldr r5, [r8, #336]
	ldr r6, [r8, #352]
	ldr r7, [r8, #368]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #128]
	str r1, [r8, #132]
	str r2, [r8, #136]
	str r3, [r8, #140]
	str r4, [r8, #144]
	str r5, [r8, #148]
	str r6, [r8, #152]
	str r7, [r8, #156]
	ldr r0, [r8, #260]
	ldr r1, [r8, #276]
	ldr r2, [r8, #292]
	ldr r3, [r8, #308]
	ldr r4, [r8, #324]
	ldr r5, [r8, #340]
	ldr r6, [r8, #356]
	ldr r7, [r8, #372]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #160]
	str r1, [r8, #164]
	str r2, [r8, #168]
	str r3, [r8, #172]
	str r4, [r8, #176]
	str r5, [r8, #180]
	str r6, [r8, #184]
	str r7, [r8, #188]
	ldr r0, [r8, #264]
	ldr r1, [r8, #280]
	ldr r2, [r8, #296]
	ldr r3, [r8, #312]
	ldr r4, [r8, #328]
	ldr r5, [r8, #344]
	ldr r6, [r8, #360]
	ldr r7, [r8, #376]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #192]
	str r1, [r8, #196]
	str r2, [r8, #200]
	str r3, [r8, #204]
	str r4, [r8, #208]
	str r5, [r8, #212]
	str r6, [r8, #216]
	str r7, [r8, #220]
	ldr r0, [r8, #268]
	ldr r1, [r8, #284]
	ldr r2, [r8, #300]
	ldr r3, [r8, #316]
	ldr r4, [r8, #332]
	ldr r5, [r8, #348]
	ldr r6, [r8, #364]
	ldr r7, [r8, #380]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #224]
	str r1, [r8, #228]
	str r2, [r8, #232]
	str r3, [r8, #236]
	str r4, [r8, #240]
	str r5, [r8, #244]
	str r6, [r8, #248]
	str r7, [r8, #252]
	add r9, r8, #384
20:
	ldr r0, [r8, #160]
	ldr r10, [r8, #192]
	eor r0, r0, r10
	ldr r10, [r8, #224]
	eor r0, r0, r10
	ldr r10, [r9, #0]
	eor r0, r0, r10
	ldr r1, [r8, #164]
	ldr r10, [r8, #196]
	eor r1, r1, r10
	ldr r10, [r8, #228]
	eor r1, r1, r10
	ldr r10, [r9, #4]
	eor r1, r1, r10
	ldr r2, [r8, #168]
	ldr r10, [r8, #200]
	eor r2, r2, r10
	ldr r10, [r8, #232]
	eor r2, r2, r10
	ldr r10, [r9, #8]
	eor r2, r2, r10
	ldr r3, [r8, #172]
	ldr r10, [r8, #204]
	eor r3, r3, r10
	ldr r10, [r8, #236]
	eor r3, r3, r10
	ldr r10, [r9, #12]
	eor r3, r3, r10
	ldr r4, [r8, #176]
	ldr r10, [r8, #208]
	eor r4, r4, r10
	ldr r10, [r8, #240]
	eor r4, r4, r10
	ldr r10, [r9, #16]
	eor r4, r4, r10
	ldr r5, [r8, #180]
	ldr r10, [r8, #212]
	eor r5, r5, r10
	ldr r10, [r8, #244]
	eor r5, r5, r10
	ldr r10, [r9, #20]
	eor r5, r5, r10
	ldr r6, [r8, #184]
	ldr r10, [r8, #216]
	eor r6, r6, r10
	ldr r10, [r8, #248]
	eor r6, r6, r10
	ldr r10, [r9, #24]
	eor r6, r6, r10
	ldr r7, [r8, #188]
	ldr r10, [r8, #220]
	eor r7, r7, r10
	ldr r10, [r8, #252]
	eor r7, r7, r10
	ldr r10, [r9, #28]
	eor r7, r7, r10
	str r0, [r8, #0]
	eor r0, r3, r0
	eor r12, r4, r2
	eor r10, r7, r3
	eor lr, r7, r2
	str lr, [r8, #4]
	eor lr, r5, r12
	eor r2, r6, r2
	str r2, [r8, #8]
	eor r2, r5, r10
	str r2, [r8, #12]
	eor r2, r0, lr
	str r2, [r8, #16]
	eor r3, r3, lr
	str r3, [r8, #20]
	eor r4, r7, r4
	eor r2, r1, r10
	str r2, [r8, #24]
	eor r10, r7, r12
	str r10, [r8, #28]
	eor lr, r0, r10
	eor lr, r6, lr
	str lr, [r8, #32]
	eor r0, r1, r0
	and r2, lr, r2
	eor lr, r5, r0
	eor r5, r5, r10
	eor r10, r6, r5
	str r10, [r8, #36]
	eor r6, r6, r4
	eor r7, r7, r0
	str r7, [r8, #40]
	eor r4, r0, r4
	str r4, [r8, #44]
	bic r7, r10, r7
	eor r10, r1, r10
	str r10, [r8, #48]
	bic r3, lr, r3
	eor r0, r12, r0
	str r0, [r8, #52]
	eor r5, r1, r5
	str r5, [r8, #56]
	bic r5, r10, r5
	bic r0, r4, r0
	eor r7, r7, r0
	eor r4, r2, r5
	eor r3, r3, r5
	eor r3, r3, r7
	ldr r5, [r8, #16]
	and r5, r1, r5
	ldr r2, [r8, #8]
	ldr r10, [r8, #12]
	bic r10, r2, r10
	eor r10, r10, r5
	eor r7, r10, r7
	eor r12, r12, lr
	eor r7, r7, r12
	eor r10, lr, r2
	str r10, [r8, #60]
	ldr r12, [r8, #28]
	and r10, r10, r12
	eor r0, r10, r0
	eor r4, r4, r0
	ldr r10, [r8, #0]
	eor r12, r10, r12
	eor r10, r10, r6
	eor r2, r1, r2
	eor r6, lr, r6
	eor r4, r4, r6
	ldr r6, [r8, #4]
	eor r6, r3, r6
	bic r3, r2, r12
	eor r3, r3, r5
	eor r0, r3, r0
	eor r3, r1, r10
	eor r0, r0, r3
	eor r3, r6, r4
	eor r5, r7, r0
	bic r6, r7, r6
	eor r10, r4, r6
	eor r6, r0, r6
	bic r5, r10, r5
	orr r10, r3, r6
	eor r4, r10, r4
	eor r5, r5, r0
	str r5, [r8, #64]
	eor r10, r6, r5
	bic r0, r10, r0
	eor r7, r7, r5
	eor r7, r0, r7
	bic r2, r2, r4
	eor r10, r4, r5
	bic lr, lr, r7
	orr r12, r4, r12
	eor r0, r6, r0
	eor r6, r5, r7
	orr r0, r4, r0
	eor r0, r3, r0
	eor r4, r4, r0
	ldr r3, [r8, #16]
	bic r3, r3, r4
	str r3, [r8, #68]
	bic r4, r1, r4
	ldr r1, [r8, #20]
	orr r1, r7, r1
	ldr r3, [r8, #56]
	bic r3, r6, r3
	eor r5, r3, r12
	ldr r12, [r8, #48]
	and r6, r6, r12
	ldr r12, [r8, #44]
	and r12, r10, r12
	eor r4, r4, r12
	eor r6, r6, r12
	eor r7, r0, r7
	ldr r12, [r8, #60]
	bic r12, r12, r7
	eor r3, r3, r1
	str r3, [r8, #72]
	ldr r3, [r8, #28]
	bic r3, r3, r7
	eor r12, r12, r6
	str r12, [r8, #76]
	eor r1, r1, r3
	ldr r3, [r8, #52]
	bic r3, r10, r3
	eor r7, r10, r7
	eor r3, r3, lr
	ldr r12, [r8, #8]
	and r10, r0, r12
	eor r12, r10, r3
	eor r2, r2, r12
	ldr r12, [r8, #36]
	bic r12, r12, r7
	eor r10, r10, r12
	eor r12, r12, r1
	eor r6, r6, r12
	ldr r12, [r8, #12]
	bic r12, r0, r12
	ldr r0, [r8, #40]
	orr r0, r7, r0
	ldr r7, [r8, #68]
	eor r7, r7, r5
	eor r5, r12, r5
	eor r7, r6, r7
	eor r7, lr, r7
	eor r3, r3, r5
	eor lr, r0, r2
	eor r0, r0, r7
	eor r7, r10, r4
	eor r4, r6, r3
	ldr r6, [r8, #64]
	ldr r3, [r8, #32]
	bic r3, r3, r6
	eor r5, r3, r5
	ldr r10, [r8, #24]
	bic r6, r10, r6
	eor r6, r6, lr
	eor r6, r5, r6
	eor r1, r1, r5
	ldr r5, [r8, #76]
	eor r10, lr, r5
	eor r1, r2, r1
	eor r3, r3, r5
	ldr r5, [r8, #68]
	eor r2, r5, r10
	ldr r5, [r8, #72]
	eor r5, r10, r5
	eor r2, r12, r2
	mvn r1, r1
	mvn r2, r2
	mvn r4, r4
	mvn r6, r6
	mvn r7, r7
	ror lr, r6, #8
	eor r10, lr, lr, ror #8
	eor r10, r10, lr, ror #16
	eor r10, r10, r0
	eor r10, r10, r0, ror #24
	ldr r12, [r8, #128]
	eor r10, r10, r12
	str r10, [r8, #128]
	ror lr, r7, #8
	eor r10, lr, lr, ror #8
	eor r10, r10, lr, ror #16
	eor r10, r10, r1
	eor r10, r10, r1, ror #24
	ldr r12, [r8, #132]
	eor r10, r10, r12
	str r10, [r8, #132]
	eor r10, r0, r0, ror #8
	eor r10, r10, r0, ror #16
	eor r10, r10, r2
	eor r10, r10, r2, ror #24
	ldr r12, [r8, #136]
	eor r10, r10, r12
	str r10, [r8, #136]
	eor r10, r1, r1, ror #8
	eor r10, r10, r1, ror #16
	eor r10, r10, r3
	eor r10, r10, r3, ror #24
	ldr r12, [r8, #140]
	eor r10, r10, r12
	str r10, [r8, #140]
	eor r10, r2, r2, ror #8
	eor r10, r10, r2, ror #16
	eor r10, r10, r4
	eor r10, r10, r4, ror #24
	ldr r12, [r8, #144]
	eor r10, r10, r12
	str r10, [r8, #144]
	eor r10, r3, r3, ror #8
	eor r10, r10, r3, ror #16
	eor r10, r10, r5
	eor r10, r10, r5, ror #24
	ldr r12, [r8, #148]
	eor r10, r10, r12
	str r10, [r8, #148]
	eor r10, r4, r4, ror #8
	eor r10, r10, r4, ror #16
	eor r10, r10, r6
	eor r10, r10, r6, ror #24
	ldr r12, [r8, #152]
	eor r10, r10, r12
	str r10, [r8, #152]
	eor r10, r5, r5, ror #8
	eor r10, r10, r5, ror #16
	eor r10, r10, r7
	eor r10, r10, r7, ror #24
	ldr r12, [r8, #156]
	eor r10, r10, r12
	str r10, [r8, #156]
	ldr r0, [r8, #192]
	ldr r10, [r8, #224]
	eor r0, r0, r10
	ldr r10, [r8, #128]
	eor r0, r0, r10
	ldr r10, [r9, #32]
	eor r0, r0, r10
	ldr r1, [r8, #196]
	ldr r10, [r8, #228]
	eor r1, r1, r10
	ldr r10, [r8, #132]
	eor r1, r1, r10
	ldr r10, [r9, #36]
	eor r1, r1, r10
	ldr r2, [r8, #200]
	ldr r10, [r8, #232]
	eor r2, r2, r10
	ldr r10, [r8, #136]
	eor r2, r2, r10
	ldr r10, [r9, #40]
	eor r2, r2, r10
	ldr r3, [r8, #204]
	ldr r10, [r8, #236]
	eor r3, r3, r10
	ldr r10, [r8, #140]
	eor r3, r3, r10
	ldr r10, [r9, #44]
	eor r3, r3, r10
	ldr r4, [r8, #208]
	ldr r10, [r8, #240]
	eor r4, r4, r10
	ldr r10, [r8, #144]
	eor r4, r4, r10
	ldr r10, [r9, #48]
	eor r4, r4, r10
	ldr r5, [r8, #212]
	ldr r10, [r8, #244]
	eor r5, r5, r10
	ldr r10, [r8, #148]
	eor r5, r5, r10
	ldr r10, [r9, #52]
	eor r5, r5, r10
	ldr r6, [r8, #216]
	ldr r10, [r8, #248]
	eor r6, r6, r10
	ldr r10, [r8, #152]
	eor r6, r6, r10
	ldr r10, [r9, #56]
	eor r6, r6, r10
	ldr r7, [r8, #220]
	ldr r10, [r8, #252]
	eor r7, r7, r10
	ldr r10, [r8, #156]
	eor r7, r7, r10
	ldr r10, [r9, #60]
	eor r7, r7, r10
	str r0, [r8, #0]
	eor r0, r3, r0
	eor r12, r4, r2
	eor r10, r7, r3
	eor lr, r7, r2
	str lr, [r8, #4]
	eor lr, r5, r12
	eor r2, r6, r2
	str r2, [r8, #8]
	eor r2, r5, r10
	str r2, [r8, #12]
	eor r2, r0, lr
	str r2, [r8, #16]
	eor r3, r3, lr
	str r3, [r8, #20]
	eor r4, r7, r4
	eor r2, r1, r10
	str r2, [r8, #24]
	eor r10, r7, r12
	str r10, [r8, #28]
	eor lr, r0, r10
	eor lr, r6, lr
	str lr, [r8, #32]
	eor r0, r1, r0
	and r2, lr, r2
	eor lr, r5, r0
	eor r5, r5, r10
	eor r10, r6, r5
	str r10, [r8, #36]
	eor r6, r6, r4
	eor r7, r7, r0
	str r7, [r8, #40]
	eor r4, r0, r4
	str r4, [r8, #44]
	bic r7, r10, r7
	eor r10, r1, r10
	str r10, [r8, #48]
	bic r3, lr, r3
	eor r0, r12, r0
	str r0, [r8, #52]
	eor r5, r1, r5
	str r5, [r8, #56]
	bic r5, r10, r5
	bic r0, r4, r0
	eor r7, r7, r0
	eor r4, r2, r5
	eor r3, r3, r5
	eor r3, r3, r7
	ldr r5, [r8, #16]
	and r5, r1, r5
	ldr r2, [r8, #8]
	ldr r10, [r8, #12]
	bic r10, r2, r10
	eor r10, r10, r5
	eor r7, r10, r7
	eor r12, r12, lr
	eor r7, r7, r12
	eor r10, lr, r2
	str r10, [r8, #60]
	ldr r12, [r8, #28]
	and r10, r10, r12
	eor r0, r10, r0
	eor r4, r4, r0
	ldr r10, [r8, #0]
	eor r12, r10, r12
	eor r10, r10, r6
	eor r2, r1, r2
	eor r6, lr, r6
	eor r4, r4, r6
	ldr r6, [r8, #4]
	eor r6, r3, r6
	bic r3, r2, r12
	eor r3, r3, r5
	eor r0, r3, r0
	eor r3, r1, r10
	eor r0, r0, r3
	eor r3, r6, r4
	eor r5, r7, r0
	bic r6, r7, r6
	eor r10, r4, r6
	eor r6, r0, r6
	bic r5, r10, r5
	orr r10, r3, r6
	eor r4, r10, r4
	eor r5, r5, r0
	str r5, [r8, #64]
	eor r10, r6, r5
	bic r0, r10, r0
	eor r7, r7, r5
	eor r7, r0, r7
	bic r2, r2, r4
	eor r10, r4, r5
	bic lr, lr, r7
	orr r12, r4, r12
	eor r0, r6, r0
	eor r6, r5, r7
	orr r0, r4, r0
	eor r0, r3, r0
	eor r4, r4, r0
	ldr r3, [r8, #16]
	bic r3, r3, r4
	str r3, [r8, #68]
	bic r4, r1, r4
	ldr r1, [r8, #20]
	orr r1, r7, r1
	ldr r3, [r8, #56]
	bic r3, r6, r3
	eor r5, r3, r12
	ldr r12, [r8, #48]
	and r6, r6, r12
	ldr r12, [r8, #44]
	and r12, r10, r12
	eor r4, r4, r12
	eor r6, r6, r12
	eor r7, r0, r7
	ldr r12, [r8, #60]
	bic r12, r12, r7
	eor r3, r3, r1
	str r3, [r8, #72]
	ldr r3, [r8, #28]
	bic r3, r3, r7
	eor r12, r12, r6
	str r12, [r8, #76]
	eor r1, r1, r3
	ldr r3, [r8, #52]
	bic r3, r10, r3
	eor r7, r10, r7
	eor r3, r3, lr
	ldr r12, [r8, #8]
	and r10, r0, r12
	eor r12, r10, r3
	eor r2, r2, r12
	ldr r12, [r8, #36]
	bic r12, r12, r7
	eor r10, r10, r12
	eor r12, r12, r1
	eor r6, r6, r12
	ldr r12, [r8, #12]
	bic r12, r0, r12
	ldr r0, [r8, #40]
	orr r0, r7, r0
	ldr r7, [r8, #68]
	eor r7, r7, r5
	eor r5, r12, r5
	eor r7, r6, r7
	eor r7, lr, r7
	eor r3, r3, r5
	eor lr, r0, r2
	eor r0, r0, r7
	eor r7, r10, r4
	eor r4, r6, r3
	ldr r6, [r8, #64]
	ldr r3, [r8, #32]
	bic r3, r3, r6
	eor r5, r3, r5
	ldr r10, [r8, #24]
	bic r6, r10, r6
	eor r6, r6, lr
	eor r6, r5, r6
	eor r1, r1, r5
	ldr r5, [r8, #76]
	eor r10, lr, r5
	eor r1, r2, r1
	eor r3, r3, r5
	ldr r5, [r8, #68]
	eor r2, r5, r10
	ldr r5, [r8, #72]
	eor r5, r10, r5
	eor r2, r12, r2
	mvn r1, r1
	mvn r2, r2
	mvn r4, r4
	mvn r6, r6
	mvn r7, r7
	ror lr, r6, #8
	eor r10, lr, lr, ror #8
	eor r10, r10, lr, ror #16
	eor r10, r10, r0
	eor r10, r10, r0, ror #24
	ldr r12, [r8, #160]
	eor r10, r10, r12
	str r10, [r8, #160]
	ror lr, r7, #8
	eor r10, lr, lr, ror #8
	eor r10, r10, lr, ror #16
	eor r10, r10, r1
	eor r10, r10, r1, ror #24
	ldr r12, [r8, #164]
	eor r10, r10, r12
	str r10, [r8, #164]
	eor r10, r0, r0, ror #8
	eor r10, r10, r0, ror #16
	eor r10, r10, r2
	eor r10, r10, r2, ror #24
	ldr r12, [r8, #168]
	eor r10, r10, r12
	str r10, [r8, #168]
	eor r10, r1, r1, ror #8
	eor r10, r10, r1, ror #16
	eor r10, r10, r3
	eor r10, r10, r3, ror #24
	ldr r12, [r8, #172]
	eor r10, r10, r12
	str r10, [r8, #172]
	eor r10, r2, r2, ror #8
	eor r10, r10, r2, ror #16
	eor r10, r10, r4
	eor r10, r10, r4, ror #24
	ldr r12, [r8, #176]
	eor r10, r10, r12
	str r10, [r8, #176]
	eor r10, r3, r3, ror #8
	eor r10, r10, r3, ror #16
	eor r10, r10, r5
	eor r10, r10, r5, ror #24
	ldr r12, [r8, #180]
	eor r10, r10, r12
	str r10, [r8, #180]
	eor r10, r4, r4, ror #8
	eor r10, r10, r4, ror #16
	eor r10, r10, r6
	eor r10, r10, r6, ror #24
	ldr r12, [r8, #184]
	eor r10, r10, r12
	str r10, [r8, #184]
	eor r10, r5, r5, ror #8
	eor r10, r10, r5, ror #16
	eor r10, r10, r7
	eor r10, r10, r7, ror #24
	ldr r12, [r8, #188]
	eor r10, r10, r12
	str r10, [r8, #188]
	ldr r0, [r8, #224]
	ldr r10, [r8, #128]
	eor r0, r0, r10
	ldr r10, [r8, #160]
	eor r0, r0, r10
	ldr r10, [r9, #64]
	eor r0, r0, r10
	ldr r1, [r8, #228]
	ldr r10, [r8, #132]
	eor r1, r1, r10
	ldr r10, [r8, #164]
	eor r1, r1, r10
	ldr r10, [r9, #68]
	eor r1, r1, r10
	ldr r2, [r8, #232]
	ldr r10, [r8, #136]
	eor r2, r2, r10
	ldr r10, [r8, #168]
	eor r2, r2, r10
	ldr r10, [r9, #72]
	eor r2, r2, r10
	ldr r3, [r8, #236]
	ldr r10, [r8, #140]
	eor r3, r3, r10
	ldr r10, [r8, #172]
	eor r3, r3, r10
	ldr r10, [r9, #76]
	eor r3, r3, r10
	ldr r4, [r8, #240]
	ldr r10, [r8, #144]
	eor r4, r4, r10
	ldr r10, [r8, #176]
	eor r4, r4, r10
	ldr r10, [r9, #80]
	eor r4, r4, r10
	ldr r5, [r8, #244]
	ldr r10, [r8, #148]
	eor r5, r5, r10
	ldr r10, [r8, #180]
	eor r5, r5, r10
	ldr r10, [r9, #84]
	eor r5, r5, r10
	ldr r6, [r8, #248]
	ldr r10, [r8, #152]
	eor r6, r6, r10
	ldr r10, [r8, #184]
	eor r6, r6, r10
	ldr r10, [r9, #88]
	eor r6, r6, r10
	ldr r7, [r8, #252]
	ldr r10, [r8, #156]
	eor r7, r7, r10
	ldr r10, [r8, #188]
	eor r7, r7, r10
	ldr r10, [r9, #92]
	eor r7, r7, r10
	str r0, [r8, #0]
	eor r0, r3, r0
	eor r12, r4, r2
	eor r10, r7, r3
	eor lr, r7, r2
	str lr, [r8, #4]
	eor lr, r5, r12
	eor r2, r6, r2
	str r2, [r8, #8]
	eor r2, r5, r10
	str r2, [r8, #12]
	eor r2, r0, lr
	str r2, [r8, #16]
	eor r3, r3, lr
	str r3, [r8, #20]
	eor r4, r7, r4
	eor r2, r1, r10
	str r2, [r8, #24]
	eor r10, r7, r12
	str r10, [r8, #28]
	eor lr, r0, r10
	eor lr, r6, lr
	str lr, [r8, #32]
	eor r0, r1, r0
	and r2, lr, r2
	eor lr, r5, r0
	eor r5, r5, r10
	eor r10, r6, r5
	str r10, [r8, #36]
	eor r6, r6, r4
	eor r7, r7, r0
	str r7, [r8, #40]
	eor r4, r0, r4
	str r4, [r8, #44]
	bic r7, r10, r7
	eor r10, r1, r10
	str r10, [r8, #48]
	bic r3, lr, r3
	eor r0, r12, r0
	str r0, [r8, #52]
	eor r5, r1, r5
	str r5, [r8, #56]
	bic r5, r10, r5
	bic r0, r4, r0
	eor r7, r7, r0
	eor r4, r2, r5
	eor r3, r3, r5
	eor r3, r3, r7
	ldr r5, [r8, #16]
	and r5, r1, r5
	ldr r2, [r8, #8]
	ldr r10, [r8, #12]
	bic r10, r2, r10
	eor r10, r10, r5
	eor r7, r10, r7
	eor r12, r12, lr
	eor r7, r7, r12
	eor r10, lr, r2
	str r10, [r8, #60]
	ldr r12, [r8, #28]
	and r10, r10, r12
	eor r0, r10, r0
	eor r4, r4, r0
	ldr r10, [r8, #0]
	eor r12, r10, r12
	eor r10, r10, r6
	eor r2, r1, r2
	eor r6, lr, r6
	eor r4, r4, r6
	ldr r6, [r8, #4]
	eor r6, r3, r6
	bic r3, r2, r12
	eor r3, r3, r5
	eor r0, r3, r0
	eor r3, r1, r10
	eor r0, r0, r3
	eor r3, r6, r4
	eor r5, r7, r0
	bic r6, r7, r6
	eor r10, r4, r6
	eor r6, r0, r6
	bic r5, r10, r5
	orr r10, r3, r6
	eor r4, r10, r4
	eor r5, r5, r0
	str r5, [r8, #64]
	eor r10, r6, r5
	bic r0, r10, r0
	eor r7, r7, r5
	eor r7, r0, r7
	bic r2, r2, r4
	eor r10, r4, r5
	bic lr, lr, r7
	orr r12, r4, r12
	eor r0, r6, r0
	eor r6, r5, r7
	orr r0, r4, r0
	eor r0, r3, r0
	eor r4, r4, r0
	ldr r3, [r8, #16]
	bic r3, r3, r4
	str r3, [r8, #68]
	bic r4, r1, r4
	ldr r1, [r8, #20]
	orr r1, r7, r1
	ldr r3, [r8, #56]
	bic r3, r6, r3
	eor r5, r3, r12
	ldr r12, [r8, #48]
	and r6, r6, r12
	ldr r12, [r8, #44]
	and r12, r10, r12
	eor r4, r4, r12
	eor r6, r6, r12
	eor r7, r0, r7
	ldr r12, [r8, #60]
	bic r12, r12, r7
	eor r3, r3, r1
	str r3, [r8, #72]
	ldr r3, [r8, #28]
	bic r3, r3, r7
	eor r12, r12, r6
	str r12, [r8, #76]
	eor r1, r1, r3
	ldr r3, [r8, #52]
	bic r3, r10, r3
	eor r7, r10, r7
	eor r3, r3, lr
	ldr r12, [r8, #8]
	and r10, r0, r12
	eor r12, r10, r3
	eor r2, r2, r12
	ldr r12, [r8, #36]
	bic r12, r12, r7
	eor r10, r10, r12
	eor r12, r12, r1
	eor r6, r6, r12
	ldr r12, [r8, #12]
	bic r12, r0, r12
	ldr r0, [r8, #40]
	orr r0, r7, r0
	ldr r7, [r8, #68]
	eor r7, r7, r5
	eor r5, r12, r5
	eor r7, r6, r7
	eor r7, lr, r7
	eor r3, r3, r5
	eor lr, r0, r2
	eor r0, r0, r7
	eor r7, r10, r4
	eor r4, r6, r3
	ldr r6, [r8, #64]
	ldr r3, [r8, #32]
	bic r3, r3, r6
	eor r5, r3, r5
	ldr r10, [r8, #24]
	bic r6, r10, r6
	eor r6, r6, lr
	eor r6, r5, r6
	eor r1, r1, r5
	ldr r5, [r8, #76]
	eor r10, lr, r5
	eor r1, r2, r1
	eor r3, r3, r5
	ldr r5, [r8, #68]
	eor r2, r5, r10
	ldr r5, [r8, #72]
	eor r5, r10, r5
	eor r2, r12, r2
	mvn r1, r1
	mvn r2, r2
	mvn r4, r4
	mvn r6, r6
	mvn r7, r7
	ror lr, r6, #8
	eor r10, lr, lr, ror #8
	eor r10, r10, lr, ror #16
	eor r10, r10, r0
	eor r10, r10, r0, ror #24
	ldr r12, [r8, #192]
	eor r10, r10, r12
	str r10, [r8, #192]
	ror lr, r7, #8
	eor r10, lr, lr, ror #8
	eor r10, r10, lr, ror #16
	eor r10, r10, r1
	eor r10, r10, r1, ror #24
	ldr r12, [r8, #196]
	eor r10, r10, r12
	str r10, [r8, #196]
	eor r10, r0, r0, ror #8
	eor r10, r10, r0, ror #16
	eor r10, r10, r2
	eor r10, r10, r2, ror #24
	ldr r12, [r8, #200]
	eor r10, r10, r12
	str r10, [r8, #200]
	eor r10, r1, r1, ror #8
	eor r10, r10, r1, ror #16
	eor r10, r10, r3
	eor r10, r10, r3, ror #24
	ldr r12, [r8, #204]
	eor r10, r10, r12
	str r10, [r8, #204]
	eor r10, r2, r2, ror #8
	eor r10, r10, r2, ror #16
	eor r10, r10, r4
	eor r10, r10, r4, ror #24
	ldr r12, [r8, #208]
	eor r10, r10, r12
	str r10, [r8, #208]
	eor r10, r3, r3, ror #8
	eor r10, r10, r3, ror #16
	eor r10, r10, r5
	eor r10, r10, r5, ror #24
	ldr r12, [r8, #212]
	eor r10, r10, r12
	str r10, [r8, #212]
	eor r10, r4, r4, ror #8
	eor r10, r10, r4, ror #16
	eor r10, r10, r6
	eor r10, r10, r6, ror #24
	ldr r12, [r8, #216]
	eor r10, r10, r12
	str r10, [r8, #216]
	eor r10, r5, r5, ror #8
	eor r10, r10, r5, ror #16
	eor r10, r10, r7
	eor r10, r10, r7, ror #24
	ldr r12, [r8, #220]
	eor r10, r10, r12
	str r10, [r8, #220]
	ldr r0, [r8, #128]
	ldr r10, [r8, #160]
	eor r0, r0, r10
	ldr r10, [r8, #192]
	eor r0, r0, r10
	ldr r10, [r9, #96]
	eor r0, r0, r10
	ldr r1, [r8, #132]
	ldr r10, [r8, #164]
	eor r1, r1, r10
	ldr r10, [r8, #196]
	eor r1, r1, r10
	ldr r10, [r9, #100]
	eor r1, r1, r10
	ldr r2, [r8, #136]
	ldr r10, [r8, #168]
	eor r2, r2, r10
	ldr r10, [r8, #200]
	eor r2, r2, r10
	ldr r10, [r9, #104]
	eor r2, r2, r10
	ldr r3, [r8, #140]
	ldr r10, [r8, #172]
	eor r3, r3, r10
	ldr r10, [r8, #204]
	eor r3, r3, r10
	ldr r10, [r9, #108]
	eor r3, r3, r10
	ldr r4, [r8, #144]
	ldr r10, [r8, #176]
	eor r4, r4, r10
	ldr r10, [r8, #208]
	eor r4, r4, r10
	ldr r10, [r9, #112]
	eor r4, r4, r10
	ldr r5, [r8, #148]
	ldr r10, [r8, #180]
	eor r5, r5, r10
	ldr r10, [r8, #212]
	eor r5, r5, r10
	ldr r10, [r9, #116]
	eor r5, r5, r10
	ldr r6, [r8, #152]
	ldr r10, [r8, #184]
	eor r6, r6, r10
	ldr r10, [r8, #216]
	eor r6, r6, r10
	ldr r10, [r9, #120]
	eor r6, r6, r10
	ldr r7, [r8, #156]
	ldr r10, [r8, #188]
	eor r7, r7, r10
	ldr r10, [r8, #220]
	eor r7, r7, r10
	ldr r10, [r9, #124]
	eor r7, r7, r10
	str r0, [r8, #0]
	eor r0, r3, r0
	eor r12, r4, r2
	eor r10, r7, r3
	eor lr, r7, r2
	str lr, [r8, #4]
	eor lr, r5, r12
	eor r2, r6, r2
	str r2, [r8, #8]
	eor r2, r5, r10
	str r2, [r8, #12]
	eor r2, r0, lr
	str r2, [r8, #16]
	eor r3, r3, lr
	str r3, [r8, #20]
	eor r4, r7, r4
	eor r2, r1, r10
	str r2, [r8, #24]
	eor r10, r7, r12
	str r10, [r8, #28]
	eor lr, r0, r10
	eor lr, r6, lr
	str lr, [r8, #32]
	eor r0, r1, r0
	and r2, lr, r2
	eor lr, r5, r0
	eor r5, r5, r10
	eor r10, r6, r5
	str r10, [r8, #36]
	eor r6, r6, r4
	eor r7, r7, r0
	str r7, [r8, #40]
	eor r4, r0, r4
	str r4, [r8, #44]
	bic r7, r10, r7
	eor r10, r1, r10
	str r10, [r8, #48]
	bic r3, lr, r3
	eor r0, r12, r0
	str r0, [r8, #52]
	eor r5, r1, r5
	str r5, [r8, #56]
	bic r5, r10, r5
	bic r0, r4, r0
	eor r7, r7, r0
	eor r4, r2, r5
	eor r3, r3, r5
	eor r3, r3, r7
	ldr r5, [r8, #16]
	and r5, r1, r5
	ldr r2, [r8, #8]
	ldr r10, [r8, #12]
	bic r10, r2, r10
	eor r10, r10, r5
	eor r7, r10, r7
	eor r12, r12, lr
	eor r7, r7, r12
	eor r10, lr, r2
	str r10, [r8, #60]
	ldr r12, [r8, #28]
	and r10, r10, r12
	eor r0, r10, r0
	eor r4, r4, r0
	ldr r10, [r8, #0]
	eor r12, r10, r12
	eor r10, r10, r6
	eor r2, r1, r2
	eor r6, lr, r6
	eor r4, r4, r6
	ldr r6, [r8, #4]
	eor r6, r3, r6
	bic r3, r2, r12
	eor r3, r3, r5
	eor r0, r3, r0
	eor r3, r1, r10
	eor r0, r0, r3
	eor r3, r6, r4
	eor r5, r7, r0
	bic r6, r7, r6
	eor r10, r4, r6
	eor r6, r0, r6
	bic r5, r10, r5
	orr r10, r3, r6
	eor r4, r10, r4
	eor r5, r5, r0
	str r5, [r8, #64]
	eor r10, r6, r5
	bic r0, r10, r0
	eor r7, r7, r5
	eor r7, r0, r7
	bic r2, r2, r4
	eor r10, r4, r5
	bic lr, lr, r7
	orr r12, r4, r12
	eor r0, r6, r0
	eor r6, r5, r7
	orr r0, r4, r0
	eor r0, r3, r0
	eor r4, r4, r0
	ldr r3, [r8, #16]
	bic r3, r3, r4
	str r3, [r8, #68]
	bic r4, r1, r4
	ldr r1, [r8, #20]
	orr r1, r7, r1
	ldr r3, [r8, #56]
	bic r3, r6, r3
	eor r5, r3, r12
	ldr r12, [r8, #48]
	and r6, r6, r12
	ldr r12, [r8, #44]
	and r12, r10, r12
	eor r4, r4, r12
	eor r6, r6, r12
	eor r7, r0, r7
	ldr r12, [r8, #60]
	bic r12, r12, r7
	eor r3, r3, r1
	str r3, [r8, #72]
	ldr r3, [r8, #28]
	bic r3, r3, r7
	eor r12, r12, r6
	str r12, [r8, #76]
	eor r1, r1, r3
	ldr r3, [r8, #52]
	bic r3, r10, r3
	eor r7, r10, r7
	eor r3, r3, lr
	ldr r12, [r8, #8]
	and r10, r0, r12
	eor r12, r10, r3
	eor r2, r2, r12
	ldr r12, [r8, #36]
	bic r12, r12, r7
	eor r10, r10, r12
	eor r12, r12, r1
	eor r6, r6, r12
	ldr r12, [r8, #12]
	bic r12, r0, r12
	ldr r0, [r8, #40]
	orr r0, r7, r0
	ldr r7, [r8, #68]
	eor r7, r7, r5
	eor r5, r12, r5
	eor r7, r6, r7
	eor r7, lr, r7
	eor r3, r3, r5
	eor lr, r0, r2
	eor r0, r0, r7
	eor r7, r10, r4
	eor r4, r6, r3
	ldr r6, [r8, #64]
	ldr r3, [r8, #32]
	bic r3, r3, r6
	eor r5, r3, r5
	ldr r10, [r8, #24]
	bic r6, r10, r6
	eor r6, r6, lr
	eor r6, r5, r6
	eor r1, r1, r5
	ldr r5, [r8, #76]
	eor r10, lr, r5
	eor r1, r2, r1
	eor r3, r3, r5
	ldr r5, [r8, #68]
	eor r2, r5, r10
	ldr r5, [r8, #72]
	eor r5, r10, r5
	eor r2, r12, r2
	mvn r1, r1
	mvn r2, r2
	mvn r4, r4
	mvn r6, r6
	mvn r7, r7
	ror lr, r6, #8
	eor r10, lr, lr, ror #8
	eor r10, r10, lr, ror #16
	eor r10, r10, r0
	eor r10, r10, r0, ror #24
	ldr r12, [r8, #224]
	eor r10, r10, r12
	str r10, [r8, #224]
	ror lr, r7, #8
	eor r10, lr, lr, ror #8
	eor r10, r10, lr, ror #16
	eor r10, r10, r1
	eor r10, r10, r1, ror #24
	ldr r12, [r8, #228]
	eor r10, r10, r12
	str r10, [r8, #228]
	eor r10, r0, r0, ror #8
	eor r10, r10, r0, ror #16
	eor r10, r10, r2
	eor r10, r10, r2, ror #24
	ldr r12, [r8, #232]
	eor r10, r10, r12
	str r10, [r8, #232]
	eor r10, r1, r1, ror #8
	eor r10, r10, r1, ror #16
	eor r10, r10, r3
	eor r10, r10, r3, ror #24
	ldr r12, [r8, #236]
	eor r10, r10, r12
	str r10, [r8, #236]
	eor r10, r2, r2, ror #8
	eor r10, r10, r2, ror #16
	eor r10, r10, r4
	eor r10, r10, r4, ror #24
	ldr r12, [r8, #240]
	eor r10, r10, r12
	str r10, [r8, #240]
	eor r10, r3, r3, ror #8
	eor r10, r10, r3, ror #16
	eor r10, r10, r5
	eor r10, r10, r5, ror #24
	ldr r12, [r8, #244]
	eor r10, r10, r12
	str r10, [r8, #244]
	eor r10, r4, r4, ror #8
	eor r10, r10, r4, ror #16
	eor r10, r10, r6
	eor r10, r10, r6, ror #24
	ldr r12, [r8, #248]
	eor r10, r10, r12
	str r10, [r8, #248]
	eor r10, r5, r5, ror #8
	eor r10, r10, r5, ror #16
	eor r10, r10, r7
	eor r10, r10, r7, ror #24
	ldr r12, [r8, #252]
	eor r10, r10, r12
	str r10, [r8, #252]
	add r9, r9, #128
	sub r10, r9, r8
	cmp r10, #1408
	bne 20b
	ldr r0, [r8, #224]
	ldr r1, [r8, #228]
	ldr r2, [r8, #232]
	ldr r3, [r8, #236]
	ldr r4, [r8, #240]
	ldr r5, [r8, #244]
	ldr r6, [r8, #248]
	ldr r7, [r8, #252]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #256]
	str r1, [r8, #272]
	str r2, [r8, #288]
	str r3, [r8, #304]
	str r4, [r8, #320]
	str r5, [r8, #336]
	str r6, [r8, #352]
	str r7, [r8, #368]
	ldr r0, [r8, #192]
	ldr r1, [r8, #196]
	ldr r2, [r8, #200]
	ldr r3, [r8, #204]
	ldr r4, [r8, #208]
	ldr r5, [r8, #212]
	ldr r6, [r8, #216]
	ldr r7, [r8, #220]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #260]
	str r1, [r8, #276]
	str r2, [r8, #292]
	str r3, [r8, #308]
	str r4, [r8, #324]
	str r5, [r8, #340]
	str r6, [r8, #356]
	str r7, [r8, #372]
	ldr r0, [r8, #160]
	ldr r1, [r8, #164]
	ldr r2, [r8, #168]
	ldr r3, [r8, #172]
	ldr r4, [r8, #176]
	ldr r5, [r8, #180]
	ldr r6, [r8, #184]
	ldr r7, [r8, #188]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #264]
	str r1, [r8, #280]
	str r2, [r8, #296]
	str r3, [r8, #312]
	str r4, [r8, #328]
	str r5, [r8, #344]
	str r6, [r8, #360]
	str r7, [r8, #376]
	ldr r0, [r8, #128]
	ldr r1, [r8, #132]
	ldr r2, [r8, #136]
	ldr r3, [r8, #140]
	ldr r4, [r8, #144]
	ldr r5, [r8, #148]
	ldr r6, [r8, #152]
	ldr r7, [r8, #156]
	movw r12, #3855
	movt r12, #3855
	eor r10, r4, r0, lsr #4
	and r10, r10, r12
	eor r4, r4, r10
	eor r0, r0, r10, ror #28
	eor r10, r5, r1, lsr #4
	and r10, r10, r12
	eor r5, r5, r10
	eor r1, r1, r10, ror #28
	eor r10, r6, r2, lsr #4
	and r10, r10, r12
	eor r6, r6, r10
	eor r2, r2, r10, ror #28
	eor r10, r7, r3, lsr #4
	and r10, r10, r12
	eor r7, r7, r10
	eor r3, r3, r10, ror #28
	movw r12, #13107
	movt r12, #13107
	eor r10, r2, r0, lsr #2
	and r10, r10, r12
	eor r2, r2, r10
	eor r0, r0, r10, ror #30
	eor r10, r3, r1, lsr #2
	and r10, r10, r12
	eor r3, r3, r10
	eor r1, r1, r10, ror #30
	eor r10, r6, r4, lsr #2
	and r10, r10, r12
	eor r6, r6, r10
	eor r4, r4, r10, ror #30
	eor r10, r7, r5, lsr #2
	and r10, r10, r12
	eor r7, r7, r10
	eor r5, r5, r10, ror #30
	movw r12, #21845
	movt r12, #21845
	eor r10, r1, r0, lsr #1
	and r10, r10, r12
	eor r1, r1, r10
	eor r0, r0, r10, ror #31
	eor r10, r3, r2, lsr #1
	and r10, r10, r12
	eor r3, r3, r10
	eor r2, r2, r10, ror #31
	eor r10, r5, r4, lsr #1
	and r10, r10, r12
	eor r5, r5, r10
	eor r4, r4, r10, ror #31
	eor r10, r7, r6, lsr #1
	and r10, r10, r12
	eor r7, r7, r10
	eor r6, r6, r10, ror #31
	str r0, [r8, #268]
	str r1, [r8, #284]
	str r2, [r8, #300]
	str r3, [r8, #316]
	str r4, [r8, #332]
	str r5, [r8, #348]
	str r6, [r8, #364]
	str r7, [r8, #380]
	ldr lr, [r8, #1452]
	bx lr
	.p2align 6
