// The functions of `src/internal/vg_camellia_crypt8.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_crypt8:
	str lr, [r8, #2516]
	add lr, r8, #2528
	ldr r0, [lr, #0]
	ldr r1, [lr, #16]
	ldr r2, [lr, #32]
	ldr r3, [lr, #48]
	ldr r4, [lr, #64]
	ldr r5, [lr, #80]
	ldr r6, [lr, #96]
	ldr r7, [lr, #112]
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
	ldr r0, [lr, #4]
	ldr r1, [lr, #20]
	ldr r2, [lr, #36]
	ldr r3, [lr, #52]
	ldr r4, [lr, #68]
	ldr r5, [lr, #84]
	ldr r6, [lr, #100]
	ldr r7, [lr, #116]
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
	ldr r0, [lr, #8]
	ldr r1, [lr, #24]
	ldr r2, [lr, #40]
	ldr r3, [lr, #56]
	ldr r4, [lr, #72]
	ldr r5, [lr, #88]
	ldr r6, [lr, #104]
	ldr r7, [lr, #120]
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
	ldr r0, [lr, #12]
	ldr r1, [lr, #28]
	ldr r2, [lr, #44]
	ldr r3, [lr, #60]
	ldr r4, [lr, #76]
	ldr r5, [lr, #92]
	ldr r6, [lr, #108]
	ldr r7, [lr, #124]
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
	str r1, [r8, #260]
	str r2, [r8, #264]
	str r3, [r8, #268]
	str r4, [r8, #272]
	str r5, [r8, #276]
	str r6, [r8, #280]
	str r7, [r8, #284]
	add r9, r8, #288
	ldr r12, [r8, #160]
	ldr r10, [r9, #0]
	eor r12, r12, r10
	str r12, [r8, #160]
	ldr r12, [r8, #164]
	ldr r10, [r9, #4]
	eor r12, r12, r10
	str r12, [r8, #164]
	ldr r12, [r8, #168]
	ldr r10, [r9, #8]
	eor r12, r12, r10
	str r12, [r8, #168]
	ldr r12, [r8, #172]
	ldr r10, [r9, #12]
	eor r12, r12, r10
	str r12, [r8, #172]
	ldr r12, [r8, #176]
	ldr r10, [r9, #16]
	eor r12, r12, r10
	str r12, [r8, #176]
	ldr r12, [r8, #180]
	ldr r10, [r9, #20]
	eor r12, r12, r10
	str r12, [r8, #180]
	ldr r12, [r8, #184]
	ldr r10, [r9, #24]
	eor r12, r12, r10
	str r12, [r8, #184]
	ldr r12, [r8, #188]
	ldr r10, [r9, #28]
	eor r12, r12, r10
	str r12, [r8, #188]
	ldr r12, [r8, #192]
	ldr r10, [r9, #32]
	eor r12, r12, r10
	str r12, [r8, #192]
	ldr r12, [r8, #196]
	ldr r10, [r9, #36]
	eor r12, r12, r10
	str r12, [r8, #196]
	ldr r12, [r8, #200]
	ldr r10, [r9, #40]
	eor r12, r12, r10
	str r12, [r8, #200]
	ldr r12, [r8, #204]
	ldr r10, [r9, #44]
	eor r12, r12, r10
	str r12, [r8, #204]
	ldr r12, [r8, #208]
	ldr r10, [r9, #48]
	eor r12, r12, r10
	str r12, [r8, #208]
	ldr r12, [r8, #212]
	ldr r10, [r9, #52]
	eor r12, r12, r10
	str r12, [r8, #212]
	ldr r12, [r8, #216]
	ldr r10, [r9, #56]
	eor r12, r12, r10
	str r12, [r8, #216]
	ldr r12, [r8, #220]
	ldr r10, [r9, #60]
	eor r12, r12, r10
	str r12, [r8, #220]
	ldr r12, [r8, #224]
	ldr r10, [r9, #64]
	eor r12, r12, r10
	str r12, [r8, #224]
	ldr r12, [r8, #228]
	ldr r10, [r9, #68]
	eor r12, r12, r10
	str r12, [r8, #228]
	ldr r12, [r8, #232]
	ldr r10, [r9, #72]
	eor r12, r12, r10
	str r12, [r8, #232]
	ldr r12, [r8, #236]
	ldr r10, [r9, #76]
	eor r12, r12, r10
	str r12, [r8, #236]
	ldr r12, [r8, #240]
	ldr r10, [r9, #80]
	eor r12, r12, r10
	str r12, [r8, #240]
	ldr r12, [r8, #244]
	ldr r10, [r9, #84]
	eor r12, r12, r10
	str r12, [r8, #244]
	ldr r12, [r8, #248]
	ldr r10, [r9, #88]
	eor r12, r12, r10
	str r12, [r8, #248]
	ldr r12, [r8, #252]
	ldr r10, [r9, #92]
	eor r12, r12, r10
	str r12, [r8, #252]
	ldr r12, [r8, #256]
	ldr r10, [r9, #96]
	eor r12, r12, r10
	str r12, [r8, #256]
	ldr r12, [r8, #260]
	ldr r10, [r9, #100]
	eor r12, r12, r10
	str r12, [r8, #260]
	ldr r12, [r8, #264]
	ldr r10, [r9, #104]
	eor r12, r12, r10
	str r12, [r8, #264]
	ldr r12, [r8, #268]
	ldr r10, [r9, #108]
	eor r12, r12, r10
	str r12, [r8, #268]
	ldr r12, [r8, #272]
	ldr r10, [r9, #112]
	eor r12, r12, r10
	str r12, [r8, #272]
	ldr r12, [r8, #276]
	ldr r10, [r9, #116]
	eor r12, r12, r10
	str r12, [r8, #276]
	ldr r12, [r8, #280]
	ldr r10, [r9, #120]
	eor r12, r12, r10
	str r12, [r8, #280]
	ldr r12, [r8, #284]
	ldr r10, [r9, #124]
	eor r12, r12, r10
	str r12, [r8, #284]
	add r9, r9, #128
20:
	add r10, r9, #384
	str r10, [r8, #2464]
21:
	ldr r0, [r8, #160]
	ldr r10, [r9, #0]
	eor r0, r0, r10
	ldr r1, [r8, #164]
	ldr r10, [r9, #4]
	eor r1, r1, r10
	ldr r2, [r8, #168]
	ldr r10, [r9, #8]
	eor r2, r2, r10
	ldr r3, [r8, #172]
	ldr r10, [r9, #12]
	eor r3, r3, r10
	ldr r4, [r8, #176]
	ldr r10, [r9, #16]
	eor r4, r4, r10
	ldr r5, [r8, #180]
	ldr r10, [r9, #20]
	eor r5, r5, r10
	ldr r6, [r8, #184]
	ldr r10, [r9, #24]
	eor r6, r6, r10
	ldr r7, [r8, #188]
	ldr r10, [r9, #28]
	eor r7, r7, r10
	mov r12, r7
	eor r10, r7, r6
	and r10, r10, #4278190080
	eor r7, r7, r10
	eor r10, r6, r5
	and r10, r10, #4278190080
	eor r6, r6, r10
	eor r10, r5, r4
	and r10, r10, #4278190080
	eor r5, r5, r10
	eor r10, r4, r3
	and r10, r10, #4278190080
	eor r4, r4, r10
	eor r10, r3, r2
	and r10, r10, #4278190080
	eor r3, r3, r10
	eor r10, r2, r1
	and r10, r10, #4278190080
	eor r2, r2, r10
	eor r10, r1, r0
	and r10, r10, #4278190080
	eor r1, r1, r10
	eor r10, r0, r12
	and r10, r10, #4278190080
	eor r0, r0, r10
	str r7, [r8, #0]
	eor r12, r7, r1
	eor lr, r3, r0
	str lr, [r8, #4]
	eor lr, r2, r12
	eor r7, r7, r6
	eor r10, r5, r3
	eor r3, r6, r3
	eor r7, r4, r7
	str r7, [r8, #8]
	eor r3, lr, r3
	str r3, [r8, #12]
	eor r3, r5, r1
	eor r7, r6, r0
	eor r6, r6, r10
	eor r12, r12, r6
	str r12, [r8, #16]
	eor r12, r4, r1
	eor r6, r1, r6
	str r6, [r8, #20]
	eor r6, r5, r0
	eor r0, r0, r10
	eor r1, r4, r7
	str r1, [r8, #24]
	eor r4, r4, lr
	str r4, [r8, #28]
	eor r5, r5, lr
	str r5, [r8, #32]
	eor r6, r4, r6
	str r6, [r8, #36]
	bic r6, r4, r6
	eor r4, r10, r4
	str r4, [r8, #40]
	and r4, r1, r4
	eor r5, r10, r12
	eor r1, r2, r7
	eor r3, r1, r3
	str r3, [r8, #44]
	eor r5, r1, r5
	str r5, [r8, #48]
	eor r1, r0, r12
	str r1, [r8, #52]
	orr r5, r1, r5
	eor r1, r2, r12
	str r1, [r8, #56]
	ldr r12, [r8, #8]
	bic r1, r12, r1
	ldr r12, [r8, #0]
	orr r3, r12, r3
	eor r6, r6, r1
	eor r3, r3, r1
	eor r1, lr, r7
	eor r7, r12, r7
	str r7, [r8, #60]
	ldr r12, [r8, #20]
	orr r7, r12, r7
	eor r5, r5, r4
	eor r4, r7, r4
	eor r7, lr, r2
	eor r12, r7, r0
	eor r10, r10, r1
	eor r6, r6, r4
	eor r2, r2, r0
	eor r0, lr, r0
	eor r3, r3, r5
	eor r3, r3, r10
	eor r6, r6, r12
	bic lr, r2, r0
	ldr r10, [r8, #16]
	ldr r12, [r8, #32]
	and r10, r10, r12
	eor r12, r10, lr
	eor r5, r12, r5
	ldr r12, [r8, #4]
	bic r10, r1, r12
	eor r5, r5, r7
	eor r7, r10, lr
	and r10, r3, r5
	eor r4, r7, r4
	ldr r7, [r8, #12]
	eor r4, r4, r7
	eor r7, r6, r10
	eor lr, r5, r4
	bic r7, lr, r7
	eor r7, r7, r4
	eor lr, r4, r10
	eor r10, lr, r7
	eor r3, r3, r6
	and r4, r4, r10
	bic r10, lr, r3
	eor lr, lr, r4
	eor r5, r5, r7
	eor r6, r10, r6
	orr r12, r6, r12
	bic r1, r1, r6
	bic lr, lr, r6
	eor r4, r4, r5
	eor r3, r3, lr
	eor r5, r6, r3
	bic r0, r5, r0
	eor r0, r0, r12
	str r0, [r8, #64]
	ldr r0, [r8, #16]
	bic r0, r0, r3
	str r0, [r8, #68]
	ldr r0, [r8, #36]
	bic r0, r7, r0
	and r5, r5, r2
	str r5, [r8, #72]
	eor r5, r0, r1
	str r5, [r8, #76]
	ldr r5, [r8, #32]
	bic r5, r5, r3
	eor r2, r7, r4
	eor r6, r6, r7
	eor r3, r3, r4
	ldr r1, [r8, #44]
	bic r1, r4, r1
	eor lr, r6, r3
	ldr r10, [r8, #0]
	bic r4, r4, r10
	ldr r10, [r8, #28]
	and r7, r7, r10
	ldr r10, [r8, #48]
	bic r10, lr, r10
	eor r5, r1, r5
	eor r1, r1, r10
	ldr r10, [r8, #8]
	and r10, r2, r10
	eor r0, r10, r0
	str r0, [r8, #80]
	ldr r0, [r8, #52]
	bic r0, lr, r0
	eor r7, r7, r1
	ldr lr, [r8, #40]
	bic lr, lr, r6
	eor r10, r10, r0
	eor r12, r12, r10
	eor r10, r10, r7
	str r10, [r8, #84]
	ldr r10, [r8, #56]
	bic r2, r2, r10
	ldr r10, [r8, #24]
	bic r6, r10, r6
	ldr r10, [r8, #20]
	orr r10, r3, r10
	eor r5, r5, r12
	ldr r12, [r8, #60]
	orr r3, r3, r12
	eor r12, lr, r3
	eor r1, r6, r1
	eor lr, lr, r10
	eor r6, r6, r12
	eor r3, r3, r2
	eor r0, r0, r6
	eor r1, lr, r1
	eor lr, r4, lr
	eor r2, r2, r4
	eor r6, r6, r2
	eor r10, r10, r3
	ldr r4, [r8, #80]
	eor r4, r12, r4
	eor r6, r6, r5
	ldr r5, [r8, #76]
	eor r3, r5, r3
	ldr r12, [r8, #72]
	eor r7, r12, r7
	eor r3, r7, r3
	ldr r7, [r8, #64]
	eor r2, r7, r2
	eor r12, r12, r7
	eor r7, r12, r5
	eor r5, r0, r2
	eor r7, r7, r1
	ldr r2, [r8, #68]
	eor r1, r2, r12
	ldr r2, [r8, #84]
	eor r12, r1, r2
	eor r2, r2, lr
	eor r0, r1, r0
	eor r1, r10, r12
	mvn r4, r4
	mvn r5, r5
	mvn r6, r6
	mov r12, r7
	eor r10, r7, r6
	and r10, r10, #65280
	eor r7, r7, r10
	eor r10, r6, r5
	and r10, r10, #65280
	eor r6, r6, r10
	eor r10, r5, r4
	and r10, r10, #65280
	eor r5, r5, r10
	eor r10, r4, r3
	and r10, r10, #65280
	eor r4, r4, r10
	eor r10, r3, r2
	and r10, r10, #65280
	eor r3, r3, r10
	eor r10, r2, r1
	and r10, r10, #65280
	eor r2, r2, r10
	eor r10, r1, r0
	and r10, r10, #65280
	eor r1, r1, r10
	eor r10, r0, r12
	and r10, r10, #65280
	eor r0, r0, r10
	mov r12, r0
	eor r10, r0, r1
	and r10, r10, #16711680
	eor r0, r0, r10
	eor r10, r1, r2
	and r10, r10, #16711680
	eor r1, r1, r10
	eor r10, r2, r3
	and r10, r10, #16711680
	eor r2, r2, r10
	eor r10, r3, r4
	and r10, r10, #16711680
	eor r3, r3, r10
	eor r10, r4, r5
	and r10, r10, #16711680
	eor r4, r4, r10
	eor r10, r5, r6
	and r10, r10, #16711680
	eor r5, r5, r10
	eor r10, r6, r7
	and r10, r10, #16711680
	eor r6, r6, r10
	eor r10, r7, r12
	and r10, r10, #16711680
	eor r7, r7, r10
	str r0, [r8, #128]
	str r1, [r8, #132]
	str r2, [r8, #136]
	str r3, [r8, #140]
	str r4, [r8, #144]
	str r5, [r8, #148]
	str r6, [r8, #152]
	str r7, [r8, #156]
	ldr r0, [r8, #192]
	ldr r10, [r9, #32]
	eor r0, r0, r10
	ldr r1, [r8, #196]
	ldr r10, [r9, #36]
	eor r1, r1, r10
	ldr r2, [r8, #200]
	ldr r10, [r9, #40]
	eor r2, r2, r10
	ldr r3, [r8, #204]
	ldr r10, [r9, #44]
	eor r3, r3, r10
	ldr r4, [r8, #208]
	ldr r10, [r9, #48]
	eor r4, r4, r10
	ldr r5, [r8, #212]
	ldr r10, [r9, #52]
	eor r5, r5, r10
	ldr r6, [r8, #216]
	ldr r10, [r9, #56]
	eor r6, r6, r10
	ldr r7, [r8, #220]
	ldr r10, [r9, #60]
	eor r7, r7, r10
	mov r12, r7
	eor r10, r7, r6
	and r10, r10, #16711680
	eor r7, r7, r10
	eor r10, r6, r5
	and r10, r10, #16711680
	eor r6, r6, r10
	eor r10, r5, r4
	and r10, r10, #16711680
	eor r5, r5, r10
	eor r10, r4, r3
	and r10, r10, #16711680
	eor r4, r4, r10
	eor r10, r3, r2
	and r10, r10, #16711680
	eor r3, r3, r10
	eor r10, r2, r1
	and r10, r10, #16711680
	eor r2, r2, r10
	eor r10, r1, r0
	and r10, r10, #16711680
	eor r1, r1, r10
	eor r10, r0, r12
	and r10, r10, #16711680
	eor r0, r0, r10
	str r7, [r8, #0]
	eor r12, r7, r1
	eor lr, r3, r0
	str lr, [r8, #4]
	eor lr, r2, r12
	eor r7, r7, r6
	eor r10, r5, r3
	eor r3, r6, r3
	eor r7, r4, r7
	str r7, [r8, #8]
	eor r3, lr, r3
	str r3, [r8, #12]
	eor r3, r5, r1
	eor r7, r6, r0
	eor r6, r6, r10
	eor r12, r12, r6
	str r12, [r8, #16]
	eor r12, r4, r1
	eor r6, r1, r6
	str r6, [r8, #20]
	eor r6, r5, r0
	eor r0, r0, r10
	eor r1, r4, r7
	str r1, [r8, #24]
	eor r4, r4, lr
	str r4, [r8, #28]
	eor r5, r5, lr
	str r5, [r8, #32]
	eor r6, r4, r6
	str r6, [r8, #36]
	bic r6, r4, r6
	eor r4, r10, r4
	str r4, [r8, #40]
	and r4, r1, r4
	eor r5, r10, r12
	eor r1, r2, r7
	eor r3, r1, r3
	str r3, [r8, #44]
	eor r5, r1, r5
	str r5, [r8, #48]
	eor r1, r0, r12
	str r1, [r8, #52]
	orr r5, r1, r5
	eor r1, r2, r12
	str r1, [r8, #56]
	ldr r12, [r8, #8]
	bic r1, r12, r1
	ldr r12, [r8, #0]
	orr r3, r12, r3
	eor r6, r6, r1
	eor r3, r3, r1
	eor r1, lr, r7
	eor r7, r12, r7
	str r7, [r8, #60]
	ldr r12, [r8, #20]
	orr r7, r12, r7
	eor r5, r5, r4
	eor r4, r7, r4
	eor r7, lr, r2
	eor r12, r7, r0
	eor r10, r10, r1
	eor r6, r6, r4
	eor r2, r2, r0
	eor r0, lr, r0
	eor r3, r3, r5
	eor r3, r3, r10
	eor r6, r6, r12
	bic lr, r2, r0
	ldr r10, [r8, #16]
	ldr r12, [r8, #32]
	and r10, r10, r12
	eor r12, r10, lr
	eor r5, r12, r5
	ldr r12, [r8, #4]
	bic r10, r1, r12
	eor r5, r5, r7
	eor r7, r10, lr
	and r10, r3, r5
	eor r4, r7, r4
	ldr r7, [r8, #12]
	eor r4, r4, r7
	eor r7, r6, r10
	eor lr, r5, r4
	bic r7, lr, r7
	eor r7, r7, r4
	eor lr, r4, r10
	eor r10, lr, r7
	eor r3, r3, r6
	and r4, r4, r10
	bic r10, lr, r3
	eor lr, lr, r4
	eor r5, r5, r7
	eor r6, r10, r6
	orr r12, r6, r12
	bic r1, r1, r6
	bic lr, lr, r6
	eor r4, r4, r5
	eor r3, r3, lr
	eor r5, r6, r3
	bic r0, r5, r0
	eor r0, r0, r12
	str r0, [r8, #64]
	ldr r0, [r8, #16]
	bic r0, r0, r3
	str r0, [r8, #68]
	ldr r0, [r8, #36]
	bic r0, r7, r0
	and r5, r5, r2
	str r5, [r8, #72]
	eor r5, r0, r1
	str r5, [r8, #76]
	ldr r5, [r8, #32]
	bic r5, r5, r3
	eor r2, r7, r4
	eor r6, r6, r7
	eor r3, r3, r4
	ldr r1, [r8, #44]
	bic r1, r4, r1
	eor lr, r6, r3
	ldr r10, [r8, #0]
	bic r4, r4, r10
	ldr r10, [r8, #28]
	and r7, r7, r10
	ldr r10, [r8, #48]
	bic r10, lr, r10
	eor r5, r1, r5
	eor r1, r1, r10
	ldr r10, [r8, #8]
	and r10, r2, r10
	eor r0, r10, r0
	str r0, [r8, #80]
	ldr r0, [r8, #52]
	bic r0, lr, r0
	eor r7, r7, r1
	ldr lr, [r8, #40]
	bic lr, lr, r6
	eor r10, r10, r0
	eor r12, r12, r10
	eor r10, r10, r7
	str r10, [r8, #84]
	ldr r10, [r8, #56]
	bic r2, r2, r10
	ldr r10, [r8, #24]
	bic r6, r10, r6
	ldr r10, [r8, #20]
	orr r10, r3, r10
	eor r5, r5, r12
	ldr r12, [r8, #60]
	orr r3, r3, r12
	eor r12, lr, r3
	eor r1, r6, r1
	eor lr, lr, r10
	eor r6, r6, r12
	eor r3, r3, r2
	eor r0, r0, r6
	eor r1, lr, r1
	eor lr, r4, lr
	eor r2, r2, r4
	eor r6, r6, r2
	eor r10, r10, r3
	ldr r4, [r8, #80]
	eor r4, r12, r4
	eor r6, r6, r5
	ldr r5, [r8, #76]
	eor r3, r5, r3
	ldr r12, [r8, #72]
	eor r7, r12, r7
	eor r3, r7, r3
	ldr r7, [r8, #64]
	eor r2, r7, r2
	eor r12, r12, r7
	eor r7, r12, r5
	eor r5, r0, r2
	eor r7, r7, r1
	ldr r2, [r8, #68]
	eor r1, r2, r12
	ldr r2, [r8, #84]
	eor r12, r1, r2
	eor r2, r2, lr
	eor r0, r1, r0
	eor r1, r10, r12
	mvn r4, r4
	mvn r5, r5
	mvn r6, r6
	mov r12, r7
	eor r10, r7, r6
	and r10, r10, #255
	eor r7, r7, r10
	eor r10, r6, r5
	and r10, r10, #255
	eor r6, r6, r10
	eor r10, r5, r4
	and r10, r10, #255
	eor r5, r5, r10
	eor r10, r4, r3
	and r10, r10, #255
	eor r4, r4, r10
	eor r10, r3, r2
	and r10, r10, #255
	eor r3, r3, r10
	eor r10, r2, r1
	and r10, r10, #255
	eor r2, r2, r10
	eor r10, r1, r0
	and r10, r10, #255
	eor r1, r1, r10
	eor r10, r0, r12
	and r10, r10, #255
	eor r0, r0, r10
	mov r12, r0
	eor r10, r0, r1
	and r10, r10, #65280
	eor r0, r0, r10
	eor r10, r1, r2
	and r10, r10, #65280
	eor r1, r1, r10
	eor r10, r2, r3
	and r10, r10, #65280
	eor r2, r2, r10
	eor r10, r3, r4
	and r10, r10, #65280
	eor r3, r3, r10
	eor r10, r4, r5
	and r10, r10, #65280
	eor r4, r4, r10
	eor r10, r5, r6
	and r10, r10, #65280
	eor r5, r5, r10
	eor r10, r6, r7
	and r10, r10, #65280
	eor r6, r6, r10
	eor r10, r7, r12
	and r10, r10, #65280
	eor r7, r7, r10
	ldr r12, [r8, #128]
	eor r12, r12, r0
	eor r12, r12, r0, ror #16
	eor r0, r0, r12
	eor r0, r0, r12, ror #8
	eor r12, r12, r0, ror #16
	ldr r10, [r8, #224]
	eor r10, r10, r12
	str r10, [r8, #224]
	ldr r10, [r8, #256]
	eor r10, r10, r0
	str r10, [r8, #256]
	ldr r12, [r8, #132]
	eor r12, r12, r1
	eor r12, r12, r1, ror #16
	eor r1, r1, r12
	eor r1, r1, r12, ror #8
	eor r12, r12, r1, ror #16
	ldr r10, [r8, #228]
	eor r10, r10, r12
	str r10, [r8, #228]
	ldr r10, [r8, #260]
	eor r10, r10, r1
	str r10, [r8, #260]
	ldr r12, [r8, #136]
	eor r12, r12, r2
	eor r12, r12, r2, ror #16
	eor r2, r2, r12
	eor r2, r2, r12, ror #8
	eor r12, r12, r2, ror #16
	ldr r10, [r8, #232]
	eor r10, r10, r12
	str r10, [r8, #232]
	ldr r10, [r8, #264]
	eor r10, r10, r2
	str r10, [r8, #264]
	ldr r12, [r8, #140]
	eor r12, r12, r3
	eor r12, r12, r3, ror #16
	eor r3, r3, r12
	eor r3, r3, r12, ror #8
	eor r12, r12, r3, ror #16
	ldr r10, [r8, #236]
	eor r10, r10, r12
	str r10, [r8, #236]
	ldr r10, [r8, #268]
	eor r10, r10, r3
	str r10, [r8, #268]
	ldr r12, [r8, #144]
	eor r12, r12, r4
	eor r12, r12, r4, ror #16
	eor r4, r4, r12
	eor r4, r4, r12, ror #8
	eor r12, r12, r4, ror #16
	ldr r10, [r8, #240]
	eor r10, r10, r12
	str r10, [r8, #240]
	ldr r10, [r8, #272]
	eor r10, r10, r4
	str r10, [r8, #272]
	ldr r12, [r8, #148]
	eor r12, r12, r5
	eor r12, r12, r5, ror #16
	eor r5, r5, r12
	eor r5, r5, r12, ror #8
	eor r12, r12, r5, ror #16
	ldr r10, [r8, #244]
	eor r10, r10, r12
	str r10, [r8, #244]
	ldr r10, [r8, #276]
	eor r10, r10, r5
	str r10, [r8, #276]
	ldr r12, [r8, #152]
	eor r12, r12, r6
	eor r12, r12, r6, ror #16
	eor r6, r6, r12
	eor r6, r6, r12, ror #8
	eor r12, r12, r6, ror #16
	ldr r10, [r8, #248]
	eor r10, r10, r12
	str r10, [r8, #248]
	ldr r10, [r8, #280]
	eor r10, r10, r6
	str r10, [r8, #280]
	ldr r12, [r8, #156]
	eor r12, r12, r7
	eor r12, r12, r7, ror #16
	eor r7, r7, r12
	eor r7, r7, r12, ror #8
	eor r12, r12, r7, ror #16
	ldr r10, [r8, #252]
	eor r10, r10, r12
	str r10, [r8, #252]
	ldr r10, [r8, #284]
	eor r10, r10, r7
	str r10, [r8, #284]
	ldr r0, [r8, #224]
	ldr r10, [r9, #64]
	eor r0, r0, r10
	ldr r1, [r8, #228]
	ldr r10, [r9, #68]
	eor r1, r1, r10
	ldr r2, [r8, #232]
	ldr r10, [r9, #72]
	eor r2, r2, r10
	ldr r3, [r8, #236]
	ldr r10, [r9, #76]
	eor r3, r3, r10
	ldr r4, [r8, #240]
	ldr r10, [r9, #80]
	eor r4, r4, r10
	ldr r5, [r8, #244]
	ldr r10, [r9, #84]
	eor r5, r5, r10
	ldr r6, [r8, #248]
	ldr r10, [r9, #88]
	eor r6, r6, r10
	ldr r7, [r8, #252]
	ldr r10, [r9, #92]
	eor r7, r7, r10
	mov r12, r7
	eor r10, r7, r6
	and r10, r10, #4278190080
	eor r7, r7, r10
	eor r10, r6, r5
	and r10, r10, #4278190080
	eor r6, r6, r10
	eor r10, r5, r4
	and r10, r10, #4278190080
	eor r5, r5, r10
	eor r10, r4, r3
	and r10, r10, #4278190080
	eor r4, r4, r10
	eor r10, r3, r2
	and r10, r10, #4278190080
	eor r3, r3, r10
	eor r10, r2, r1
	and r10, r10, #4278190080
	eor r2, r2, r10
	eor r10, r1, r0
	and r10, r10, #4278190080
	eor r1, r1, r10
	eor r10, r0, r12
	and r10, r10, #4278190080
	eor r0, r0, r10
	str r7, [r8, #0]
	eor r12, r7, r1
	eor lr, r3, r0
	str lr, [r8, #4]
	eor lr, r2, r12
	eor r7, r7, r6
	eor r10, r5, r3
	eor r3, r6, r3
	eor r7, r4, r7
	str r7, [r8, #8]
	eor r3, lr, r3
	str r3, [r8, #12]
	eor r3, r5, r1
	eor r7, r6, r0
	eor r6, r6, r10
	eor r12, r12, r6
	str r12, [r8, #16]
	eor r12, r4, r1
	eor r6, r1, r6
	str r6, [r8, #20]
	eor r6, r5, r0
	eor r0, r0, r10
	eor r1, r4, r7
	str r1, [r8, #24]
	eor r4, r4, lr
	str r4, [r8, #28]
	eor r5, r5, lr
	str r5, [r8, #32]
	eor r6, r4, r6
	str r6, [r8, #36]
	bic r6, r4, r6
	eor r4, r10, r4
	str r4, [r8, #40]
	and r4, r1, r4
	eor r5, r10, r12
	eor r1, r2, r7
	eor r3, r1, r3
	str r3, [r8, #44]
	eor r5, r1, r5
	str r5, [r8, #48]
	eor r1, r0, r12
	str r1, [r8, #52]
	orr r5, r1, r5
	eor r1, r2, r12
	str r1, [r8, #56]
	ldr r12, [r8, #8]
	bic r1, r12, r1
	ldr r12, [r8, #0]
	orr r3, r12, r3
	eor r6, r6, r1
	eor r3, r3, r1
	eor r1, lr, r7
	eor r7, r12, r7
	str r7, [r8, #60]
	ldr r12, [r8, #20]
	orr r7, r12, r7
	eor r5, r5, r4
	eor r4, r7, r4
	eor r7, lr, r2
	eor r12, r7, r0
	eor r10, r10, r1
	eor r6, r6, r4
	eor r2, r2, r0
	eor r0, lr, r0
	eor r3, r3, r5
	eor r3, r3, r10
	eor r6, r6, r12
	bic lr, r2, r0
	ldr r10, [r8, #16]
	ldr r12, [r8, #32]
	and r10, r10, r12
	eor r12, r10, lr
	eor r5, r12, r5
	ldr r12, [r8, #4]
	bic r10, r1, r12
	eor r5, r5, r7
	eor r7, r10, lr
	and r10, r3, r5
	eor r4, r7, r4
	ldr r7, [r8, #12]
	eor r4, r4, r7
	eor r7, r6, r10
	eor lr, r5, r4
	bic r7, lr, r7
	eor r7, r7, r4
	eor lr, r4, r10
	eor r10, lr, r7
	eor r3, r3, r6
	and r4, r4, r10
	bic r10, lr, r3
	eor lr, lr, r4
	eor r5, r5, r7
	eor r6, r10, r6
	orr r12, r6, r12
	bic r1, r1, r6
	bic lr, lr, r6
	eor r4, r4, r5
	eor r3, r3, lr
	eor r5, r6, r3
	bic r0, r5, r0
	eor r0, r0, r12
	str r0, [r8, #64]
	ldr r0, [r8, #16]
	bic r0, r0, r3
	str r0, [r8, #68]
	ldr r0, [r8, #36]
	bic r0, r7, r0
	and r5, r5, r2
	str r5, [r8, #72]
	eor r5, r0, r1
	str r5, [r8, #76]
	ldr r5, [r8, #32]
	bic r5, r5, r3
	eor r2, r7, r4
	eor r6, r6, r7
	eor r3, r3, r4
	ldr r1, [r8, #44]
	bic r1, r4, r1
	eor lr, r6, r3
	ldr r10, [r8, #0]
	bic r4, r4, r10
	ldr r10, [r8, #28]
	and r7, r7, r10
	ldr r10, [r8, #48]
	bic r10, lr, r10
	eor r5, r1, r5
	eor r1, r1, r10
	ldr r10, [r8, #8]
	and r10, r2, r10
	eor r0, r10, r0
	str r0, [r8, #80]
	ldr r0, [r8, #52]
	bic r0, lr, r0
	eor r7, r7, r1
	ldr lr, [r8, #40]
	bic lr, lr, r6
	eor r10, r10, r0
	eor r12, r12, r10
	eor r10, r10, r7
	str r10, [r8, #84]
	ldr r10, [r8, #56]
	bic r2, r2, r10
	ldr r10, [r8, #24]
	bic r6, r10, r6
	ldr r10, [r8, #20]
	orr r10, r3, r10
	eor r5, r5, r12
	ldr r12, [r8, #60]
	orr r3, r3, r12
	eor r12, lr, r3
	eor r1, r6, r1
	eor lr, lr, r10
	eor r6, r6, r12
	eor r3, r3, r2
	eor r0, r0, r6
	eor r1, lr, r1
	eor lr, r4, lr
	eor r2, r2, r4
	eor r6, r6, r2
	eor r10, r10, r3
	ldr r4, [r8, #80]
	eor r4, r12, r4
	eor r6, r6, r5
	ldr r5, [r8, #76]
	eor r3, r5, r3
	ldr r12, [r8, #72]
	eor r7, r12, r7
	eor r3, r7, r3
	ldr r7, [r8, #64]
	eor r2, r7, r2
	eor r12, r12, r7
	eor r7, r12, r5
	eor r5, r0, r2
	eor r7, r7, r1
	ldr r2, [r8, #68]
	eor r1, r2, r12
	ldr r2, [r8, #84]
	eor r12, r1, r2
	eor r2, r2, lr
	eor r0, r1, r0
	eor r1, r10, r12
	mvn r4, r4
	mvn r5, r5
	mvn r6, r6
	mov r12, r7
	eor r10, r7, r6
	and r10, r10, #65280
	eor r7, r7, r10
	eor r10, r6, r5
	and r10, r10, #65280
	eor r6, r6, r10
	eor r10, r5, r4
	and r10, r10, #65280
	eor r5, r5, r10
	eor r10, r4, r3
	and r10, r10, #65280
	eor r4, r4, r10
	eor r10, r3, r2
	and r10, r10, #65280
	eor r3, r3, r10
	eor r10, r2, r1
	and r10, r10, #65280
	eor r2, r2, r10
	eor r10, r1, r0
	and r10, r10, #65280
	eor r1, r1, r10
	eor r10, r0, r12
	and r10, r10, #65280
	eor r0, r0, r10
	mov r12, r0
	eor r10, r0, r1
	and r10, r10, #16711680
	eor r0, r0, r10
	eor r10, r1, r2
	and r10, r10, #16711680
	eor r1, r1, r10
	eor r10, r2, r3
	and r10, r10, #16711680
	eor r2, r2, r10
	eor r10, r3, r4
	and r10, r10, #16711680
	eor r3, r3, r10
	eor r10, r4, r5
	and r10, r10, #16711680
	eor r4, r4, r10
	eor r10, r5, r6
	and r10, r10, #16711680
	eor r5, r5, r10
	eor r10, r6, r7
	and r10, r10, #16711680
	eor r6, r6, r10
	eor r10, r7, r12
	and r10, r10, #16711680
	eor r7, r7, r10
	str r0, [r8, #128]
	str r1, [r8, #132]
	str r2, [r8, #136]
	str r3, [r8, #140]
	str r4, [r8, #144]
	str r5, [r8, #148]
	str r6, [r8, #152]
	str r7, [r8, #156]
	ldr r0, [r8, #256]
	ldr r10, [r9, #96]
	eor r0, r0, r10
	ldr r1, [r8, #260]
	ldr r10, [r9, #100]
	eor r1, r1, r10
	ldr r2, [r8, #264]
	ldr r10, [r9, #104]
	eor r2, r2, r10
	ldr r3, [r8, #268]
	ldr r10, [r9, #108]
	eor r3, r3, r10
	ldr r4, [r8, #272]
	ldr r10, [r9, #112]
	eor r4, r4, r10
	ldr r5, [r8, #276]
	ldr r10, [r9, #116]
	eor r5, r5, r10
	ldr r6, [r8, #280]
	ldr r10, [r9, #120]
	eor r6, r6, r10
	ldr r7, [r8, #284]
	ldr r10, [r9, #124]
	eor r7, r7, r10
	mov r12, r7
	eor r10, r7, r6
	and r10, r10, #16711680
	eor r7, r7, r10
	eor r10, r6, r5
	and r10, r10, #16711680
	eor r6, r6, r10
	eor r10, r5, r4
	and r10, r10, #16711680
	eor r5, r5, r10
	eor r10, r4, r3
	and r10, r10, #16711680
	eor r4, r4, r10
	eor r10, r3, r2
	and r10, r10, #16711680
	eor r3, r3, r10
	eor r10, r2, r1
	and r10, r10, #16711680
	eor r2, r2, r10
	eor r10, r1, r0
	and r10, r10, #16711680
	eor r1, r1, r10
	eor r10, r0, r12
	and r10, r10, #16711680
	eor r0, r0, r10
	str r7, [r8, #0]
	eor r12, r7, r1
	eor lr, r3, r0
	str lr, [r8, #4]
	eor lr, r2, r12
	eor r7, r7, r6
	eor r10, r5, r3
	eor r3, r6, r3
	eor r7, r4, r7
	str r7, [r8, #8]
	eor r3, lr, r3
	str r3, [r8, #12]
	eor r3, r5, r1
	eor r7, r6, r0
	eor r6, r6, r10
	eor r12, r12, r6
	str r12, [r8, #16]
	eor r12, r4, r1
	eor r6, r1, r6
	str r6, [r8, #20]
	eor r6, r5, r0
	eor r0, r0, r10
	eor r1, r4, r7
	str r1, [r8, #24]
	eor r4, r4, lr
	str r4, [r8, #28]
	eor r5, r5, lr
	str r5, [r8, #32]
	eor r6, r4, r6
	str r6, [r8, #36]
	bic r6, r4, r6
	eor r4, r10, r4
	str r4, [r8, #40]
	and r4, r1, r4
	eor r5, r10, r12
	eor r1, r2, r7
	eor r3, r1, r3
	str r3, [r8, #44]
	eor r5, r1, r5
	str r5, [r8, #48]
	eor r1, r0, r12
	str r1, [r8, #52]
	orr r5, r1, r5
	eor r1, r2, r12
	str r1, [r8, #56]
	ldr r12, [r8, #8]
	bic r1, r12, r1
	ldr r12, [r8, #0]
	orr r3, r12, r3
	eor r6, r6, r1
	eor r3, r3, r1
	eor r1, lr, r7
	eor r7, r12, r7
	str r7, [r8, #60]
	ldr r12, [r8, #20]
	orr r7, r12, r7
	eor r5, r5, r4
	eor r4, r7, r4
	eor r7, lr, r2
	eor r12, r7, r0
	eor r10, r10, r1
	eor r6, r6, r4
	eor r2, r2, r0
	eor r0, lr, r0
	eor r3, r3, r5
	eor r3, r3, r10
	eor r6, r6, r12
	bic lr, r2, r0
	ldr r10, [r8, #16]
	ldr r12, [r8, #32]
	and r10, r10, r12
	eor r12, r10, lr
	eor r5, r12, r5
	ldr r12, [r8, #4]
	bic r10, r1, r12
	eor r5, r5, r7
	eor r7, r10, lr
	and r10, r3, r5
	eor r4, r7, r4
	ldr r7, [r8, #12]
	eor r4, r4, r7
	eor r7, r6, r10
	eor lr, r5, r4
	bic r7, lr, r7
	eor r7, r7, r4
	eor lr, r4, r10
	eor r10, lr, r7
	eor r3, r3, r6
	and r4, r4, r10
	bic r10, lr, r3
	eor lr, lr, r4
	eor r5, r5, r7
	eor r6, r10, r6
	orr r12, r6, r12
	bic r1, r1, r6
	bic lr, lr, r6
	eor r4, r4, r5
	eor r3, r3, lr
	eor r5, r6, r3
	bic r0, r5, r0
	eor r0, r0, r12
	str r0, [r8, #64]
	ldr r0, [r8, #16]
	bic r0, r0, r3
	str r0, [r8, #68]
	ldr r0, [r8, #36]
	bic r0, r7, r0
	and r5, r5, r2
	str r5, [r8, #72]
	eor r5, r0, r1
	str r5, [r8, #76]
	ldr r5, [r8, #32]
	bic r5, r5, r3
	eor r2, r7, r4
	eor r6, r6, r7
	eor r3, r3, r4
	ldr r1, [r8, #44]
	bic r1, r4, r1
	eor lr, r6, r3
	ldr r10, [r8, #0]
	bic r4, r4, r10
	ldr r10, [r8, #28]
	and r7, r7, r10
	ldr r10, [r8, #48]
	bic r10, lr, r10
	eor r5, r1, r5
	eor r1, r1, r10
	ldr r10, [r8, #8]
	and r10, r2, r10
	eor r0, r10, r0
	str r0, [r8, #80]
	ldr r0, [r8, #52]
	bic r0, lr, r0
	eor r7, r7, r1
	ldr lr, [r8, #40]
	bic lr, lr, r6
	eor r10, r10, r0
	eor r12, r12, r10
	eor r10, r10, r7
	str r10, [r8, #84]
	ldr r10, [r8, #56]
	bic r2, r2, r10
	ldr r10, [r8, #24]
	bic r6, r10, r6
	ldr r10, [r8, #20]
	orr r10, r3, r10
	eor r5, r5, r12
	ldr r12, [r8, #60]
	orr r3, r3, r12
	eor r12, lr, r3
	eor r1, r6, r1
	eor lr, lr, r10
	eor r6, r6, r12
	eor r3, r3, r2
	eor r0, r0, r6
	eor r1, lr, r1
	eor lr, r4, lr
	eor r2, r2, r4
	eor r6, r6, r2
	eor r10, r10, r3
	ldr r4, [r8, #80]
	eor r4, r12, r4
	eor r6, r6, r5
	ldr r5, [r8, #76]
	eor r3, r5, r3
	ldr r12, [r8, #72]
	eor r7, r12, r7
	eor r3, r7, r3
	ldr r7, [r8, #64]
	eor r2, r7, r2
	eor r12, r12, r7
	eor r7, r12, r5
	eor r5, r0, r2
	eor r7, r7, r1
	ldr r2, [r8, #68]
	eor r1, r2, r12
	ldr r2, [r8, #84]
	eor r12, r1, r2
	eor r2, r2, lr
	eor r0, r1, r0
	eor r1, r10, r12
	mvn r4, r4
	mvn r5, r5
	mvn r6, r6
	mov r12, r7
	eor r10, r7, r6
	and r10, r10, #255
	eor r7, r7, r10
	eor r10, r6, r5
	and r10, r10, #255
	eor r6, r6, r10
	eor r10, r5, r4
	and r10, r10, #255
	eor r5, r5, r10
	eor r10, r4, r3
	and r10, r10, #255
	eor r4, r4, r10
	eor r10, r3, r2
	and r10, r10, #255
	eor r3, r3, r10
	eor r10, r2, r1
	and r10, r10, #255
	eor r2, r2, r10
	eor r10, r1, r0
	and r10, r10, #255
	eor r1, r1, r10
	eor r10, r0, r12
	and r10, r10, #255
	eor r0, r0, r10
	mov r12, r0
	eor r10, r0, r1
	and r10, r10, #65280
	eor r0, r0, r10
	eor r10, r1, r2
	and r10, r10, #65280
	eor r1, r1, r10
	eor r10, r2, r3
	and r10, r10, #65280
	eor r2, r2, r10
	eor r10, r3, r4
	and r10, r10, #65280
	eor r3, r3, r10
	eor r10, r4, r5
	and r10, r10, #65280
	eor r4, r4, r10
	eor r10, r5, r6
	and r10, r10, #65280
	eor r5, r5, r10
	eor r10, r6, r7
	and r10, r10, #65280
	eor r6, r6, r10
	eor r10, r7, r12
	and r10, r10, #65280
	eor r7, r7, r10
	ldr r12, [r8, #128]
	eor r12, r12, r0
	eor r12, r12, r0, ror #16
	eor r0, r0, r12
	eor r0, r0, r12, ror #8
	eor r12, r12, r0, ror #16
	ldr r10, [r8, #160]
	eor r10, r10, r12
	str r10, [r8, #160]
	ldr r10, [r8, #192]
	eor r10, r10, r0
	str r10, [r8, #192]
	ldr r12, [r8, #132]
	eor r12, r12, r1
	eor r12, r12, r1, ror #16
	eor r1, r1, r12
	eor r1, r1, r12, ror #8
	eor r12, r12, r1, ror #16
	ldr r10, [r8, #164]
	eor r10, r10, r12
	str r10, [r8, #164]
	ldr r10, [r8, #196]
	eor r10, r10, r1
	str r10, [r8, #196]
	ldr r12, [r8, #136]
	eor r12, r12, r2
	eor r12, r12, r2, ror #16
	eor r2, r2, r12
	eor r2, r2, r12, ror #8
	eor r12, r12, r2, ror #16
	ldr r10, [r8, #168]
	eor r10, r10, r12
	str r10, [r8, #168]
	ldr r10, [r8, #200]
	eor r10, r10, r2
	str r10, [r8, #200]
	ldr r12, [r8, #140]
	eor r12, r12, r3
	eor r12, r12, r3, ror #16
	eor r3, r3, r12
	eor r3, r3, r12, ror #8
	eor r12, r12, r3, ror #16
	ldr r10, [r8, #172]
	eor r10, r10, r12
	str r10, [r8, #172]
	ldr r10, [r8, #204]
	eor r10, r10, r3
	str r10, [r8, #204]
	ldr r12, [r8, #144]
	eor r12, r12, r4
	eor r12, r12, r4, ror #16
	eor r4, r4, r12
	eor r4, r4, r12, ror #8
	eor r12, r12, r4, ror #16
	ldr r10, [r8, #176]
	eor r10, r10, r12
	str r10, [r8, #176]
	ldr r10, [r8, #208]
	eor r10, r10, r4
	str r10, [r8, #208]
	ldr r12, [r8, #148]
	eor r12, r12, r5
	eor r12, r12, r5, ror #16
	eor r5, r5, r12
	eor r5, r5, r12, ror #8
	eor r12, r12, r5, ror #16
	ldr r10, [r8, #180]
	eor r10, r10, r12
	str r10, [r8, #180]
	ldr r10, [r8, #212]
	eor r10, r10, r5
	str r10, [r8, #212]
	ldr r12, [r8, #152]
	eor r12, r12, r6
	eor r12, r12, r6, ror #16
	eor r6, r6, r12
	eor r6, r6, r12, ror #8
	eor r12, r12, r6, ror #16
	ldr r10, [r8, #184]
	eor r10, r10, r12
	str r10, [r8, #184]
	ldr r10, [r8, #216]
	eor r10, r10, r6
	str r10, [r8, #216]
	ldr r12, [r8, #156]
	eor r12, r12, r7
	eor r12, r12, r7, ror #16
	eor r7, r7, r12
	eor r7, r7, r12, ror #8
	eor r12, r12, r7, ror #16
	ldr r10, [r8, #188]
	eor r10, r10, r12
	str r10, [r8, #188]
	ldr r10, [r8, #220]
	eor r10, r10, r7
	str r10, [r8, #220]
	add r9, r9, #128
	ldr r10, [r8, #2464]
	cmp r9, r10
	bne 21b
	ldr r10, [r8, #2468]
	cmp r9, r10
	bne 22f
	b 23f
22:
	ldr r0, [r8, #224]
	ldr r1, [r8, #228]
	ldr r2, [r8, #232]
	ldr r3, [r8, #236]
	ldr r4, [r8, #240]
	ldr r5, [r8, #244]
	ldr r6, [r8, #248]
	ldr r7, [r8, #252]
	ldr r10, [r9, #96]
	ldr r12, [r8, #256]
	orr r10, r10, r12
	eor r0, r0, r10
	ldr r10, [r9, #100]
	ldr r12, [r8, #260]
	orr r10, r10, r12
	eor r1, r1, r10
	ldr r10, [r9, #104]
	ldr r12, [r8, #264]
	orr r10, r10, r12
	eor r2, r2, r10
	ldr r10, [r9, #108]
	ldr r12, [r8, #268]
	orr r10, r10, r12
	eor r3, r3, r10
	ldr r10, [r9, #112]
	ldr r12, [r8, #272]
	orr r10, r10, r12
	eor r4, r4, r10
	ldr r10, [r9, #116]
	ldr r12, [r8, #276]
	orr r10, r10, r12
	eor r5, r5, r10
	ldr r10, [r9, #120]
	ldr r12, [r8, #280]
	orr r10, r10, r12
	eor r6, r6, r10
	ldr r10, [r9, #124]
	ldr r12, [r8, #284]
	orr r10, r10, r12
	eor r7, r7, r10
	ldr r10, [r9, #92]
	and r10, r10, r7
	ldr r12, [r8, #256]
	eor r12, r12, r10, ror #8
	str r12, [r8, #256]
	ldr r10, [r9, #64]
	and r10, r10, r0
	ldr r12, [r8, #260]
	eor r12, r12, r10
	str r12, [r8, #260]
	ldr r10, [r9, #68]
	and r10, r10, r1
	ldr r12, [r8, #264]
	eor r12, r12, r10
	str r12, [r8, #264]
	ldr r10, [r9, #72]
	and r10, r10, r2
	ldr r12, [r8, #268]
	eor r12, r12, r10
	str r12, [r8, #268]
	ldr r10, [r9, #76]
	and r10, r10, r3
	ldr r12, [r8, #272]
	eor r12, r12, r10
	str r12, [r8, #272]
	ldr r10, [r9, #80]
	and r10, r10, r4
	ldr r12, [r8, #276]
	eor r12, r12, r10
	str r12, [r8, #276]
	ldr r10, [r9, #84]
	and r10, r10, r5
	ldr r12, [r8, #280]
	eor r12, r12, r10
	str r12, [r8, #280]
	ldr r10, [r9, #88]
	and r10, r10, r6
	ldr r12, [r8, #284]
	eor r12, r12, r10
	str r12, [r8, #284]
	str r0, [r8, #224]
	str r1, [r8, #228]
	str r2, [r8, #232]
	str r3, [r8, #236]
	str r4, [r8, #240]
	str r5, [r8, #244]
	str r6, [r8, #248]
	str r7, [r8, #252]
	ldr r0, [r8, #160]
	ldr r1, [r8, #164]
	ldr r2, [r8, #168]
	ldr r3, [r8, #172]
	ldr r4, [r8, #176]
	ldr r5, [r8, #180]
	ldr r6, [r8, #184]
	ldr r7, [r8, #188]
	ldr r10, [r9, #28]
	and r10, r10, r7
	ldr r12, [r8, #192]
	eor r12, r12, r10, ror #8
	str r12, [r8, #192]
	ldr r10, [r9, #0]
	and r10, r10, r0
	ldr r12, [r8, #196]
	eor r12, r12, r10
	str r12, [r8, #196]
	ldr r10, [r9, #4]
	and r10, r10, r1
	ldr r12, [r8, #200]
	eor r12, r12, r10
	str r12, [r8, #200]
	ldr r10, [r9, #8]
	and r10, r10, r2
	ldr r12, [r8, #204]
	eor r12, r12, r10
	str r12, [r8, #204]
	ldr r10, [r9, #12]
	and r10, r10, r3
	ldr r12, [r8, #208]
	eor r12, r12, r10
	str r12, [r8, #208]
	ldr r10, [r9, #16]
	and r10, r10, r4
	ldr r12, [r8, #212]
	eor r12, r12, r10
	str r12, [r8, #212]
	ldr r10, [r9, #20]
	and r10, r10, r5
	ldr r12, [r8, #216]
	eor r12, r12, r10
	str r12, [r8, #216]
	ldr r10, [r9, #24]
	and r10, r10, r6
	ldr r12, [r8, #220]
	eor r12, r12, r10
	str r12, [r8, #220]
	ldr r10, [r9, #32]
	ldr r12, [r8, #192]
	orr r10, r10, r12
	eor r0, r0, r10
	ldr r10, [r9, #36]
	ldr r12, [r8, #196]
	orr r10, r10, r12
	eor r1, r1, r10
	ldr r10, [r9, #40]
	ldr r12, [r8, #200]
	orr r10, r10, r12
	eor r2, r2, r10
	ldr r10, [r9, #44]
	ldr r12, [r8, #204]
	orr r10, r10, r12
	eor r3, r3, r10
	ldr r10, [r9, #48]
	ldr r12, [r8, #208]
	orr r10, r10, r12
	eor r4, r4, r10
	ldr r10, [r9, #52]
	ldr r12, [r8, #212]
	orr r10, r10, r12
	eor r5, r5, r10
	ldr r10, [r9, #56]
	ldr r12, [r8, #216]
	orr r10, r10, r12
	eor r6, r6, r10
	ldr r10, [r9, #60]
	ldr r12, [r8, #220]
	orr r10, r10, r12
	eor r7, r7, r10
	str r0, [r8, #160]
	str r1, [r8, #164]
	str r2, [r8, #168]
	str r3, [r8, #172]
	str r4, [r8, #176]
	str r5, [r8, #180]
	str r6, [r8, #184]
	str r7, [r8, #188]
	add r9, r9, #128
23:
	ldr r10, [r8, #2468]
	cmp r9, r10
	bne 20b
	ldr r12, [r8, #224]
	ldr r10, [r9, #0]
	eor r12, r12, r10
	str r12, [r8, #224]
	ldr r12, [r8, #228]
	ldr r10, [r9, #4]
	eor r12, r12, r10
	str r12, [r8, #228]
	ldr r12, [r8, #232]
	ldr r10, [r9, #8]
	eor r12, r12, r10
	str r12, [r8, #232]
	ldr r12, [r8, #236]
	ldr r10, [r9, #12]
	eor r12, r12, r10
	str r12, [r8, #236]
	ldr r12, [r8, #240]
	ldr r10, [r9, #16]
	eor r12, r12, r10
	str r12, [r8, #240]
	ldr r12, [r8, #244]
	ldr r10, [r9, #20]
	eor r12, r12, r10
	str r12, [r8, #244]
	ldr r12, [r8, #248]
	ldr r10, [r9, #24]
	eor r12, r12, r10
	str r12, [r8, #248]
	ldr r12, [r8, #252]
	ldr r10, [r9, #28]
	eor r12, r12, r10
	str r12, [r8, #252]
	ldr r12, [r8, #256]
	ldr r10, [r9, #32]
	eor r12, r12, r10
	str r12, [r8, #256]
	ldr r12, [r8, #260]
	ldr r10, [r9, #36]
	eor r12, r12, r10
	str r12, [r8, #260]
	ldr r12, [r8, #264]
	ldr r10, [r9, #40]
	eor r12, r12, r10
	str r12, [r8, #264]
	ldr r12, [r8, #268]
	ldr r10, [r9, #44]
	eor r12, r12, r10
	str r12, [r8, #268]
	ldr r12, [r8, #272]
	ldr r10, [r9, #48]
	eor r12, r12, r10
	str r12, [r8, #272]
	ldr r12, [r8, #276]
	ldr r10, [r9, #52]
	eor r12, r12, r10
	str r12, [r8, #276]
	ldr r12, [r8, #280]
	ldr r10, [r9, #56]
	eor r12, r12, r10
	str r12, [r8, #280]
	ldr r12, [r8, #284]
	ldr r10, [r9, #60]
	eor r12, r12, r10
	str r12, [r8, #284]
	ldr r12, [r8, #160]
	ldr r10, [r9, #64]
	eor r12, r12, r10
	str r12, [r8, #160]
	ldr r12, [r8, #164]
	ldr r10, [r9, #68]
	eor r12, r12, r10
	str r12, [r8, #164]
	ldr r12, [r8, #168]
	ldr r10, [r9, #72]
	eor r12, r12, r10
	str r12, [r8, #168]
	ldr r12, [r8, #172]
	ldr r10, [r9, #76]
	eor r12, r12, r10
	str r12, [r8, #172]
	ldr r12, [r8, #176]
	ldr r10, [r9, #80]
	eor r12, r12, r10
	str r12, [r8, #176]
	ldr r12, [r8, #180]
	ldr r10, [r9, #84]
	eor r12, r12, r10
	str r12, [r8, #180]
	ldr r12, [r8, #184]
	ldr r10, [r9, #88]
	eor r12, r12, r10
	str r12, [r8, #184]
	ldr r12, [r8, #188]
	ldr r10, [r9, #92]
	eor r12, r12, r10
	str r12, [r8, #188]
	ldr r12, [r8, #192]
	ldr r10, [r9, #96]
	eor r12, r12, r10
	str r12, [r8, #192]
	ldr r12, [r8, #196]
	ldr r10, [r9, #100]
	eor r12, r12, r10
	str r12, [r8, #196]
	ldr r12, [r8, #200]
	ldr r10, [r9, #104]
	eor r12, r12, r10
	str r12, [r8, #200]
	ldr r12, [r8, #204]
	ldr r10, [r9, #108]
	eor r12, r12, r10
	str r12, [r8, #204]
	ldr r12, [r8, #208]
	ldr r10, [r9, #112]
	eor r12, r12, r10
	str r12, [r8, #208]
	ldr r12, [r8, #212]
	ldr r10, [r9, #116]
	eor r12, r12, r10
	str r12, [r8, #212]
	ldr r12, [r8, #216]
	ldr r10, [r9, #120]
	eor r12, r12, r10
	str r12, [r8, #216]
	ldr r12, [r8, #220]
	ldr r10, [r9, #124]
	eor r12, r12, r10
	str r12, [r8, #220]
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
	str r0, [r8, #2528]
	str r1, [r8, #2544]
	str r2, [r8, #2560]
	str r3, [r8, #2576]
	str r4, [r8, #2592]
	str r5, [r8, #2608]
	str r6, [r8, #2624]
	str r7, [r8, #2640]
	ldr r0, [r8, #256]
	ldr r1, [r8, #260]
	ldr r2, [r8, #264]
	ldr r3, [r8, #268]
	ldr r4, [r8, #272]
	ldr r5, [r8, #276]
	ldr r6, [r8, #280]
	ldr r7, [r8, #284]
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
	str r0, [r8, #2532]
	str r1, [r8, #2548]
	str r2, [r8, #2564]
	str r3, [r8, #2580]
	str r4, [r8, #2596]
	str r5, [r8, #2612]
	str r6, [r8, #2628]
	str r7, [r8, #2644]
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
	str r0, [r8, #2536]
	str r1, [r8, #2552]
	str r2, [r8, #2568]
	str r3, [r8, #2584]
	str r4, [r8, #2600]
	str r5, [r8, #2616]
	str r6, [r8, #2632]
	str r7, [r8, #2648]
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
	str r0, [r8, #2540]
	str r1, [r8, #2556]
	str r2, [r8, #2572]
	str r3, [r8, #2588]
	str r4, [r8, #2604]
	str r5, [r8, #2620]
	str r6, [r8, #2636]
	str r7, [r8, #2652]
	ldr lr, [r8, #2516]
	bx lr
	.p2align 6
