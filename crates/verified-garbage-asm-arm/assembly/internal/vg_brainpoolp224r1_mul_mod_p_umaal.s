// The functions of `src/internal/vg_brainpoolp224r1_mul_mod_p_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_mul_mod_p_umaal:
	mov r12, r0
	str r4, [r12, #4040]
	str r5, [r12, #4044]
	str r6, [r12, #4048]
	str r7, [r12, #4052]
	str r8, [r12, #4056]
	str r9, [r12, #4060]
	str lr, [r12, #4064]
	add lr, r12, r2
	add r4, r12, r3
	mov r7, #0
	str r7, [r12, #3840]
	str r7, [r12, #3844]
	str r7, [r12, #3848]
	str r7, [r12, #3852]
	str r7, [r12, #3856]
	str r7, [r12, #3860]
	str r7, [r12, #3864]
	str r7, [r12, #3868]
	str r7, [r12, #3872]
	mov r9, #8
20:
	ldr r2, [lr, #0]
	ldr r7, [r4, #0]
	ldr r5, [r12, #3840]
	mov r3, #0
	umaal r5, r3, r2, r7
	movw r0, #49409
	movt r0, #57673
	mul r0, r0, r5
	mov r6, #0
	movw r8, #49407
	movt r8, #32456
	umaal r5, r6, r0, r8
	ldr r7, [r4, #4]
	ldr r5, [r12, #3844]
	umaal r5, r3, r2, r7
	movw r8, #35317
	movt r8, #38874
	umaal r5, r6, r0, r8
	str r5, [r12, #3840]
	ldr r7, [r4, #8]
	ldr r5, [r12, #3848]
	umaal r5, r3, r2, r7
	movw r8, #1879
	movt r8, #45215
	umaal r5, r6, r0, r8
	str r5, [r12, #3844]
	ldr r7, [r4, #12]
	ldr r5, [r12, #3852]
	umaal r5, r3, r2, r7
	movw r8, #55175
	movt r8, #30161
	umaal r5, r6, r0, r8
	str r5, [r12, #3848]
	ldr r7, [r4, #16]
	ldr r5, [r12, #3856]
	umaal r5, r3, r2, r7
	movw r8, #12325
	movt r8, #10776
	umaal r5, r6, r0, r8
	str r5, [r12, #3852]
	ldr r7, [r4, #20]
	ldr r5, [r12, #3860]
	umaal r5, r3, r2, r7
	movw r8, #26246
	movt r8, #9795
	umaal r5, r6, r0, r8
	str r5, [r12, #3856]
	ldr r7, [r4, #24]
	ldr r5, [r12, #3864]
	umaal r5, r3, r2, r7
	movw r8, #13482
	movt r8, #55233
	umaal r5, r6, r0, r8
	str r5, [r12, #3860]
	ldr r7, [r4, #28]
	ldr r5, [r12, #3868]
	umaal r5, r3, r2, r7
	movw r8, #0
	umaal r5, r6, r0, r8
	str r5, [r12, #3864]
	ldr r5, [r12, #3872]
	mov r7, #1
	umaal r3, r5, r6, r7
	str r3, [r12, #3868]
	str r5, [r12, #3872]
	add lr, lr, #4
	subs r9, r9, #1
	bne 20b
	mov r6, #1
	mov r5, #0
	ldr r4, [r12, #3840]
	movw r0, #16129
	movt r0, #33079
	umaal r4, r5, r0, r6
	ldr r4, [r12, #3844]
	movw r0, #30218
	movt r0, #26661
	umaal r4, r5, r0, r6
	ldr r4, [r12, #3848]
	movw r0, #63656
	movt r0, #20320
	umaal r4, r5, r0, r6
	ldr r4, [r12, #3852]
	movw r0, #10360
	movt r0, #35374
	umaal r4, r5, r0, r6
	ldr r4, [r12, #3856]
	movw r0, #53210
	movt r0, #54759
	umaal r4, r5, r0, r6
	ldr r4, [r12, #3860]
	movw r0, #39289
	movt r0, #55740
	umaal r4, r5, r0, r6
	ldr r4, [r12, #3864]
	movw r0, #52053
	movt r0, #10302
	umaal r4, r5, r0, r6
	ldr r4, [r12, #3868]
	mvn r0, #0
	umaal r4, r5, r0, r6
	ldr r4, [r12, #3872]
	add r6, r5, r4
	mov r5, #0
	add r1, r12, r1
	ldr r4, [r12, #3840]
	movw r0, #16129
	movt r0, #33079
	umaal r4, r5, r0, r6
	str r4, [r1, #0]
	ldr r4, [r12, #3844]
	movw r0, #30218
	movt r0, #26661
	umaal r4, r5, r0, r6
	str r4, [r1, #4]
	ldr r4, [r12, #3848]
	movw r0, #63656
	movt r0, #20320
	umaal r4, r5, r0, r6
	str r4, [r1, #8]
	ldr r4, [r12, #3852]
	movw r0, #10360
	movt r0, #35374
	umaal r4, r5, r0, r6
	str r4, [r1, #12]
	ldr r4, [r12, #3856]
	movw r0, #53210
	movt r0, #54759
	umaal r4, r5, r0, r6
	str r4, [r1, #16]
	ldr r4, [r12, #3860]
	movw r0, #39289
	movt r0, #55740
	umaal r4, r5, r0, r6
	str r4, [r1, #20]
	ldr r4, [r12, #3864]
	movw r0, #52053
	movt r0, #10302
	umaal r4, r5, r0, r6
	str r4, [r1, #24]
	ldr r4, [r12, #3868]
	mvn r0, #0
	umaal r4, r5, r0, r6
	str r4, [r1, #28]
	ldr r4, [r12, #4040]
	ldr r5, [r12, #4044]
	ldr r6, [r12, #4048]
	ldr r7, [r12, #4052]
	ldr r8, [r12, #4056]
	ldr r9, [r12, #4060]
	ldr lr, [r12, #4064]
	bx lr
	.p2align 5
