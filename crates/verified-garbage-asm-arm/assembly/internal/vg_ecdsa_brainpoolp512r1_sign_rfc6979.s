// The functions of `src/internal/vg_ecdsa_brainpoolp512r1_sign_rfc6979.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_brainpoolp512r1_sign_rfc6979:
	sub sp, sp, #512
	ldr r12, [sp]
	mov r12, #0
	add r12, sp, #0
	str r4, [r12, #468]
	str r5, [r12, #472]
	str r6, [r12, #476]
	str r7, [r12, #480]
	str r9, [r12, #484]
	str r10, [r12, #488]
	str r11, [r12, #492]
	str lr, [r12, #496]
	str r8, [r12, #500]
	mov r4, r0
	mov r5, r1
	str r2, [r12, #504]
	str r3, [r12, #508]
	ldr r11, [r12, #512]
	ldr r6, [r12, #516]
	mov r8, r12
	mov r0, #0
	str r0, [r8, #192]
	str r0, [r8, #196]
	str r0, [r8, #200]
	str r0, [r8, #204]
	str r0, [r8, #208]
	str r0, [r8, #212]
	str r0, [r8, #216]
	str r0, [r8, #220]
	str r0, [r8, #224]
	str r0, [r8, #228]
	str r0, [r8, #232]
	str r0, [r8, #236]
	str r0, [r8, #240]
	str r0, [r8, #244]
	str r0, [r8, #248]
	str r0, [r8, #252]
	str r0, [r8, #256]
	ldr r3, [r6, #16]
	movw r0, #64
	subs r12, r3, r0
	mov r7, #0
	adc r7, r7, #0
	sub r7, r7, #1
	and r12, r12, r7
	add r3, r0, r12
	movw r2, #256
	add r2, r2, r8
	sub r2, r2, r3
	ldr r1, [r8, #504]
20:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 20b
	movw r10, #65535
	mov r7, #1
	ldr r0, [r8, #252]
	rev r0, r0
	str r0, [r8, #188]
	movw r1, #105
	movt r1, #40105
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #60]
	ldr r0, [r8, #248]
	rev r0, r0
	str r0, [r8, #184]
	movw r1, #38530
	movt r1, #46471
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #56]
	ldr r0, [r8, #244]
	rev r0, r0
	str r0, [r8, #180]
	movw r1, #56029
	movt r1, #2141
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #52]
	ldr r0, [r8, #240]
	rev r0, r0
	str r0, [r8, #176]
	movw r1, #54145
	movt r1, #7601
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #48]
	ldr r0, [r8, #236]
	rev r0, r0
	str r0, [r8, #172]
	movw r1, #4167
	movt r1, #32684
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #44]
	ldr r0, [r8, #232]
	rev r0, r0
	str r0, [r8, #168]
	movw r1, #24857
	movt r1, #16774
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #40]
	ldr r0, [r8, #228]
	rev r0, r0
	str r0, [r8, #164]
	movw r1, #9753
	movt r1, #19625
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #36]
	ldr r0, [r8, #224]
	rev r0, r0
	str r0, [r8, #160]
	movw r1, #23617
	movt r1, #21822
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #32]
	ldr r0, [r8, #220]
	rev r0, r0
	str r0, [r8, #156]
	movw r1, #2160
	movt r1, #28723
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #28]
	ldr r0, [r8, #216]
	rev r0, r0
	str r0, [r8, #152]
	movw r1, #40138
	movt r1, #54883
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #24]
	ldr r0, [r8, #212]
	rev r0, r0
	str r0, [r8, #148]
	movw r1, #53774
	movt r1, #46025
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #20]
	ldr r0, [r8, #208]
	rev r0, r0
	str r0, [r8, #144]
	movw r1, #36275
	movt r1, #52016
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #16]
	ldr r0, [r8, #204]
	rev r0, r0
	str r0, [r8, #140]
	movw r1, #64519
	movt r1, #13257
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #12]
	ldr r0, [r8, #200]
	rev r0, r0
	str r0, [r8, #136]
	movw r1, #59054
	movt r1, #16340
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #8]
	ldr r0, [r8, #196]
	rev r0, r0
	str r0, [r8, #132]
	movw r1, #50315
	movt r1, #56297
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #4]
	ldr r0, [r8, #192]
	rev r0, r0
	str r0, [r8, #128]
	movw r1, #40376
	movt r1, #43741
	and r2, r0, r10
	and r3, r1, r10
	add r2, r2, r10
	sub r2, r2, r3
	add r2, r2, r7
	lsr r7, r2, #16
	and r2, r2, r10
	lsr r3, r0, #16
	lsr r12, r1, #16
	add r3, r3, r10
	sub r3, r3, r12
	add r3, r3, r7
	lsr r7, r3, #16
	lsl r3, r3, #16
	orr r2, r2, r3
	str r2, [r8, #0]
	mov r12, #0
	sub r7, r12, r7
	ldr r0, [r8, #188]
	ldr r1, [r8, #60]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #188]
	ldr r0, [r8, #184]
	ldr r1, [r8, #56]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #184]
	ldr r0, [r8, #180]
	ldr r1, [r8, #52]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #180]
	ldr r0, [r8, #176]
	ldr r1, [r8, #48]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #176]
	ldr r0, [r8, #172]
	ldr r1, [r8, #44]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #172]
	ldr r0, [r8, #168]
	ldr r1, [r8, #40]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #168]
	ldr r0, [r8, #164]
	ldr r1, [r8, #36]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #164]
	ldr r0, [r8, #160]
	ldr r1, [r8, #32]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #160]
	ldr r0, [r8, #156]
	ldr r1, [r8, #28]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #156]
	ldr r0, [r8, #152]
	ldr r1, [r8, #24]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #152]
	ldr r0, [r8, #148]
	ldr r1, [r8, #20]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #148]
	ldr r0, [r8, #144]
	ldr r1, [r8, #16]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #144]
	ldr r0, [r8, #140]
	ldr r1, [r8, #12]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #140]
	ldr r0, [r8, #136]
	ldr r1, [r8, #8]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #136]
	ldr r0, [r8, #132]
	ldr r1, [r8, #4]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #132]
	ldr r0, [r8, #128]
	ldr r1, [r8, #0]
	eor r1, r1, r0
	and r1, r1, r7
	eor r0, r0, r1
	rev r0, r0
	str r0, [r8, #128]
	movw r0, #257
	movt r0, #257
	mov r1, #0
	str r0, [r8, #64]
	str r1, [r8, #0]
	str r0, [r8, #68]
	str r1, [r8, #4]
	str r0, [r8, #72]
	str r1, [r8, #8]
	str r0, [r8, #76]
	str r1, [r8, #12]
	str r0, [r8, #80]
	str r1, [r8, #16]
	str r0, [r8, #84]
	str r1, [r8, #20]
	str r0, [r8, #88]
	str r1, [r8, #24]
	str r0, [r8, #92]
	str r1, [r8, #28]
	str r0, [r8, #96]
	str r1, [r8, #32]
	str r0, [r8, #100]
	str r1, [r8, #36]
	str r0, [r8, #104]
	str r1, [r8, #40]
	str r0, [r8, #108]
	str r1, [r8, #44]
	str r0, [r8, #112]
	str r1, [r8, #48]
	str r0, [r8, #116]
	str r1, [r8, #52]
	str r0, [r8, #120]
	str r1, [r8, #56]
	str r0, [r8, #124]
	str r1, [r8, #60]
	mov r0, #0
	strb r0, [r11, #3792]
	ldr r0, [r5, #0]
	str r0, [r11, #3793]
	ldr r0, [r5, #4]
	str r0, [r11, #3797]
	ldr r0, [r5, #8]
	str r0, [r11, #3801]
	ldr r0, [r5, #12]
	str r0, [r11, #3805]
	ldr r0, [r5, #16]
	str r0, [r11, #3809]
	ldr r0, [r5, #20]
	str r0, [r11, #3813]
	ldr r0, [r5, #24]
	str r0, [r11, #3817]
	ldr r0, [r5, #28]
	str r0, [r11, #3821]
	ldr r0, [r5, #32]
	str r0, [r11, #3825]
	ldr r0, [r5, #36]
	str r0, [r11, #3829]
	ldr r0, [r5, #40]
	str r0, [r11, #3833]
	ldr r0, [r5, #44]
	str r0, [r11, #3837]
	ldr r0, [r5, #48]
	str r0, [r11, #3841]
	ldr r0, [r5, #52]
	str r0, [r11, #3845]
	ldr r0, [r5, #56]
	str r0, [r11, #3849]
	ldr r0, [r5, #60]
	str r0, [r11, #3853]
	ldr r0, [r8, #128]
	str r0, [r11, #3857]
	ldr r0, [r8, #132]
	str r0, [r11, #3861]
	ldr r0, [r8, #136]
	str r0, [r11, #3865]
	ldr r0, [r8, #140]
	str r0, [r11, #3869]
	ldr r0, [r8, #144]
	str r0, [r11, #3873]
	ldr r0, [r8, #148]
	str r0, [r11, #3877]
	ldr r0, [r8, #152]
	str r0, [r11, #3881]
	ldr r0, [r8, #156]
	str r0, [r11, #3885]
	ldr r0, [r8, #160]
	str r0, [r11, #3889]
	ldr r0, [r8, #164]
	str r0, [r11, #3893]
	ldr r0, [r8, #168]
	str r0, [r11, #3897]
	ldr r0, [r8, #172]
	str r0, [r11, #3901]
	ldr r0, [r8, #176]
	str r0, [r11, #3905]
	ldr r0, [r8, #180]
	str r0, [r11, #3909]
	ldr r0, [r8, #184]
	str r0, [r11, #3913]
	ldr r0, [r8, #188]
	str r0, [r11, #3917]
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #3792
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	mov r3, #0
	movw r7, #129
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #129
	mov r3, #0
	add r10, r8, #0
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #8]
	push {r10, r12}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #0
	mov r3, #0
	add r10, r8, #64
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #8]
	push {r10, r12}
	blx lr
	ldr r12, [sp], #8
	mov r0, #1
	strb r0, [r11, #3792]
	ldr r0, [r5, #0]
	str r0, [r11, #3793]
	ldr r0, [r5, #4]
	str r0, [r11, #3797]
	ldr r0, [r5, #8]
	str r0, [r11, #3801]
	ldr r0, [r5, #12]
	str r0, [r11, #3805]
	ldr r0, [r5, #16]
	str r0, [r11, #3809]
	ldr r0, [r5, #20]
	str r0, [r11, #3813]
	ldr r0, [r5, #24]
	str r0, [r11, #3817]
	ldr r0, [r5, #28]
	str r0, [r11, #3821]
	ldr r0, [r5, #32]
	str r0, [r11, #3825]
	ldr r0, [r5, #36]
	str r0, [r11, #3829]
	ldr r0, [r5, #40]
	str r0, [r11, #3833]
	ldr r0, [r5, #44]
	str r0, [r11, #3837]
	ldr r0, [r5, #48]
	str r0, [r11, #3841]
	ldr r0, [r5, #52]
	str r0, [r11, #3845]
	ldr r0, [r5, #56]
	str r0, [r11, #3849]
	ldr r0, [r5, #60]
	str r0, [r11, #3853]
	ldr r0, [r8, #128]
	str r0, [r11, #3857]
	ldr r0, [r8, #132]
	str r0, [r11, #3861]
	ldr r0, [r8, #136]
	str r0, [r11, #3865]
	ldr r0, [r8, #140]
	str r0, [r11, #3869]
	ldr r0, [r8, #144]
	str r0, [r11, #3873]
	ldr r0, [r8, #148]
	str r0, [r11, #3877]
	ldr r0, [r8, #152]
	str r0, [r11, #3881]
	ldr r0, [r8, #156]
	str r0, [r11, #3885]
	ldr r0, [r8, #160]
	str r0, [r11, #3889]
	ldr r0, [r8, #164]
	str r0, [r11, #3893]
	ldr r0, [r8, #168]
	str r0, [r11, #3897]
	ldr r0, [r8, #172]
	str r0, [r11, #3901]
	ldr r0, [r8, #176]
	str r0, [r11, #3905]
	ldr r0, [r8, #180]
	str r0, [r11, #3909]
	ldr r0, [r8, #184]
	str r0, [r11, #3913]
	ldr r0, [r8, #188]
	str r0, [r11, #3917]
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #3792
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	mov r3, #0
	movw r7, #129
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #129
	mov r3, #0
	add r10, r8, #0
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #8]
	push {r10, r12}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #0
	mov r3, #0
	add r10, r8, #64
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #8]
	push {r10, r12}
	blx lr
	ldr r12, [sp], #8
	movw r9, #128
21:
	mov r0, #0
	str r0, [r8, #464]
22:
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #0
	mov r3, #0
	add r10, r8, #64
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #8]
	push {r10, r12}
	blx lr
	ldr r12, [sp], #8
	add r1, r8, #64
	add r2, r8, #328
	ldr r0, [r8, #464]
	add r2, r2, r0
	ldr r3, [r6, #16]
23:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 23b
	ldr r0, [r8, #464]
	ldr r1, [r6, #16]
	add r0, r0, r1
	str r0, [r8, #464]
	subs r12, r0, #64
	mov r7, #0
	adc r7, r7, #0
	sub r7, r7, #1
	cmp r7, #0
	bne 22b
	mov r0, r4
	mov r1, r5
	add r2, r8, #192
	add r3, r8, #328
	mov r12, r11
	ldr lr, [r8, #508]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	sub r9, r9, #1
	subs r10, r0, #1
	mov r10, #0
	adc r10, r10, #0
	sub r10, r10, #1
	and r7, r10, r9
	cmp r7, #0
	bne 24f
	mov r7, #0
	cmp r7, #0
	b 25f
24:
	mov r0, #0
	strb r0, [r11, #3792]
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #3792
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	mov r3, #0
	movw r7, #1
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #1
	mov r3, #0
	add r10, r8, #0
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #8]
	push {r10, r12}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r11, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r10, r11, r12
	ldr lr, [r6, #4]
	push {r1, r7, r10, r12}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r11, r12
	movw r12, #192
	add r1, r11, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #0
	mov r3, #0
	add r10, r8, #64
	movw r12, #384
	add r12, r11, r12
	ldr lr, [r6, #8]
	push {r10, r12}
	blx lr
	ldr r12, [sp], #8
	mov r7, #1
	cmp r7, #0
25:
	bne 21b
	mov r12, r8
	mov r1, #0
	movw r3, #117
26:
	str r1, [r12, #0]
	add r12, r12, #4
	subs r3, r3, #1
	bne 26b
	mov r12, r8
	ldr r4, [r12, #468]
	ldr r5, [r12, #472]
	ldr r6, [r12, #476]
	ldr r7, [r12, #480]
	ldr r9, [r12, #484]
	ldr r10, [r12, #488]
	ldr r11, [r12, #492]
	ldr lr, [r12, #496]
	ldr r8, [r12, #500]
	add sp, sp, #512
	bx lr
	.p2align 6
