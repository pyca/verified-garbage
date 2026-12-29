// The functions of `src/internal/vg_ecdsa_p521_sign_rfc6979.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdsa_p521_sign_rfc6979:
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
	ldr r10, [r12, #512]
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
	movw r0, #66
	subs r12, r3, r0
	mov r7, #0
	adc r7, r7, #0
	sub r7, r7, #1
	and r12, r12, r7
	add r3, r0, r12
	movw r2, #258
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
	mov r0, #0
	str r0, [r8, #260]
	str r0, [r8, #264]
	str r0, [r8, #268]
	str r0, [r8, #272]
	str r0, [r8, #276]
	str r0, [r8, #280]
	str r0, [r8, #284]
	str r0, [r8, #288]
	str r0, [r8, #292]
	str r0, [r8, #296]
	str r0, [r8, #300]
	str r0, [r8, #304]
	str r0, [r8, #308]
	str r0, [r8, #312]
	str r0, [r8, #316]
	str r0, [r8, #320]
	str r0, [r8, #324]
	ldr r3, [r6, #16]
	movw r2, #325
	add r2, r2, r8
	sub r2, r2, r3
	ldr r1, [r8, #504]
21:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 21b
	mov r2, r4
	mov r3, r5
	add r1, r8, #260
	mov r12, r10
	ldr r4, [r1, #62]
	rev r4, r4
	str r4, [r12, #3936]
	ldr r4, [r1, #58]
	rev r4, r4
	str r4, [r12, #3940]
	ldr r4, [r1, #54]
	rev r4, r4
	str r4, [r12, #3944]
	ldr r4, [r1, #50]
	rev r4, r4
	str r4, [r12, #3948]
	ldr r4, [r1, #46]
	rev r4, r4
	str r4, [r12, #3952]
	ldr r4, [r1, #42]
	rev r4, r4
	str r4, [r12, #3956]
	ldr r4, [r1, #38]
	rev r4, r4
	str r4, [r12, #3960]
	ldr r4, [r1, #34]
	rev r4, r4
	str r4, [r12, #3964]
	ldr r4, [r1, #30]
	rev r4, r4
	str r4, [r12, #3968]
	ldr r4, [r1, #26]
	rev r4, r4
	str r4, [r12, #3972]
	ldr r4, [r1, #22]
	rev r4, r4
	str r4, [r12, #3976]
	ldr r4, [r1, #18]
	rev r4, r4
	str r4, [r12, #3980]
	ldr r4, [r1, #14]
	rev r4, r4
	str r4, [r12, #3984]
	ldr r4, [r1, #10]
	rev r4, r4
	str r4, [r12, #3988]
	ldr r4, [r1, #6]
	rev r4, r4
	str r4, [r12, #3992]
	ldr r4, [r1, #2]
	rev r4, r4
	str r4, [r12, #3996]
	ldr r4, [r1, #0]
	rev r4, r4
	lsr r4, r4, #16
	str r4, [r12, #4000]
	mov r4, #0
	str r4, [r12, #4004]
	ldr r4, [r12, #3936]
	lsr r4, r4, #1
	ldr r5, [r12, #3940]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3936]
	ldr r4, [r12, #3940]
	lsr r4, r4, #1
	ldr r5, [r12, #3944]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3940]
	ldr r4, [r12, #3944]
	lsr r4, r4, #1
	ldr r5, [r12, #3948]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3944]
	ldr r4, [r12, #3948]
	lsr r4, r4, #1
	ldr r5, [r12, #3952]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3948]
	ldr r4, [r12, #3952]
	lsr r4, r4, #1
	ldr r5, [r12, #3956]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3952]
	ldr r4, [r12, #3956]
	lsr r4, r4, #1
	ldr r5, [r12, #3960]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3956]
	ldr r4, [r12, #3960]
	lsr r4, r4, #1
	ldr r5, [r12, #3964]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3960]
	ldr r4, [r12, #3964]
	lsr r4, r4, #1
	ldr r5, [r12, #3968]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3964]
	ldr r4, [r12, #3968]
	lsr r4, r4, #1
	ldr r5, [r12, #3972]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3968]
	ldr r4, [r12, #3972]
	lsr r4, r4, #1
	ldr r5, [r12, #3976]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3972]
	ldr r4, [r12, #3976]
	lsr r4, r4, #1
	ldr r5, [r12, #3980]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3976]
	ldr r4, [r12, #3980]
	lsr r4, r4, #1
	ldr r5, [r12, #3984]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3980]
	ldr r4, [r12, #3984]
	lsr r4, r4, #1
	ldr r5, [r12, #3988]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3984]
	ldr r4, [r12, #3988]
	lsr r4, r4, #1
	ldr r5, [r12, #3992]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3988]
	ldr r4, [r12, #3992]
	lsr r4, r4, #1
	ldr r5, [r12, #3996]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3992]
	ldr r4, [r12, #3996]
	lsr r4, r4, #1
	ldr r5, [r12, #4000]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #3996]
	ldr r4, [r12, #4000]
	lsr r4, r4, #1
	ldr r5, [r12, #4004]
	orr r4, r4, r5, lsl #31
	str r4, [r12, #4000]
	ldr r4, [r12, #4004]
	lsr r4, r4, #1
	str r4, [r12, #4004]
	movw r10, #65535
	movt r10, #65535
	ldr r4, [r12, #3936]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #322]
	ldr r4, [r12, #3940]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #318]
	ldr r4, [r12, #3944]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #314]
	ldr r4, [r12, #3948]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #310]
	ldr r4, [r12, #3952]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #306]
	ldr r4, [r12, #3956]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #302]
	ldr r4, [r12, #3960]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #298]
	ldr r4, [r12, #3964]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #294]
	ldr r4, [r12, #3968]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #290]
	ldr r4, [r12, #3972]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #286]
	ldr r4, [r12, #3976]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #282]
	ldr r4, [r12, #3980]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #278]
	ldr r4, [r12, #3984]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #274]
	ldr r4, [r12, #3988]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #270]
	ldr r4, [r12, #3992]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #266]
	ldr r4, [r12, #3996]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #262]
	ldr r4, [r12, #4000]
	and r4, r4, r10
	lsr r5, r4, #8
	strb r5, [r8, #260]
	strb r4, [r8, #261]
	mov r4, r2
	mov r5, r3
	mov r10, r12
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
	strb r0, [r10, #3792]
	ldr r0, [r5, #0]
	str r0, [r10, #3793]
	ldr r0, [r5, #4]
	str r0, [r10, #3797]
	ldr r0, [r5, #8]
	str r0, [r10, #3801]
	ldr r0, [r5, #12]
	str r0, [r10, #3805]
	ldr r0, [r5, #16]
	str r0, [r10, #3809]
	ldr r0, [r5, #20]
	str r0, [r10, #3813]
	ldr r0, [r5, #24]
	str r0, [r10, #3817]
	ldr r0, [r5, #28]
	str r0, [r10, #3821]
	ldr r0, [r5, #32]
	str r0, [r10, #3825]
	ldr r0, [r5, #36]
	str r0, [r10, #3829]
	ldr r0, [r5, #40]
	str r0, [r10, #3833]
	ldr r0, [r5, #44]
	str r0, [r10, #3837]
	ldr r0, [r5, #48]
	str r0, [r10, #3841]
	ldr r0, [r5, #52]
	str r0, [r10, #3845]
	ldr r0, [r5, #56]
	str r0, [r10, #3849]
	ldr r0, [r5, #60]
	str r0, [r10, #3853]
	ldr r0, [r5, #62]
	str r0, [r10, #3855]
	ldr r0, [r8, #192]
	str r0, [r10, #3859]
	ldr r0, [r8, #196]
	str r0, [r10, #3863]
	ldr r0, [r8, #200]
	str r0, [r10, #3867]
	ldr r0, [r8, #204]
	str r0, [r10, #3871]
	ldr r0, [r8, #208]
	str r0, [r10, #3875]
	ldr r0, [r8, #212]
	str r0, [r10, #3879]
	ldr r0, [r8, #216]
	str r0, [r10, #3883]
	ldr r0, [r8, #220]
	str r0, [r10, #3887]
	ldr r0, [r8, #224]
	str r0, [r10, #3891]
	ldr r0, [r8, #228]
	str r0, [r10, #3895]
	ldr r0, [r8, #232]
	str r0, [r10, #3899]
	ldr r0, [r8, #236]
	str r0, [r10, #3903]
	ldr r0, [r8, #240]
	str r0, [r10, #3907]
	ldr r0, [r8, #244]
	str r0, [r10, #3911]
	ldr r0, [r8, #248]
	str r0, [r10, #3915]
	ldr r0, [r8, #252]
	str r0, [r10, #3919]
	ldr r0, [r8, #254]
	str r0, [r10, #3921]
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #3792
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	mov r3, #0
	movw r7, #133
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #133
	mov r3, #0
	add r7, r8, #0
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #8]
	push {r7, r12}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #0
	mov r3, #0
	add r7, r8, #64
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #8]
	push {r7, r12}
	blx lr
	ldr r12, [sp], #8
	mov r0, #1
	strb r0, [r10, #3792]
	ldr r0, [r5, #0]
	str r0, [r10, #3793]
	ldr r0, [r5, #4]
	str r0, [r10, #3797]
	ldr r0, [r5, #8]
	str r0, [r10, #3801]
	ldr r0, [r5, #12]
	str r0, [r10, #3805]
	ldr r0, [r5, #16]
	str r0, [r10, #3809]
	ldr r0, [r5, #20]
	str r0, [r10, #3813]
	ldr r0, [r5, #24]
	str r0, [r10, #3817]
	ldr r0, [r5, #28]
	str r0, [r10, #3821]
	ldr r0, [r5, #32]
	str r0, [r10, #3825]
	ldr r0, [r5, #36]
	str r0, [r10, #3829]
	ldr r0, [r5, #40]
	str r0, [r10, #3833]
	ldr r0, [r5, #44]
	str r0, [r10, #3837]
	ldr r0, [r5, #48]
	str r0, [r10, #3841]
	ldr r0, [r5, #52]
	str r0, [r10, #3845]
	ldr r0, [r5, #56]
	str r0, [r10, #3849]
	ldr r0, [r5, #60]
	str r0, [r10, #3853]
	ldr r0, [r5, #62]
	str r0, [r10, #3855]
	ldr r0, [r8, #192]
	str r0, [r10, #3859]
	ldr r0, [r8, #196]
	str r0, [r10, #3863]
	ldr r0, [r8, #200]
	str r0, [r10, #3867]
	ldr r0, [r8, #204]
	str r0, [r10, #3871]
	ldr r0, [r8, #208]
	str r0, [r10, #3875]
	ldr r0, [r8, #212]
	str r0, [r10, #3879]
	ldr r0, [r8, #216]
	str r0, [r10, #3883]
	ldr r0, [r8, #220]
	str r0, [r10, #3887]
	ldr r0, [r8, #224]
	str r0, [r10, #3891]
	ldr r0, [r8, #228]
	str r0, [r10, #3895]
	ldr r0, [r8, #232]
	str r0, [r10, #3899]
	ldr r0, [r8, #236]
	str r0, [r10, #3903]
	ldr r0, [r8, #240]
	str r0, [r10, #3907]
	ldr r0, [r8, #244]
	str r0, [r10, #3911]
	ldr r0, [r8, #248]
	str r0, [r10, #3915]
	ldr r0, [r8, #252]
	str r0, [r10, #3919]
	ldr r0, [r8, #254]
	str r0, [r10, #3921]
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #3792
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	mov r3, #0
	movw r7, #133
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #133
	mov r3, #0
	add r7, r8, #0
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #8]
	push {r7, r12}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #0
	mov r3, #0
	add r7, r8, #64
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #8]
	push {r7, r12}
	blx lr
	ldr r12, [sp], #8
	movw r9, #8
22:
	mov r0, #0
	str r0, [r8, #464]
23:
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #0
	mov r3, #0
	add r7, r8, #64
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #8]
	push {r7, r12}
	blx lr
	ldr r12, [sp], #8
	add r1, r8, #64
	add r2, r8, #328
	ldr r0, [r8, #464]
	add r2, r2, r0
	ldr r3, [r6, #16]
24:
	ldrb r12, [r1, #0]
	strb r12, [r2, #0]
	add r1, r1, #1
	add r2, r2, #1
	subs r3, r3, #1
	bne 24b
	ldr r0, [r8, #464]
	ldr r1, [r6, #16]
	add r0, r0, r1
	str r0, [r8, #464]
	subs r12, r0, #66
	mov r7, #0
	adc r7, r7, #0
	sub r7, r7, #1
	cmp r7, #0
	bne 23b
	mov r2, r4
	mov r3, r5
	add r1, r8, #328
	mov r12, r10
	ldr r4, [r1, #62]
	rev r4, r4
	str r4, [r12, #3936]
	ldr r4, [r1, #58]
	rev r4, r4
	str r4, [r12, #3940]
	ldr r4, [r1, #54]
	rev r4, r4
	str r4, [r12, #3944]
	ldr r4, [r1, #50]
	rev r4, r4
	str r4, [r12, #3948]
	ldr r4, [r1, #46]
	rev r4, r4
	str r4, [r12, #3952]
	ldr r4, [r1, #42]
	rev r4, r4
	str r4, [r12, #3956]
	ldr r4, [r1, #38]
	rev r4, r4
	str r4, [r12, #3960]
	ldr r4, [r1, #34]
	rev r4, r4
	str r4, [r12, #3964]
	ldr r4, [r1, #30]
	rev r4, r4
	str r4, [r12, #3968]
	ldr r4, [r1, #26]
	rev r4, r4
	str r4, [r12, #3972]
	ldr r4, [r1, #22]
	rev r4, r4
	str r4, [r12, #3976]
	ldr r4, [r1, #18]
	rev r4, r4
	str r4, [r12, #3980]
	ldr r4, [r1, #14]
	rev r4, r4
	str r4, [r12, #3984]
	ldr r4, [r1, #10]
	rev r4, r4
	str r4, [r12, #3988]
	ldr r4, [r1, #6]
	rev r4, r4
	str r4, [r12, #3992]
	ldr r4, [r1, #2]
	rev r4, r4
	str r4, [r12, #3996]
	ldr r4, [r1, #0]
	rev r4, r4
	lsr r4, r4, #16
	str r4, [r12, #4000]
	mov r4, #0
	str r4, [r12, #4004]
	ldr r4, [r12, #3936]
	lsr r4, r4, #7
	ldr r5, [r12, #3940]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3936]
	ldr r4, [r12, #3940]
	lsr r4, r4, #7
	ldr r5, [r12, #3944]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3940]
	ldr r4, [r12, #3944]
	lsr r4, r4, #7
	ldr r5, [r12, #3948]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3944]
	ldr r4, [r12, #3948]
	lsr r4, r4, #7
	ldr r5, [r12, #3952]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3948]
	ldr r4, [r12, #3952]
	lsr r4, r4, #7
	ldr r5, [r12, #3956]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3952]
	ldr r4, [r12, #3956]
	lsr r4, r4, #7
	ldr r5, [r12, #3960]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3956]
	ldr r4, [r12, #3960]
	lsr r4, r4, #7
	ldr r5, [r12, #3964]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3960]
	ldr r4, [r12, #3964]
	lsr r4, r4, #7
	ldr r5, [r12, #3968]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3964]
	ldr r4, [r12, #3968]
	lsr r4, r4, #7
	ldr r5, [r12, #3972]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3968]
	ldr r4, [r12, #3972]
	lsr r4, r4, #7
	ldr r5, [r12, #3976]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3972]
	ldr r4, [r12, #3976]
	lsr r4, r4, #7
	ldr r5, [r12, #3980]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3976]
	ldr r4, [r12, #3980]
	lsr r4, r4, #7
	ldr r5, [r12, #3984]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3980]
	ldr r4, [r12, #3984]
	lsr r4, r4, #7
	ldr r5, [r12, #3988]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3984]
	ldr r4, [r12, #3988]
	lsr r4, r4, #7
	ldr r5, [r12, #3992]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3988]
	ldr r4, [r12, #3992]
	lsr r4, r4, #7
	ldr r5, [r12, #3996]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3992]
	ldr r4, [r12, #3996]
	lsr r4, r4, #7
	ldr r5, [r12, #4000]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #3996]
	ldr r4, [r12, #4000]
	lsr r4, r4, #7
	ldr r5, [r12, #4004]
	orr r4, r4, r5, lsl #25
	str r4, [r12, #4000]
	ldr r4, [r12, #4004]
	lsr r4, r4, #7
	str r4, [r12, #4004]
	movw r10, #65535
	movt r10, #65535
	ldr r4, [r12, #3936]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #390]
	ldr r4, [r12, #3940]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #386]
	ldr r4, [r12, #3944]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #382]
	ldr r4, [r12, #3948]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #378]
	ldr r4, [r12, #3952]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #374]
	ldr r4, [r12, #3956]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #370]
	ldr r4, [r12, #3960]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #366]
	ldr r4, [r12, #3964]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #362]
	ldr r4, [r12, #3968]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #358]
	ldr r4, [r12, #3972]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #354]
	ldr r4, [r12, #3976]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #350]
	ldr r4, [r12, #3980]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #346]
	ldr r4, [r12, #3984]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #342]
	ldr r4, [r12, #3988]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #338]
	ldr r4, [r12, #3992]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #334]
	ldr r4, [r12, #3996]
	and r4, r4, r10
	rev r4, r4
	str r4, [r8, #330]
	ldr r4, [r12, #4000]
	and r4, r4, r10
	lsr r5, r4, #8
	strb r5, [r8, #328]
	strb r4, [r8, #329]
	mov r4, r2
	mov r5, r3
	mov r10, r12
	mov r0, r4
	mov r1, r5
	add r2, r8, #260
	add r3, r8, #328
	mov r12, r10
	ldr lr, [r8, #508]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	sub r9, r9, #1
	subs r12, r0, #1
	mov r12, #0
	adc r12, r12, #0
	sub r12, r12, #1
	and r7, r12, r9
	cmp r7, #0
	bne 25f
	mov r7, #0
	cmp r7, #0
	b 26f
25:
	mov r0, #0
	strb r0, [r10, #3792]
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #3792
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	mov r3, #0
	movw r7, #1
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #1
	mov r3, #0
	add r7, r8, #0
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #8]
	push {r7, r12}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	add r2, r8, #0
	ldr r3, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #0]
	push {r12, lr}
	blx lr
	ldr r12, [sp], #8
	movw r12, #0
	add r0, r10, r12
	add r1, r8, #64
	ldr r2, [r6, #20]
	mov r3, #0
	ldr r7, [r6, #16]
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #4]
	push {r1, r7, r12, lr}
	blx lr
	ldr r1, [sp], #16
	movw r12, #0
	add r0, r10, r12
	movw r12, #192
	add r1, r10, r12
	ldr r2, [r6, #20]
	ldr r3, [r6, #16]
	add r2, r2, r3
	add r2, r2, #0
	mov r3, #0
	add r7, r8, #64
	movw r12, #384
	add r12, r10, r12
	ldr lr, [r6, #8]
	push {r7, r12}
	blx lr
	ldr r12, [sp], #8
	mov r7, #1
	cmp r7, #0
26:
	bne 22b
	mov r12, r8
	mov r1, #0
	movw r3, #117
27:
	str r1, [r12, #0]
	add r12, r12, #4
	subs r3, r3, #1
	bne 27b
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
