// The functions of `src/internal/vg_brainpoolp512r1_add_mod_p.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_add_mod_p:
	mov r12, r0
	str r4, [r12, #3976]
	str r5, [r12, #3980]
	str r6, [r12, #3984]
	str r7, [r12, #3988]
	str r8, [r12, #3992]
	str r9, [r12, #3996]
	str lr, [r12, #4000]
	movw r4, #18675
	movt r4, #22586
	str r4, [r12, #3912]
	movw r4, #24662
	movt r4, #10410
	str r4, [r12, #3916]
	movw r4, #50821
	movt r4, #11650
	str r4, [r12, #3920]
	movw r4, #65327
	movt r4, #10369
	str r4, [r12, #3924]
	movw r4, #32998
	movt r4, #59043
	str r4, [r12, #3928]
	movw r4, #41258
	movt r4, #44749
	str r4, [r12, #3932]
	movw r4, #26690
	movt r4, #39878
	str r4, [r12, #3936]
	movw r4, #39680
	movt r4, #32077
	str r4, [r12, #3940]
	movw r4, #2161
	movt r4, #28723
	str r4, [r12, #3944]
	movw r4, #40138
	movt r4, #54883
	str r4, [r12, #3948]
	movw r4, #53774
	movt r4, #46025
	str r4, [r12, #3952]
	movw r4, #36275
	movt r4, #52016
	str r4, [r12, #3956]
	movw r4, #64519
	movt r4, #13257
	str r4, [r12, #3960]
	movw r4, #59054
	movt r4, #16340
	str r4, [r12, #3964]
	movw r4, #50315
	movt r4, #56297
	str r4, [r12, #3968]
	movw r4, #40376
	movt r4, #43741
	str r4, [r12, #3972]
	add lr, r12, r1
	add r1, r12, r2
	add r2, r12, r3
	movw r6, #65535
	mov r3, #0
	ldr r7, [r1, #0]
	ldr r8, [r2, #0]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3584]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3588]
	lsr r3, r4, #16
	ldr r7, [r1, #4]
	ldr r8, [r2, #4]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3592]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3596]
	lsr r3, r4, #16
	ldr r7, [r1, #8]
	ldr r8, [r2, #8]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3600]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3604]
	lsr r3, r4, #16
	ldr r7, [r1, #12]
	ldr r8, [r2, #12]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3608]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3612]
	lsr r3, r4, #16
	ldr r7, [r1, #16]
	ldr r8, [r2, #16]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3616]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3620]
	lsr r3, r4, #16
	ldr r7, [r1, #20]
	ldr r8, [r2, #20]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3624]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3628]
	lsr r3, r4, #16
	ldr r7, [r1, #24]
	ldr r8, [r2, #24]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3632]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3636]
	lsr r3, r4, #16
	ldr r7, [r1, #28]
	ldr r8, [r2, #28]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3640]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3644]
	lsr r3, r4, #16
	ldr r7, [r1, #32]
	ldr r8, [r2, #32]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3648]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3652]
	lsr r3, r4, #16
	ldr r7, [r1, #36]
	ldr r8, [r2, #36]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3656]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3660]
	lsr r3, r4, #16
	ldr r7, [r1, #40]
	ldr r8, [r2, #40]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3664]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3668]
	lsr r3, r4, #16
	ldr r7, [r1, #44]
	ldr r8, [r2, #44]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3672]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3676]
	lsr r3, r4, #16
	ldr r7, [r1, #48]
	ldr r8, [r2, #48]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3680]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3684]
	lsr r3, r4, #16
	ldr r7, [r1, #52]
	ldr r8, [r2, #52]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3688]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3692]
	lsr r3, r4, #16
	ldr r7, [r1, #56]
	ldr r8, [r2, #56]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3696]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3700]
	lsr r3, r4, #16
	ldr r7, [r1, #60]
	ldr r8, [r2, #60]
	and r4, r7, r6
	and r5, r8, r6
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3704]
	lsr r3, r4, #16
	lsr r4, r7, #16
	lsr r5, r8, #16
	add r4, r4, r5
	add r4, r4, r3
	and r5, r4, r6
	str r5, [r12, #3708]
	lsr r3, r4, #16
	str r3, [r12, #3712]
	movw r6, #65535
	mov r3, #1
	ldr r7, [r12, #3912]
	ldr r5, [r12, #3584]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3588]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3848]
	ldr r7, [r12, #3916]
	ldr r5, [r12, #3592]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3596]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3852]
	ldr r7, [r12, #3920]
	ldr r5, [r12, #3600]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3604]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3856]
	ldr r7, [r12, #3924]
	ldr r5, [r12, #3608]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3612]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3860]
	ldr r7, [r12, #3928]
	ldr r5, [r12, #3616]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3620]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3864]
	ldr r7, [r12, #3932]
	ldr r5, [r12, #3624]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3628]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3868]
	ldr r7, [r12, #3936]
	ldr r5, [r12, #3632]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3636]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3872]
	ldr r7, [r12, #3940]
	ldr r5, [r12, #3640]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3644]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3876]
	ldr r7, [r12, #3944]
	ldr r5, [r12, #3648]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3652]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3880]
	ldr r7, [r12, #3948]
	ldr r5, [r12, #3656]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3660]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3884]
	ldr r7, [r12, #3952]
	ldr r5, [r12, #3664]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3668]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3888]
	ldr r7, [r12, #3956]
	ldr r5, [r12, #3672]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3676]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3892]
	ldr r7, [r12, #3960]
	ldr r5, [r12, #3680]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3684]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3896]
	ldr r7, [r12, #3964]
	ldr r5, [r12, #3688]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3692]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3900]
	ldr r7, [r12, #3968]
	ldr r5, [r12, #3696]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3700]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3904]
	ldr r7, [r12, #3972]
	ldr r5, [r12, #3704]
	and r4, r7, r6
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	and r8, r5, r6
	ldr r5, [r12, #3708]
	lsr r4, r7, #16
	add r5, r5, r6
	sub r5, r5, r4
	add r5, r5, r3
	lsr r3, r5, #16
	orr r8, r8, r5, lsl #16
	str r8, [r12, #3908]
	ldr r5, [r12, #3712]
	add r3, r3, r5
	mov r4, #0
	sub r3, r4, r3
	ldr r5, [r12, #3584]
	ldr r7, [r12, #3588]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3848]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #0]
	ldr r5, [r12, #3592]
	ldr r7, [r12, #3596]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3852]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #4]
	ldr r5, [r12, #3600]
	ldr r7, [r12, #3604]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3856]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #8]
	ldr r5, [r12, #3608]
	ldr r7, [r12, #3612]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3860]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #12]
	ldr r5, [r12, #3616]
	ldr r7, [r12, #3620]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3864]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #16]
	ldr r5, [r12, #3624]
	ldr r7, [r12, #3628]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3868]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #20]
	ldr r5, [r12, #3632]
	ldr r7, [r12, #3636]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3872]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #24]
	ldr r5, [r12, #3640]
	ldr r7, [r12, #3644]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3876]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #28]
	ldr r5, [r12, #3648]
	ldr r7, [r12, #3652]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3880]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #32]
	ldr r5, [r12, #3656]
	ldr r7, [r12, #3660]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3884]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #36]
	ldr r5, [r12, #3664]
	ldr r7, [r12, #3668]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3888]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #40]
	ldr r5, [r12, #3672]
	ldr r7, [r12, #3676]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3892]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #44]
	ldr r5, [r12, #3680]
	ldr r7, [r12, #3684]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3896]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #48]
	ldr r5, [r12, #3688]
	ldr r7, [r12, #3692]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3900]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #52]
	ldr r5, [r12, #3696]
	ldr r7, [r12, #3700]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3904]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #56]
	ldr r5, [r12, #3704]
	ldr r7, [r12, #3708]
	orr r5, r5, r7, lsl #16
	ldr r7, [r12, #3908]
	eor r7, r7, r5
	and r7, r7, r3
	eor r5, r5, r7
	str r5, [lr, #60]
	ldr r4, [r12, #3976]
	ldr r5, [r12, #3980]
	ldr r6, [r12, #3984]
	ldr r7, [r12, #3988]
	ldr r8, [r12, #3992]
	ldr r9, [r12, #3996]
	ldr lr, [r12, #4000]
	bx lr
	.p2align 5
