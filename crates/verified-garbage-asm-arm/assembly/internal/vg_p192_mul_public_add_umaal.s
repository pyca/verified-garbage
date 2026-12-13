// The functions of `src/internal/vg_p192_mul_public_add_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_mul_public_add_umaal:
	mov r12, r0
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #520
	movw r3, #520
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #592
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #472
	movw r3, #640
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #544
	movw r3, #616
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #496
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #640
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #568
	movw r3, #520
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #616
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #688
	movw r3, #664
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #712
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #688]
	ldr r4, [r12, #692]
	orr r5, r5, r4
	ldr r4, [r12, #696]
	orr r5, r5, r4
	ldr r4, [r12, #700]
	orr r5, r5, r4
	ldr r4, [r12, #704]
	orr r5, r5, r4
	ldr r4, [r12, #708]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r7, r5
	ldr r5, [r12, #520]
	ldr r4, [r12, #524]
	orr r5, r5, r4
	ldr r4, [r12, #528]
	orr r5, r5, r4
	ldr r4, [r12, #532]
	orr r5, r5, r4
	ldr r4, [r12, #536]
	orr r5, r5, r4
	ldr r4, [r12, #540]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r7, r7, r5
	ldr r5, [r12, #592]
	ldr r4, [r12, #596]
	orr r5, r5, r4
	ldr r4, [r12, #600]
	orr r5, r5, r4
	ldr r4, [r12, #604]
	orr r5, r5, r4
	ldr r4, [r12, #608]
	orr r5, r5, r4
	ldr r4, [r12, #612]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r7, r7, r5
	cmp r7, #0
	bne 20f
	mov r10, lr
	mov r0, r12
	movw r1, #400
	movw r2, #472
	movw r3, #520
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #520
	movw r3, #520
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #448
	movw r2, #616
	movw r3, #520
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #424
	movw r2, #496
	movw r3, #136
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #448]
	ldr r4, [r12, #452]
	orr r5, r5, r4
	ldr r4, [r12, #456]
	orr r5, r5, r4
	ldr r4, [r12, #460]
	orr r5, r5, r4
	ldr r4, [r12, #464]
	orr r5, r5, r4
	ldr r4, [r12, #468]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #184]
	ldr r5, [r12, #424]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #424]
	ldr r4, [r12, #188]
	ldr r5, [r12, #428]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #428]
	ldr r4, [r12, #192]
	ldr r5, [r12, #432]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #432]
	ldr r4, [r12, #196]
	ldr r5, [r12, #436]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #436]
	ldr r4, [r12, #200]
	ldr r5, [r12, #440]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #440]
	ldr r4, [r12, #204]
	ldr r5, [r12, #444]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #444]
	mov r10, lr
	mov r0, r12
	movw r1, #472
	movw r2, #544
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #592
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #520
	movw r2, #616
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #496
	movw r2, #568
	movw r3, #136
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #520]
	ldr r4, [r12, #524]
	orr r5, r5, r4
	ldr r4, [r12, #528]
	orr r5, r5, r4
	ldr r4, [r12, #532]
	orr r5, r5, r4
	ldr r4, [r12, #536]
	orr r5, r5, r4
	ldr r4, [r12, #540]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #184]
	ldr r5, [r12, #496]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #496]
	ldr r4, [r12, #188]
	ldr r5, [r12, #500]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #500]
	ldr r4, [r12, #192]
	ldr r5, [r12, #504]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #504]
	ldr r4, [r12, #196]
	ldr r5, [r12, #508]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #508]
	ldr r4, [r12, #200]
	ldr r5, [r12, #512]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #512]
	ldr r4, [r12, #204]
	ldr r5, [r12, #516]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #516]
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #400
	movw r3, #472
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #424
	movw r3, #496
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #448
	movw r3, #520
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #400
	movw r3, #424
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #472
	movw r3, #496
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #688
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #616
	movw r3, #640
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #688
	movw r2, #688
	movw r3, #712
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #400
	movw r3, #448
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #472
	movw r3, #520
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #736
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #616
	movw r3, #664
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #736
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #424
	movw r3, #448
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #496
	movw r3, #520
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #544
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #640
	movw r3, #664
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #544
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #592
	movw r2, #208
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #232
	movw r3, #664
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #592
	movw r2, #544
	movw r3, #592
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #640
	movw r3, #592
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #592
	movw r2, #640
	movw r3, #592
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #568
	movw r2, #544
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #616
	movw r3, #616
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #640
	movw r3, #616
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #208
	movw r3, #664
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #232
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #640
	movw r3, #664
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #616
	movw r3, #664
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #208
	movw r3, #664
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #664
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #640
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #568
	movw r2, #568
	movw r3, #616
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #736
	movw r3, #712
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #688
	movw r3, #544
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #544
	movw r3, #616
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #688
	movw r3, #640
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #592
	movw r2, #736
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #592
	movw r2, #592
	movw r3, #616
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #400
	movw r2, #544
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #592
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #424
	movw r2, #568
	movw r3, #616
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #448
	movw r2, #592
	movw r3, #136
	bl {vg_p192_add_mod_p_umaal}
	mov lr, r10
	b 21f
20:
	mov r10, lr
	mov r0, r12
	movw r1, #616
	movw r2, #688
	movw r3, #688
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #616
	movw r3, #688
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #664
	movw r3, #616
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #400
	movw r2, #736
	movw r3, #736
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #400
	movw r2, #400
	movw r3, #640
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #400
	movw r2, #400
	movw r3, #664
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #400
	movw r2, #400
	movw r3, #664
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #424
	movw r2, #664
	movw r3, #400
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #424
	movw r2, #736
	movw r3, #424
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #712
	movw r2, #712
	movw r3, #640
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #424
	movw r2, #424
	movw r3, #712
	bl {vg_p192_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #448
	movw r2, #520
	movw r3, #592
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #448
	movw r2, #448
	movw r3, #688
	bl {vg_p192_mul_mod_p_umaal}
	mov lr, r10
21:
	bx lr
	.p2align 6
