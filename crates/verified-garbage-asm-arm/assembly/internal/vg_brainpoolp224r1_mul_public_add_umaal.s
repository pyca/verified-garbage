// The functions of `src/internal/vg_brainpoolp224r1_mul_public_add_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp224r1_mul_public_add_umaal:
	mov r12, r0
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #672
	movw r3, #672
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #768
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #608
	movw r3, #832
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #896
	movw r2, #704
	movw r3, #800
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #640
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #928
	movw r3, #832
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #960
	movw r2, #736
	movw r3, #672
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #960
	movw r2, #960
	movw r3, #800
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #896
	movw r2, #896
	movw r3, #864
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #960
	movw r2, #960
	movw r3, #928
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #896]
	ldr r4, [r12, #900]
	orr r5, r5, r4
	ldr r4, [r12, #904]
	orr r5, r5, r4
	ldr r4, [r12, #908]
	orr r5, r5, r4
	ldr r4, [r12, #912]
	orr r5, r5, r4
	ldr r4, [r12, #916]
	orr r5, r5, r4
	ldr r4, [r12, #920]
	orr r5, r5, r4
	ldr r4, [r12, #924]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r7, r5
	ldr r5, [r12, #672]
	ldr r4, [r12, #676]
	orr r5, r5, r4
	ldr r4, [r12, #680]
	orr r5, r5, r4
	ldr r4, [r12, #684]
	orr r5, r5, r4
	ldr r4, [r12, #688]
	orr r5, r5, r4
	ldr r4, [r12, #692]
	orr r5, r5, r4
	ldr r4, [r12, #696]
	orr r5, r5, r4
	ldr r4, [r12, #700]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r7, r7, r5
	ldr r5, [r12, #768]
	ldr r4, [r12, #772]
	orr r5, r5, r4
	ldr r4, [r12, #776]
	orr r5, r5, r4
	ldr r4, [r12, #780]
	orr r5, r5, r4
	ldr r4, [r12, #784]
	orr r5, r5, r4
	ldr r4, [r12, #788]
	orr r5, r5, r4
	ldr r4, [r12, #792]
	orr r5, r5, r4
	ldr r4, [r12, #796]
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
	movw r1, #512
	movw r2, #608
	movw r3, #672
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #672
	movw r3, #672
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #576
	movw r2, #800
	movw r3, #672
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #640
	movw r3, #160
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #576]
	ldr r4, [r12, #580]
	orr r5, r5, r4
	ldr r4, [r12, #584]
	orr r5, r5, r4
	ldr r4, [r12, #588]
	orr r5, r5, r4
	ldr r4, [r12, #592]
	orr r5, r5, r4
	ldr r4, [r12, #596]
	orr r5, r5, r4
	ldr r4, [r12, #600]
	orr r5, r5, r4
	ldr r4, [r12, #604]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #224]
	ldr r5, [r12, #544]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #544]
	ldr r4, [r12, #228]
	ldr r5, [r12, #548]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #548]
	ldr r4, [r12, #232]
	ldr r5, [r12, #552]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #552]
	ldr r4, [r12, #236]
	ldr r5, [r12, #556]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #556]
	ldr r4, [r12, #240]
	ldr r5, [r12, #560]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #560]
	ldr r4, [r12, #244]
	ldr r5, [r12, #564]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #564]
	ldr r4, [r12, #248]
	ldr r5, [r12, #568]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #568]
	ldr r4, [r12, #252]
	ldr r5, [r12, #572]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #572]
	mov r10, lr
	mov r0, r12
	movw r1, #608
	movw r2, #704
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #768
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #672
	movw r2, #800
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #640
	movw r2, #736
	movw r3, #160
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #672]
	ldr r4, [r12, #676]
	orr r5, r5, r4
	ldr r4, [r12, #680]
	orr r5, r5, r4
	ldr r4, [r12, #684]
	orr r5, r5, r4
	ldr r4, [r12, #688]
	orr r5, r5, r4
	ldr r4, [r12, #692]
	orr r5, r5, r4
	ldr r4, [r12, #696]
	orr r5, r5, r4
	ldr r4, [r12, #700]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #224]
	ldr r5, [r12, #640]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #640]
	ldr r4, [r12, #228]
	ldr r5, [r12, #644]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #644]
	ldr r4, [r12, #232]
	ldr r5, [r12, #648]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #648]
	ldr r4, [r12, #236]
	ldr r5, [r12, #652]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #652]
	ldr r4, [r12, #240]
	ldr r5, [r12, #656]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #656]
	ldr r4, [r12, #244]
	ldr r5, [r12, #660]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #660]
	ldr r4, [r12, #248]
	ldr r5, [r12, #664]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #664]
	ldr r4, [r12, #252]
	ldr r5, [r12, #668]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #668]
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #512
	movw r3, #608
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #544
	movw r3, #640
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #576
	movw r3, #672
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #896
	movw r2, #512
	movw r3, #544
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #608
	movw r3, #640
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #896
	movw r2, #896
	movw r3, #928
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #800
	movw r3, #832
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #896
	movw r2, #896
	movw r3, #928
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #512
	movw r3, #576
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #960
	movw r2, #608
	movw r3, #672
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #928
	movw r3, #960
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #960
	movw r2, #800
	movw r3, #864
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #928
	movw r3, #960
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #960
	movw r2, #544
	movw r3, #576
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #640
	movw r3, #672
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #960
	movw r2, #960
	movw r3, #704
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #832
	movw r3, #864
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #960
	movw r2, #960
	movw r3, #704
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #768
	movw r2, #256
	movw r3, #928
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #288
	movw r3, #864
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #768
	movw r2, #704
	movw r3, #768
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #832
	movw r3, #768
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #768
	movw r2, #832
	movw r3, #768
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #704
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #800
	movw r3, #800
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #832
	movw r3, #800
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #256
	movw r3, #864
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #288
	movw r3, #928
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #832
	movw r3, #864
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #800
	movw r3, #864
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #256
	movw r3, #864
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #928
	movw r3, #864
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #832
	movw r3, #928
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #736
	movw r2, #736
	movw r3, #800
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #960
	movw r3, #928
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #896
	movw r3, #704
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #704
	movw r3, #800
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #896
	movw r3, #832
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #768
	movw r2, #960
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #768
	movw r2, #768
	movw r3, #800
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #512
	movw r2, #704
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #768
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #736
	movw r3, #800
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #576
	movw r2, #768
	movw r3, #160
	bl {vg_brainpoolp224r1_add_mod_p_umaal}
	mov lr, r10
	b 21f
20:
	mov r10, lr
	mov r0, r12
	movw r1, #800
	movw r2, #896
	movw r3, #896
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #832
	movw r2, #800
	movw r3, #896
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #864
	movw r3, #800
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #512
	movw r2, #960
	movw r3, #960
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #512
	movw r2, #512
	movw r3, #832
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #512
	movw r2, #512
	movw r3, #864
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #512
	movw r2, #512
	movw r3, #864
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #864
	movw r3, #512
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #960
	movw r3, #544
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #928
	movw r2, #928
	movw r3, #832
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #544
	movw r2, #544
	movw r3, #928
	bl {vg_brainpoolp224r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #576
	movw r2, #672
	movw r3, #768
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #576
	movw r2, #576
	movw r3, #896
	bl {vg_brainpoolp224r1_mul_mod_p_umaal}
	mov lr, r10
21:
	bx lr
	.p2align 6
