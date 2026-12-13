// The functions of `src/internal/vg_brainpoolp320r1_mul_public_add_umaal.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_mul_public_add_umaal:
	mov r12, r0
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #824
	movw r3, #824
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #944
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1064
	movw r2, #744
	movw r3, #1024
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1104
	movw r2, #864
	movw r3, #984
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #784
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1144
	movw r3, #1024
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #904
	movw r3, #824
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #1184
	movw r3, #984
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1104
	movw r2, #1104
	movw r3, #1064
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #1184
	movw r3, #1144
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #1104]
	ldr r4, [r12, #1108]
	orr r5, r5, r4
	ldr r4, [r12, #1112]
	orr r5, r5, r4
	ldr r4, [r12, #1116]
	orr r5, r5, r4
	ldr r4, [r12, #1120]
	orr r5, r5, r4
	ldr r4, [r12, #1124]
	orr r5, r5, r4
	ldr r4, [r12, #1128]
	orr r5, r5, r4
	ldr r4, [r12, #1132]
	orr r5, r5, r4
	ldr r4, [r12, #1136]
	orr r5, r5, r4
	ldr r4, [r12, #1140]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r7, r5
	ldr r5, [r12, #824]
	ldr r4, [r12, #828]
	orr r5, r5, r4
	ldr r4, [r12, #832]
	orr r5, r5, r4
	ldr r4, [r12, #836]
	orr r5, r5, r4
	ldr r4, [r12, #840]
	orr r5, r5, r4
	ldr r4, [r12, #844]
	orr r5, r5, r4
	ldr r4, [r12, #848]
	orr r5, r5, r4
	ldr r4, [r12, #852]
	orr r5, r5, r4
	ldr r4, [r12, #856]
	orr r5, r5, r4
	ldr r4, [r12, #860]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	and r7, r7, r5
	ldr r5, [r12, #944]
	ldr r4, [r12, #948]
	orr r5, r5, r4
	ldr r4, [r12, #952]
	orr r5, r5, r4
	ldr r4, [r12, #956]
	orr r5, r5, r4
	ldr r4, [r12, #960]
	orr r5, r5, r4
	ldr r4, [r12, #964]
	orr r5, r5, r4
	ldr r4, [r12, #968]
	orr r5, r5, r4
	ldr r4, [r12, #972]
	orr r5, r5, r4
	ldr r4, [r12, #976]
	orr r5, r5, r4
	ldr r4, [r12, #980]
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
	movw r1, #624
	movw r2, #744
	movw r3, #824
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #824
	movw r3, #824
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #984
	movw r3, #824
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #784
	movw r3, #184
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #704]
	ldr r4, [r12, #708]
	orr r5, r5, r4
	ldr r4, [r12, #712]
	orr r5, r5, r4
	ldr r4, [r12, #716]
	orr r5, r5, r4
	ldr r4, [r12, #720]
	orr r5, r5, r4
	ldr r4, [r12, #724]
	orr r5, r5, r4
	ldr r4, [r12, #728]
	orr r5, r5, r4
	ldr r4, [r12, #732]
	orr r5, r5, r4
	ldr r4, [r12, #736]
	orr r5, r5, r4
	ldr r4, [r12, #740]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #264]
	ldr r5, [r12, #664]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #664]
	ldr r4, [r12, #268]
	ldr r5, [r12, #668]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #668]
	ldr r4, [r12, #272]
	ldr r5, [r12, #672]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #672]
	ldr r4, [r12, #276]
	ldr r5, [r12, #676]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #676]
	ldr r4, [r12, #280]
	ldr r5, [r12, #680]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #680]
	ldr r4, [r12, #284]
	ldr r5, [r12, #684]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #684]
	ldr r4, [r12, #288]
	ldr r5, [r12, #688]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #688]
	ldr r4, [r12, #292]
	ldr r5, [r12, #692]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #692]
	ldr r4, [r12, #296]
	ldr r5, [r12, #696]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #696]
	ldr r4, [r12, #300]
	ldr r5, [r12, #700]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #700]
	mov r10, lr
	mov r0, r12
	movw r1, #744
	movw r2, #864
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #944
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #824
	movw r2, #984
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #784
	movw r2, #904
	movw r3, #184
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	ldr r5, [r12, #824]
	ldr r4, [r12, #828]
	orr r5, r5, r4
	ldr r4, [r12, #832]
	orr r5, r5, r4
	ldr r4, [r12, #836]
	orr r5, r5, r4
	ldr r4, [r12, #840]
	orr r5, r5, r4
	ldr r4, [r12, #844]
	orr r5, r5, r4
	ldr r4, [r12, #848]
	orr r5, r5, r4
	ldr r4, [r12, #852]
	orr r5, r5, r4
	ldr r4, [r12, #856]
	orr r5, r5, r4
	ldr r4, [r12, #860]
	orr r5, r5, r4
	mov r4, #0
	sub r4, r4, r5
	orr r4, r4, r5
	lsr r4, r4, #31
	mov r5, #0
	sub r5, r5, r4
	mov r10, r5
	ldr r4, [r12, #264]
	ldr r5, [r12, #784]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #784]
	ldr r4, [r12, #268]
	ldr r5, [r12, #788]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #788]
	ldr r4, [r12, #272]
	ldr r5, [r12, #792]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #792]
	ldr r4, [r12, #276]
	ldr r5, [r12, #796]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #796]
	ldr r4, [r12, #280]
	ldr r5, [r12, #800]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #800]
	ldr r4, [r12, #284]
	ldr r5, [r12, #804]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #804]
	ldr r4, [r12, #288]
	ldr r5, [r12, #808]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #808]
	ldr r4, [r12, #292]
	ldr r5, [r12, #812]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #812]
	ldr r4, [r12, #296]
	ldr r5, [r12, #816]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #816]
	ldr r4, [r12, #300]
	ldr r5, [r12, #820]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #820]
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #624
	movw r3, #744
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #664
	movw r3, #784
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1064
	movw r2, #704
	movw r3, #824
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1104
	movw r2, #624
	movw r3, #664
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #744
	movw r3, #784
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1104
	movw r2, #1104
	movw r3, #1144
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #984
	movw r3, #1024
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1104
	movw r2, #1104
	movw r3, #1144
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #624
	movw r3, #704
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #744
	movw r3, #824
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1144
	movw r3, #1184
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #984
	movw r3, #1064
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1144
	movw r3, #1184
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #664
	movw r3, #704
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #784
	movw r3, #824
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #1184
	movw r3, #864
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #1024
	movw r3, #1064
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1184
	movw r2, #1184
	movw r3, #864
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #944
	movw r2, #304
	movw r3, #1144
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #344
	movw r3, #1064
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #944
	movw r2, #864
	movw r3, #944
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #1024
	movw r3, #944
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #944
	movw r2, #1024
	movw r3, #944
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #904
	movw r2, #864
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #984
	movw r3, #984
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #1024
	movw r3, #984
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1064
	movw r2, #304
	movw r3, #1064
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #344
	movw r3, #1144
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #1024
	movw r3, #1064
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1064
	movw r2, #984
	movw r3, #1064
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1064
	movw r2, #304
	movw r3, #1064
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1144
	movw r3, #1064
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #1024
	movw r3, #1144
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #904
	movw r2, #904
	movw r3, #984
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #1184
	movw r3, #1144
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #1104
	movw r3, #864
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #864
	movw r2, #864
	movw r3, #984
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #1104
	movw r3, #1024
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #944
	movw r2, #1184
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #944
	movw r2, #944
	movw r3, #984
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #624
	movw r2, #864
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #944
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #904
	movw r3, #984
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #944
	movw r3, #184
	bl {vg_brainpoolp320r1_add_mod_p_umaal}
	mov lr, r10
	b 21f
20:
	mov r10, lr
	mov r0, r12
	movw r1, #984
	movw r2, #1104
	movw r3, #1104
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1024
	movw r2, #984
	movw r3, #1104
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1064
	movw r2, #1064
	movw r3, #984
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #624
	movw r2, #1184
	movw r3, #1184
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #624
	movw r2, #624
	movw r3, #1024
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #624
	movw r2, #624
	movw r3, #1064
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #624
	movw r2, #624
	movw r3, #1064
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #1064
	movw r3, #624
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #1184
	movw r3, #664
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #1144
	movw r2, #1144
	movw r3, #1024
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #664
	movw r2, #664
	movw r3, #1144
	bl {vg_brainpoolp320r1_sub_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #824
	movw r3, #944
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
	mov r10, lr
	mov r0, r12
	movw r1, #704
	movw r2, #704
	movw r3, #1104
	bl {vg_brainpoolp320r1_mul_mod_p_umaal}
	mov lr, r10
21:
	bx lr
	.p2align 6
