// The functions of `src/internal/vg_ec192_select_on_curve.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ec192_select_on_curve:
	mov r12, r0
	ldr r5, [r12, #1048]
	ldr r4, [r12, #1052]
	orr r5, r5, r4
	ldr r4, [r12, #1056]
	orr r5, r5, r4
	ldr r4, [r12, #1060]
	orr r5, r5, r4
	ldr r4, [r12, #1064]
	orr r5, r5, r4
	ldr r4, [r12, #1068]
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
	ldr r4, [r12, #1120]
	and r4, r4, r5
	str r4, [r12, #1120]
	ldr r10, [r12, #1120]
	ldr r4, [r12, #256]
	ldr r5, [r12, #880]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #976]
	ldr r4, [r12, #260]
	ldr r5, [r12, #884]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #980]
	ldr r4, [r12, #264]
	ldr r5, [r12, #888]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #984]
	ldr r4, [r12, #268]
	ldr r5, [r12, #892]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #988]
	ldr r4, [r12, #272]
	ldr r5, [r12, #896]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #992]
	ldr r4, [r12, #276]
	ldr r5, [r12, #900]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #996]
	ldr r4, [r12, #280]
	ldr r5, [r12, #904]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1096]
	ldr r4, [r12, #284]
	ldr r5, [r12, #908]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1100]
	ldr r4, [r12, #288]
	ldr r5, [r12, #912]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1104]
	ldr r4, [r12, #292]
	ldr r5, [r12, #916]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1108]
	ldr r4, [r12, #296]
	ldr r5, [r12, #920]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1112]
	ldr r4, [r12, #300]
	ldr r5, [r12, #924]
	eor r5, r5, r4
	and r5, r5, r10
	eor r4, r4, r5
	str r4, [r12, #1116]
	bx lr
	.p2align 6
