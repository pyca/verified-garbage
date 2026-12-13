// The functions of `src/internal/vg_dsa_zero_20_l14816.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_zero_20_l14816:
	mov r12, r0
	movw r11, #14816
	add r11, r12, r11
	movw r8, #16
	add r8, r11, r8
	movw r10, #512
	add r10, r12, r10
	movw r9, #532
	add r9, r12, r9
20:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 20b
	mov r4, #0
	str r4, [r10, #0]
	mov r3, #0
	movw r10, #512
	add r10, r12, r10
	movw r9, #536
	add r9, r12, r9
21:
	ldr r4, [r10, #0]
	orr r3, r3, r4
	add r10, r10, #4
	cmp r10, r9
	bne 21b
	mov r4, #0
	sub r4, r4, r3
	orr r4, r4, r3
	lsr r4, r4, #31
	mov r2, #0
	sub r2, r2, r4
	mov r4, #0
	sub r4, r4, #1
	eor r2, r2, r4
	ldr r4, [r12, #116]
	and r4, r4, r2
	str r4, [r12, #116]
	bx lr
	.p2align 6
