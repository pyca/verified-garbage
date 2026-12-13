// The functions of `src/internal/vg_dsa_load_48_32_11624_l14848.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_load_48_32_11624_l14848:
	mov r12, r0
	movw r11, #14848
	add r11, r12, r11
	movw r8, #28
	add r8, r11, r8
	movw r10, #11624
	add r10, r12, r10
	movw r9, #11656
	add r9, r12, r9
20:
	ldr r4, [r8, #0]
	rev r4, r4
	str r4, [r10, #0]
	sub r8, r8, #4
	add r10, r10, #4
	cmp r10, r9
	bne 20b
	movw r9, #352
	add r9, r10, r9
	mov r4, #0
21:
	str r4, [r10, #0]
	add r10, r10, #4
	cmp r10, r9
	bne 21b
	bx lr
	.p2align 6
