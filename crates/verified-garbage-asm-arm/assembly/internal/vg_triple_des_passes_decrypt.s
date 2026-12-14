// The functions of `src/internal/vg_triple_des_passes_decrypt.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_triple_des_passes_decrypt:
	str lr, [r3, #24]
	ldr r0, [r3, #308]
	add r0, r0, #376
	str r0, [r3, #296]
	mov r0, #8
	str r0, [r3, #300]
	mvn r0, #7
	str r0, [r3, #304]
	bl {vg_triple_des_rounds}
	ldr r0, [r3, #308]
	add r0, r0, #128
	str r0, [r3, #296]
	mov r0, #8
	str r0, [r3, #300]
	str r0, [r3, #304]
	bl {vg_triple_des_rounds}
	ldr r0, [r3, #308]
	add r0, r0, #120
	str r0, [r3, #296]
	mov r0, #8
	str r0, [r3, #300]
	mvn r0, #7
	str r0, [r3, #304]
	bl {vg_triple_des_rounds}
	ldr lr, [r3, #24]
	bx lr
	.p2align 6
