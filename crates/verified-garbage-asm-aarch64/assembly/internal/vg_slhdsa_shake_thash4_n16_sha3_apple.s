// The functions of `src/internal/vg_slhdsa_shake_thash4_n16_sha3_apple.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n16_sha3_apple:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	str x30, [x4, #928]
	bl {vg_slhdsa_shake_thash_start}
20:
	bl {vg_slhdsa_shake_thash_absorb}
	bl {vg_keccak_f1600_x2_sha3_apple}
	add x1, x19, #400
	add x1, x1, #400
	add x0, x19, #400
	bl {vg_keccak_f1600_x2_sha3_apple}
	cbz x27, 20b
	bl {vg_slhdsa_shake_thash_finish_n16}
	ldr x30, [x9, #928]
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
