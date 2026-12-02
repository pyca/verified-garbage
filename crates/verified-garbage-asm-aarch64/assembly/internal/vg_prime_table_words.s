// The functions of `src/internal/vg_prime_table_words.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_prime_table_words:
	and x6, x3, x7
	lsr x3, x3, #4
	add x6, x6, x8
	mul x6, x6, x10
	lsr x13, x6, #48
	mul x13, x13, x8
	add x6, x5, x6
	str x6, [x2, #0]
	add x5, x5, x13
	and x6, x3, x7
	lsr x3, x3, #4
	add x6, x6, x8
	mul x6, x6, x10
	lsr x13, x6, #48
	mul x13, x13, x8
	add x6, x5, x6
	str x6, [x2, #8]
	add x5, x5, x13
	and x6, x3, x7
	lsr x3, x3, #4
	add x6, x6, x8
	mul x6, x6, x10
	lsr x13, x6, #48
	mul x13, x13, x8
	add x6, x5, x6
	str x6, [x2, #16]
	add x5, x5, x13
	and x6, x3, x7
	lsr x3, x3, #4
	add x6, x6, x8
	mul x6, x6, x10
	lsr x13, x6, #48
	mul x13, x13, x8
	add x6, x5, x6
	str x6, [x2, #24]
	add x5, x5, x13
	add x2, x2, #32
	ret
	.p2align 6
