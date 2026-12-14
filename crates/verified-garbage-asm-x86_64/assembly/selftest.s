// The functions of `src/selftest.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_selftest_add:
	.cfi_startproc
	mov rax, rdi
	add rax, rsi
	xor r11d, r11d
	ret
	.cfi_endproc
	.p2align 6
