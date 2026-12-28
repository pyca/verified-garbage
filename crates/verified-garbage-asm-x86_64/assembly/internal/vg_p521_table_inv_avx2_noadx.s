// The functions of `src/internal/vg_p521_table_inv_avx2_noadx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table_inv_avx2_noadx:
	mov esi, 1704
	mov edx, 2152
	mov ecx, 1920
	call {vg_p521_mul_mod_p}
	mov eax, 1704
	mov ecx, 1704
	call {vg_p521_double_mod_p}
	ret
	.p2align 6
