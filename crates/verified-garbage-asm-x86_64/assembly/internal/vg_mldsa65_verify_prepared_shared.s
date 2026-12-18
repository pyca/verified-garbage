// The functions of `src/internal/vg_mldsa65_verify_prepared_shared.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa65_verify_prepared_shared:
	.cfi_startproc
	mov r8d, 1
	call {vg_mldsa65_verify_with_cache_shared}
	ret
	.cfi_endproc
	.p2align 6
