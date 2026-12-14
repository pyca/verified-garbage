// The functions of `src/internal/vg_mlkem16_sample8_squeeze_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_sample8_squeeze_avx512:
	.cfi_startproc
	mov rcx, rdi
	add rcx, 2368
	mov r8, rcx
	mov r9, rsi
	add r9, 2368
	mov r10d, 3
20:
	call {vg_mlkem16_sample8_step_avx512}
	sub r10, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
