// The functions of `src/internal/vg_brainpoolp512r1_affine_x.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp512r1_affine_x:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r12, 960
	mov r13, 1920
	mov r14, 2240
	call {vg_brainpoolp512r1_mul_p}
	mov r12, 2240
	mov r13, 320
	mov r14, 2304
	call {vg_brainpoolp512r1_mul_p}
	ret
	.cfi_endproc
	.p2align 6
