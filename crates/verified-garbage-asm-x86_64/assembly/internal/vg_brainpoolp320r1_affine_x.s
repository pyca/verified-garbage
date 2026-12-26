// The functions of `src/internal/vg_brainpoolp320r1_affine_x.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_brainpoolp320r1_affine_x:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r8, 624
	mov r9, 1224
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1424], r13
	mov QWORD PTR [rdi+1432], r14
	mov QWORD PTR [rdi+1440], r8
	mov QWORD PTR [rdi+1448], r9
	mov QWORD PTR [rdi+1456], r10
	mov r8, 1424
	mov r9, 224
	call {vg_brainpoolp320r1_mul_p}
	mov QWORD PTR [rdi+1464], r13
	mov QWORD PTR [rdi+1472], r14
	mov QWORD PTR [rdi+1480], r8
	mov QWORD PTR [rdi+1488], r9
	mov QWORD PTR [rdi+1496], r10
	ret
	.cfi_endproc
	.p2align 6
