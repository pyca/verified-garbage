// The functions of `src/internal/vg_p521_limbs_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_limbs_avx2:
	.cfi_startproc
	movq rsi, xmm10
	mov r10, rdi
	add r10, 2440
	mov rcx, rdi
	mov rdx, rdi
	mov r8d, 4
20:
	mov rax, QWORD PTR [rcx+1704]
	shl rax, 6
	shr rax, 6
	mov QWORD PTR [rdx+3328], rax
	mov rax, QWORD PTR [rcx+1711]
	shl rax, 4
	shr rax, 6
	mov QWORD PTR [rdx+3360], rax
	mov rax, QWORD PTR [rcx+1718]
	shl rax, 2
	shr rax, 6
	mov QWORD PTR [rdx+3392], rax
	mov rax, QWORD PTR [rcx+1725]
	shr rax, 6
	mov QWORD PTR [rdx+3424], rax
	mov rax, QWORD PTR [rcx+1733]
	shl rax, 6
	shr rax, 6
	mov QWORD PTR [rdx+3456], rax
	mov rax, QWORD PTR [rcx+1740]
	shl rax, 4
	shr rax, 6
	mov QWORD PTR [rdx+3488], rax
	mov rax, QWORD PTR [rcx+1747]
	shl rax, 2
	shr rax, 6
	mov QWORD PTR [rdx+3520], rax
	mov rax, QWORD PTR [rcx+1754]
	shr rax, 6
	mov QWORD PTR [rdx+3552], rax
	mov rax, QWORD PTR [rcx+1762]
	shl rax, 6
	shr rax, 6
	mov QWORD PTR [rdx+3584], rax
	add rcx, 72
	add rdx, 8
	sub r8, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
