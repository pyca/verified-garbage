// The functions of `src/internal/vg_p521_limbs_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_limbs_ifma:
	.cfi_startproc
	movq rsi, xmm10
	mov r10, rdi
	add r10, 2440
	mov rcx, rdi
	mov rdx, rdi
	mov r8d, 4
20:
	mov rax, QWORD PTR [rcx+1704]
	shl rax, 16
	shr rax, 16
	mov QWORD PTR [rdx+3328], rax
	mov rax, QWORD PTR [rcx+1710]
	shl rax, 17
	shr rax, 17
	mov QWORD PTR [rdx+3360], rax
	mov rax, QWORD PTR [rcx+1715]
	shl rax, 9
	shr rax, 16
	mov QWORD PTR [rdx+3392], rax
	mov rax, QWORD PTR [rcx+1721]
	shl rax, 10
	shr rax, 17
	mov QWORD PTR [rdx+3424], rax
	mov rax, QWORD PTR [rcx+1727]
	shl rax, 11
	shr rax, 17
	mov QWORD PTR [rdx+3456], rax
	mov rax, QWORD PTR [rcx+1733]
	shl rax, 11
	shr rax, 16
	mov QWORD PTR [rdx+3488], rax
	mov rax, QWORD PTR [rcx+1739]
	shl rax, 12
	shr rax, 17
	mov QWORD PTR [rdx+3520], rax
	mov rax, QWORD PTR [rcx+1745]
	shl rax, 13
	shr rax, 17
	mov QWORD PTR [rdx+3552], rax
	mov rax, QWORD PTR [rcx+1751]
	shl rax, 13
	shr rax, 16
	mov QWORD PTR [rdx+3584], rax
	mov rax, QWORD PTR [rcx+1757]
	shl rax, 14
	shr rax, 17
	mov QWORD PTR [rdx+3616], rax
	mov rax, QWORD PTR [rcx+1763]
	shl rax, 15
	shr rax, 17
	mov QWORD PTR [rdx+3648], rax
	add rcx, 72
	add rdx, 8
	sub r8, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
