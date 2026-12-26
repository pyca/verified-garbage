// The functions of `src/internal/vg_ffdh_comb_select.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ffdh_comb_select:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	xor eax, eax
	mov QWORD PTR [rdi+176], rax
20:
	mov rax, QWORD PTR [rdi+176]
	mov rdx, rax
	xor rdx, r13
	cmp rdx, 1
	sbb rdx, rdx
	add rax, 2
	mov r12, QWORD PTR [rdi+48]
	mov rbx, rax
	imul rbx, r12
	shl rbx, 3
	add rbx, QWORD PTR [rdi+136]
	add rbx, 24
	mov rsi, rbx
	mov rbx, QWORD PTR [rdi+104]
	xor r14d, r14d
21:
	mov rax, QWORD PTR [rsi+r14*8]
	and rax, rdx
	or rax, QWORD PTR [rbx+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 21b
	mov rax, QWORD PTR [rdi+176]
	add rax, 1
	mov QWORD PTR [rdi+176], rax
	cmp rax, 32
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
