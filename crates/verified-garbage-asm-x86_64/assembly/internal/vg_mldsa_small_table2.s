// The functions of `src/internal/vg_mldsa_small_table2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_small_table2:
	.cfi_startproc
	movabs r8, 17587891081215
	movabs r9, 17733194119839807
	movabs r10, 506381209866536711
	movabs r11, 217020518514230019
	mov ecx, 32
20:
	movzx eax, WORD PTR [rdi]
	movzx edx, BYTE PTR [rdi+2]
	shl rdx, 16
	or rax, rdx
	add rdi, 3
	mov rdx, rax
	shl rdx, 20
	or rax, rdx
	and rax, r8
	mov rdx, rax
	shl rdx, 10
	or rax, rdx
	and rax, r9
	mov rdx, rax
	shl rdx, 5
	or rax, rdx
	and rax, r10
	mov rdx, r10
	sub rdx, rax
	add rax, r11
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+256], rdx
	mov QWORD PTR [rsi+512], rax
	mov QWORD PTR [rsi+768], rdx
	add rsi, 8
	sub rcx, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
