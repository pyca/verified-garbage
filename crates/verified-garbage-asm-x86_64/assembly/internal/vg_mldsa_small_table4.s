// The functions of `src/internal/vg_mldsa_small_table4.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_small_table4:
	.cfi_startproc
	movabs r8, 281470681808895
	movabs r9, 71777214294589695
	movabs r10, 1085102592571150095
	movabs r11, 506381209866536711
	mov ecx, 32
20:
	mov eax, DWORD PTR [rdi]
	add rdi, 4
	mov rdx, rax
	shl rdx, 16
	or rax, rdx
	and rax, r8
	mov rdx, rax
	shl rdx, 8
	or rax, rdx
	and rax, r9
	mov rdx, rax
	shl rdx, 4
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
