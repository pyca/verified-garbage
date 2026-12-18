// The functions of `src/internal/vg_cast5_mode_prepare.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cast5_mode_prepare:
	.cfi_startproc
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r9+40], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r9+48], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r9+56], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r9+64], rax
	mov rax, QWORD PTR [rdi+32]
	mov QWORD PTR [r9+72], rax
	mov rax, QWORD PTR [rdi+40]
	mov QWORD PTR [r9+80], rax
	mov rax, QWORD PTR [rdi+48]
	mov QWORD PTR [r9+88], rax
	mov rax, QWORD PTR [rdi+56]
	mov QWORD PTR [r9+96], rax
	mov rax, QWORD PTR [rdi+64]
	mov QWORD PTR [r9+104], rax
	mov rax, QWORD PTR [rdi+72]
	mov QWORD PTR [r9+112], rax
	mov rax, QWORD PTR [rdi+80]
	mov QWORD PTR [r9+120], rax
	mov rax, QWORD PTR [rdi+88]
	mov QWORD PTR [r9+128], rax
	mov rax, QWORD PTR [rdi+96]
	mov QWORD PTR [r9+136], rax
	mov rax, QWORD PTR [rdi+104]
	mov QWORD PTR [r9+144], rax
	mov rax, QWORD PTR [rdi+112]
	mov QWORD PTR [r9+152], rax
	mov rax, QWORD PTR [rdi+120]
	mov QWORD PTR [r9+160], rax
	ret
	.cfi_endproc
	.p2align 6
