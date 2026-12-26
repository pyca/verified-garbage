// The functions of `src/internal/vg_sha512_state_digest.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha512_state_digest:
	.cfi_startproc
	.cfi_undefined rbx
	mov r8, rbx
	mov rbx, rdi
	mov r11, rsi
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [r11], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [r11+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [r11+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [r11+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [r11+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [r11+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [r11+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [r11+56], rax
	mov rbx, r8
	ret
	.cfi_endproc
	.p2align 6
