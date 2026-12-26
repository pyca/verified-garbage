// The functions of `src/internal/vg_mlkem16_sample8_squeeze_g_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_sample8_squeeze_g_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov r11, rdx
	mov r8, rdi
	add r8, 2368
	mov r9, rsi
	add r9, 2368
	mov r10d, 3
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rdi+24], rax
	mov rax, QWORD PTR [r11+8]
	mov QWORD PTR [rdi+56], rax
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [rdi+88], rax
	mov rax, QWORD PTR [r11+24]
	mov QWORD PTR [rdi+120], rax
	mov rax, QWORD PTR [r11+32]
	mov QWORD PTR [rdi+152], rax
	mov rax, QWORD PTR [r11+40]
	mov QWORD PTR [rdi+184], rax
	mov rax, QWORD PTR [r11+48]
	mov QWORD PTR [rdi+216], rax
	mov rax, QWORD PTR [r11+56]
	mov QWORD PTR [rdi+248], rax
	movabs rax, -9223372036854775802
	mov QWORD PTR [rdi+280], rax
	xor eax, eax
	mov QWORD PTR [rdi+312], rax
	xor eax, eax
	mov QWORD PTR [rdi+344], rax
	xor eax, eax
	mov QWORD PTR [rdi+376], rax
	xor eax, eax
	mov QWORD PTR [rdi+408], rax
	xor eax, eax
	mov QWORD PTR [rdi+440], rax
	xor eax, eax
	mov QWORD PTR [rdi+472], rax
	xor eax, eax
	mov QWORD PTR [rdi+504], rax
	xor eax, eax
	mov QWORD PTR [rdi+536], rax
	xor eax, eax
	mov QWORD PTR [rdi+568], rax
	xor eax, eax
	mov QWORD PTR [rdi+600], rax
	xor eax, eax
	mov QWORD PTR [rdi+632], rax
	xor eax, eax
	mov QWORD PTR [rdi+664], rax
	xor eax, eax
	mov QWORD PTR [rdi+696], rax
	xor eax, eax
	mov QWORD PTR [rdi+728], rax
	xor eax, eax
	mov QWORD PTR [rdi+760], rax
	xor eax, eax
	mov QWORD PTR [rdi+792], rax
	call {vg_mlkem16_sample8_step_avx512}
	mov r11, rdi
	add r11, 3912
	sub r10, 1
20:
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rdi+24], rax
	mov rax, QWORD PTR [r11+8]
	mov QWORD PTR [rdi+56], rax
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [rdi+88], rax
	mov rax, QWORD PTR [r11+24]
	mov QWORD PTR [rdi+120], rax
	mov eax, 7941
	sub rax, r10
	mov QWORD PTR [rdi+152], rax
	xor eax, eax
	mov QWORD PTR [rdi+184], rax
	xor eax, eax
	mov QWORD PTR [rdi+216], rax
	xor eax, eax
	mov QWORD PTR [rdi+248], rax
	xor eax, eax
	mov QWORD PTR [rdi+280], rax
	xor eax, eax
	mov QWORD PTR [rdi+312], rax
	xor eax, eax
	mov QWORD PTR [rdi+344], rax
	xor eax, eax
	mov QWORD PTR [rdi+376], rax
	xor eax, eax
	mov QWORD PTR [rdi+408], rax
	xor eax, eax
	mov QWORD PTR [rdi+440], rax
	xor eax, eax
	mov QWORD PTR [rdi+472], rax
	xor eax, eax
	mov QWORD PTR [rdi+504], rax
	movabs rax, -9223372036854775808
	mov QWORD PTR [rdi+536], rax
	xor eax, eax
	mov QWORD PTR [rdi+568], rax
	xor eax, eax
	mov QWORD PTR [rdi+600], rax
	xor eax, eax
	mov QWORD PTR [rdi+632], rax
	xor eax, eax
	mov QWORD PTR [rdi+664], rax
	xor eax, eax
	mov QWORD PTR [rdi+696], rax
	xor eax, eax
	mov QWORD PTR [rdi+728], rax
	xor eax, eax
	mov QWORD PTR [rdi+760], rax
	xor eax, eax
	mov QWORD PTR [rdi+792], rax
	mov rax, QWORD PTR [r11]
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [r11+8]
	mov QWORD PTR [rsi+56], rax
	mov rax, QWORD PTR [r11+16]
	mov QWORD PTR [rsi+88], rax
	mov rax, QWORD PTR [r11+24]
	mov QWORD PTR [rsi+120], rax
	mov eax, 7943
	sub rax, r10
	mov QWORD PTR [rsi+152], rax
	xor eax, eax
	mov QWORD PTR [rsi+184], rax
	xor eax, eax
	mov QWORD PTR [rsi+216], rax
	xor eax, eax
	mov QWORD PTR [rsi+248], rax
	xor eax, eax
	mov QWORD PTR [rsi+280], rax
	xor eax, eax
	mov QWORD PTR [rsi+312], rax
	xor eax, eax
	mov QWORD PTR [rsi+344], rax
	xor eax, eax
	mov QWORD PTR [rsi+376], rax
	xor eax, eax
	mov QWORD PTR [rsi+408], rax
	xor eax, eax
	mov QWORD PTR [rsi+440], rax
	xor eax, eax
	mov QWORD PTR [rsi+472], rax
	xor eax, eax
	mov QWORD PTR [rsi+504], rax
	movabs rax, -9223372036854775808
	mov QWORD PTR [rsi+536], rax
	xor eax, eax
	mov QWORD PTR [rsi+568], rax
	xor eax, eax
	mov QWORD PTR [rsi+600], rax
	xor eax, eax
	mov QWORD PTR [rsi+632], rax
	xor eax, eax
	mov QWORD PTR [rsi+664], rax
	xor eax, eax
	mov QWORD PTR [rsi+696], rax
	xor eax, eax
	mov QWORD PTR [rsi+728], rax
	xor eax, eax
	mov QWORD PTR [rsi+760], rax
	xor eax, eax
	mov QWORD PTR [rsi+792], rax
	call {vg_mlkem16_sample8_step_avx512}
	sub r10, 1
	jne 20b
	ret
	.cfi_endproc
	.p2align 6
