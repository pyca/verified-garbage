// The functions of `src/internal/vg_pbkdf2_hmac_sha1_iterate_avx_bmi.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_pbkdf2_hmac_sha1_iterate_avx_bmi:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r8+112], rbx
	mov QWORD PTR [r8+128], r12
	mov QWORD PTR [r8+136], r13
	mov QWORD PTR [r8+144], r14
	mov QWORD PTR [r8+152], r15
	mov r15, r8
	mov r12, rdi
	mov r13, rcx
	mov r14d, edx
	mov rbx, r8
	add rbx, 160
	mov r11, r8
	add r11, 180
	mov eax, DWORD PTR [rsi]
	mov DWORD PTR [r11], eax
	mov eax, DWORD PTR [rsi+4]
	mov DWORD PTR [r11+4], eax
	mov eax, DWORD PTR [rsi+8]
	mov DWORD PTR [r11+8], eax
	mov eax, DWORD PTR [rsi+12]
	mov DWORD PTR [r11+12], eax
	mov eax, DWORD PTR [rsi+16]
	mov DWORD PTR [r11+16], eax
	mov eax, 128
	mov DWORD PTR [r11+20], eax
	xor eax, eax
	mov DWORD PTR [r11+24], eax
	mov DWORD PTR [r11+28], eax
	mov DWORD PTR [r11+32], eax
	mov DWORD PTR [r11+36], eax
	mov DWORD PTR [r11+40], eax
	mov DWORD PTR [r11+44], eax
	mov DWORD PTR [r11+48], eax
	mov DWORD PTR [r11+52], eax
	mov r12d, 84
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+76], rax
	mov r12, rdi
	test r14, r14
	je 20f
21:
	mov eax, DWORD PTR [r12]
	mov DWORD PTR [rbx], eax
	mov eax, DWORD PTR [r12+4]
	mov DWORD PTR [rbx+4], eax
	mov eax, DWORD PTR [r12+8]
	mov DWORD PTR [rbx+8], eax
	mov eax, DWORD PTR [r12+12]
	mov DWORD PTR [rbx+12], eax
	mov eax, DWORD PTR [r12+16]
	mov DWORD PTR [rbx+16], eax
	mov rsi, r11
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress_avx_bmi}
	mov rbx, rdi
	mov r15, rcx
	mov r11, rbx
	add r11, 20
	mov eax, DWORD PTR [rbx]
	bswap eax
	mov DWORD PTR [r11], eax
	mov eax, DWORD PTR [rbx+4]
	bswap eax
	mov DWORD PTR [r11+4], eax
	mov eax, DWORD PTR [rbx+8]
	bswap eax
	mov DWORD PTR [r11+8], eax
	mov eax, DWORD PTR [rbx+12]
	bswap eax
	mov DWORD PTR [r11+12], eax
	mov eax, DWORD PTR [rbx+16]
	bswap eax
	mov DWORD PTR [r11+16], eax
	mov eax, DWORD PTR [r12+84]
	mov DWORD PTR [rbx], eax
	mov eax, DWORD PTR [r12+88]
	mov DWORD PTR [rbx+4], eax
	mov eax, DWORD PTR [r12+92]
	mov DWORD PTR [rbx+8], eax
	mov eax, DWORD PTR [r12+96]
	mov DWORD PTR [rbx+12], eax
	mov eax, DWORD PTR [r12+100]
	mov DWORD PTR [rbx+16], eax
	mov rsi, r11
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha1_compress_avx_bmi}
	mov rbx, rdi
	mov r15, rcx
	mov r11, rbx
	add r11, 20
	mov eax, DWORD PTR [rbx]
	bswap eax
	mov DWORD PTR [r11], eax
	mov eax, DWORD PTR [rbx+4]
	bswap eax
	mov DWORD PTR [r11+4], eax
	mov eax, DWORD PTR [rbx+8]
	bswap eax
	mov DWORD PTR [r11+8], eax
	mov eax, DWORD PTR [rbx+12]
	bswap eax
	mov DWORD PTR [r11+12], eax
	mov eax, DWORD PTR [rbx+16]
	bswap eax
	mov DWORD PTR [r11+16], eax
	mov eax, DWORD PTR [r11]
	xor eax, DWORD PTR [r13]
	mov DWORD PTR [r13], eax
	mov eax, DWORD PTR [r11+4]
	xor eax, DWORD PTR [r13+4]
	mov DWORD PTR [r13+4], eax
	mov eax, DWORD PTR [r11+8]
	xor eax, DWORD PTR [r13+8]
	mov DWORD PTR [r13+8], eax
	mov eax, DWORD PTR [r11+12]
	xor eax, DWORD PTR [r13+12]
	mov DWORD PTR [r13+12], eax
	mov eax, DWORD PTR [r11+16]
	xor eax, DWORD PTR [r13+16]
	mov DWORD PTR [r13+16], eax
	sub r14, 1
	jne 21b
20:
	mov rbx, QWORD PTR [r15+112]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	ret
	.cfi_endproc
	.p2align 6
