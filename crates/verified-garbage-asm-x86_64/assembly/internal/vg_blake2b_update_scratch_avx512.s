// The functions of `src/internal/vg_blake2b_update_scratch_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blake2b_update_scratch_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r8+512], rbx
	mov QWORD PTR [r8+528], r12
	mov QWORD PTR [r8+536], r13
	mov QWORD PTR [r8+544], r14
	mov QWORD PTR [r8+552], r15
	mov rbx, rdi
	mov r15, r8
	mov r11, rdx
	mov r12, rcx
	mov r14, rsi
	mov r13, r14
	sub r13, 1
	and r13, 127
	add r13, 1
	test r14, r14
	je 20f
	jmp 21f
20:
	xor r13d, r13d
21:
	test r12, r12
	je 22f
	test r13, r13
	je 23f
	mov eax, 128
	sub rax, r13
	cmp r12, rax
	jb 24f
	jmp 25f
24:
	mov rax, r12
25:
	sub r12, rax
	add r14, rax
	test rax, rax
	je 26f
	cmp rax, 8
	jb 27f
28:
	mov r9, QWORD PTR [r11]
	mov QWORD PTR [rbx+r13*1+64], r9
	add r11, 8
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	movzx r9d, BYTE PTR [r11]
	mov BYTE PTR [rbx+r13*1+64], r9b
	add r11, 1
	add r13, 1
	sub rax, 1
	jne 210b
29:
26:
	test r12, r12
	je 211f
	mov r13, r11
	mov rdi, rbx
	mov rsi, rbx
	add rsi, 64
	mov edx, 1
	mov rcx, r14
	xor r8d, r8d
	mov r9, r15
	call {vg_blake2b_compress_avx512}
	mov rbx, rdi
	mov r15, r9
	mov r11, r13
	xor r13d, r13d
211:
23:
	test r12, r12
	je 212f
	mov rax, r12
	sub rax, 1
	shr rax, 7
	test rax, rax
	je 213f
	mov r13, r11
	mov rdi, rbx
	mov rsi, r11
	mov rdx, rax
	mov rcx, r14
	add rcx, 128
	xor r8d, r8d
	mov r9, r15
	call {vg_blake2b_compress_avx512}
	mov rbx, rdi
	mov r15, r9
	mov r11, r13
	xor r13d, r13d
	mov rax, r12
	sub rax, 1
	and rax, 127
	add rax, 1
	sub r12, rax
	add r11, r12
	add r14, r12
	mov r12, rax
213:
	mov rax, r12
	add r14, rax
	xor r12d, r12d
	cmp rax, 8
	jb 214f
215:
	mov r9, QWORD PTR [r11]
	mov QWORD PTR [rbx+r13*1+64], r9
	add r11, 8
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 215b
214:
	test rax, rax
	je 216f
217:
	movzx r9d, BYTE PTR [r11]
	mov BYTE PTR [rbx+r13*1+64], r9b
	add r11, 1
	add r13, 1
	sub rax, 1
	jne 217b
216:
212:
22:
	mov rbx, QWORD PTR [r15+512]
	mov r12, QWORD PTR [r15+528]
	mov r13, QWORD PTR [r15+536]
	mov r14, QWORD PTR [r15+544]
	mov r15, QWORD PTR [r15+552]
	ret
	.cfi_endproc
	.p2align 6
