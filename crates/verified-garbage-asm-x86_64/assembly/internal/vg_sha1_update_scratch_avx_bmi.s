// The functions of `src/internal/vg_sha1_update_scratch_avx_bmi.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha1_update_scratch_avx_bmi:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	mov QWORD PTR [r8+112], rbx
	mov QWORD PTR [r8+120], rbp
	mov QWORD PTR [r8+128], r12
	mov QWORD PTR [r8+136], r13
	mov QWORD PTR [r8+144], r14
	mov QWORD PTR [r8+152], r15
	mov rbx, rdi
	mov r15, r8
	mov rbp, rdx
	mov r12, rcx
	mov r13, rsi
	and r13, 63
20:
	test r13, r13
	je 21f
	mov eax, 64
	sub rax, r13
	cmp r12, rax
	jb 23f
	jmp 24f
23:
	mov rax, r12
24:
	sub r12, rax
	cmp rax, 8
	jb 25f
26:
	mov r9, QWORD PTR [rbp]
	mov r10d, 56
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+20], r9
	add rbp, 8
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 26b
25:
	test rax, rax
	je 27f
28:
	movzx r9d, BYTE PTR [rbp]
	mov r10d, 63
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+20], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 28b
27:
	xor r14d, r14d
	cmp r13, 64
	je 29f
	jmp 210f
29:
	mov rsi, rbx
	add rsi, 20
	xor r13d, r13d
	mov r14d, 1
210:
	jmp 22f
21:
	cmp r12, 64
	jae 211f
	mov eax, 64
	sub rax, r13
	cmp r12, rax
	jb 213f
	jmp 214f
213:
	mov rax, r12
214:
	sub r12, rax
	cmp rax, 8
	jb 215f
216:
	mov r9, QWORD PTR [rbp]
	mov r10d, 56
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+20], r9
	add rbp, 8
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 216b
215:
	test rax, rax
	je 217f
218:
	movzx r9d, BYTE PTR [rbp]
	mov r10d, 63
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+20], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 218b
217:
	xor r14d, r14d
	cmp r13, 64
	je 219f
	jmp 220f
219:
	mov rsi, rbx
	add rsi, 20
	xor r13d, r13d
	mov r14d, 1
220:
	jmp 212f
211:
	mov rsi, rbp
	mov rax, r12
	and rax, 63
	mov r14, r12
	sub r14, rax
	add rbp, r14
	mov r12, rax
	shr r14, 6
212:
22:
	test r14, r14
	jne 221f
	jmp 222f
221:
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha1_compress_avx_bmi}
	mov rbx, rdi
	mov r15, rcx
222:
	test r14, r14
	jne 20b
	mov rbx, QWORD PTR [r15+112]
	mov rbp, QWORD PTR [r15+120]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	ret
	.cfi_endproc
	.p2align 6
