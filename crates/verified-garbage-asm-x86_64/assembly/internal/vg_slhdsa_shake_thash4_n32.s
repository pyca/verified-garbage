// The functions of `src/internal/vg_slhdsa_shake_thash4_n32.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_thash4_n32:
	mov QWORD PTR [r8+712], rbx
	mov QWORD PTR [r8+720], r12
	mov QWORD PTR [r8+728], r13
	mov QWORD PTR [r8+736], r14
	mov QWORD PTR [r8+744], r15
	mov ebx, 0
	mov r12, rdi
	mov r13, rsi
	mov r14, rdx
	mov rdi, r8
	mov rsi, r8
	add rsi, 200
20:
	mov eax, 0
	mov ecx, 200
21:
	sub rcx, 8
	mov QWORD PTR [rdi+rcx*1], rax
	jne 21b
	mov r15d, 0
	mov ecx, 0
22:
	mov rax, QWORD PTR [r12+r15*1]
	xor rax, QWORD PTR [rdi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], rax
	add r15, 8
	add rcx, 8
	cmp rcx, 136
	jne 23f
	call {vg_keccak_f1600}
	mov ecx, 0
23:
	cmp r15, r14
	jne 22b
	mov eax, 31
	xor rax, QWORD PTR [rdi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], rax
	movabs rax, -9223372036854775808
	xor rax, QWORD PTR [rdi+128]
	mov QWORD PTR [rdi+128], rax
	call {vg_keccak_f1600}
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r12+64], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r12+72], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r12+80], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r12+88], rax
	add r12, r13
	add rbx, 1
	cmp rbx, 4
	jne 20b
	mov rbx, QWORD PTR [rdi+712]
	mov r12, QWORD PTR [rdi+720]
	mov r13, QWORD PTR [rdi+728]
	mov r14, QWORD PTR [rdi+736]
	mov r15, QWORD PTR [rdi+744]
	ret
	.p2align 6
