// The functions of `src/internal/vg_sm4_ctr32.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm4_ctr32:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	sub rsp, 3208
	.cfi_def_cfa_offset 3216
	mov r8, rsp
	add r8, 8
	mov r9, r8
	mov QWORD PTR [r9+3136], rbx
	mov QWORD PTR [r9+3144], rbp
	mov QWORD PTR [r9+3152], r12
	mov QWORD PTR [r9+3160], r13
	mov QWORD PTR [r9+3168], r14
	mov QWORD PTR [r9+3176], r15
	mov rax, QWORD PTR [rsi]
	bswap rax
	mov rbx, QWORD PTR [rsi+8]
	bswap rbx
	mov QWORD PTR [r9+3184], rax
	mov QWORD PTR [r9+3192], rbx
	mov eax, ebx
	add eax, ecx
	shr rbx, 32
	shl rbx, 32
	add rbx, rax
	mov rax, QWORD PTR [r9+3184]
	bswap rax
	bswap rbx
	mov QWORD PTR [rsi+8], rbx
	mov QWORD PTR [rsi], rax
	mov rdx, rdx
	mov r8, rcx
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+384], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+392], r14
	movabs r14, 281470681808895
	mov QWORD PTR [r9+400], r14
	call {vg_sm4_table_encrypt}
	test r8, r8
	je 20f
21:
	mov rax, QWORD PTR [r9+3184]
	mov rbx, QWORD PTR [r9+3192]
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+768], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+776], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+784], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+792], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+800], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+808], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+816], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+824], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+832], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+840], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+848], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+856], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+864], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+872], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+880], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+888], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+896], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+904], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+912], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+920], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+928], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+936], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+944], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+952], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+960], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+968], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+976], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+984], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+992], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+1000], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+1008], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+1016], rcx
	mov ecx, ebx
	add ecx, 1
	shr rbx, 32
	shl rbx, 32
	add rbx, rcx
	mov QWORD PTR [r9+3184], rax
	mov QWORD PTR [r9+3192], rbx
	mov rdi, r9
	mov rsi, 390
	call {vg_sm4_crypt_prepared}
	mov rcx, 16
	cmp r8, 16
	jb 22f
	jmp 23f
22:
	mov rcx, r8
23:
	mov rax, r9
	add rax, 768
	mov rbx, rdx
	mov r10, rcx
24:
	mov rbp, QWORD PTR [rax]
	xor rbp, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	xor rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 24b
	mov rdx, rbx
	sub r8, r10
	jne 21b
20:
	mov rbx, QWORD PTR [r9+3136]
	mov rbp, QWORD PTR [r9+3144]
	mov r12, QWORD PTR [r9+3152]
	mov r13, QWORD PTR [r9+3160]
	mov r14, QWORD PTR [r9+3168]
	mov r15, QWORD PTR [r9+3176]
	add rsp, 3208
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
