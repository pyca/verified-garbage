// The functions of `src/internal/vg_camellia_ctr_core.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_camellia_ctr_core:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	sub rsp, 3280
	.cfi_def_cfa_offset 3288
	mov r9, rsp
	add r9, 8
	mov r9, r9
	mov QWORD PTR [r9+3208], rbx
	mov QWORD PTR [r9+3216], rbp
	mov QWORD PTR [r9+3224], r12
	mov QWORD PTR [r9+3232], r13
	mov QWORD PTR [r9+3240], r14
	mov QWORD PTR [r9+3248], r15
	mov rax, QWORD PTR [rdx]
	bswap rax
	mov rbx, QWORD PTR [rdx+8]
	bswap rbx
	mov QWORD PTR [r9+3256], rax
	mov QWORD PTR [r9+3264], rbx
	add rbx, r8
	adc rax, 0
	bswap rax
	bswap rbx
	mov QWORD PTR [rdx+8], rbx
	mov QWORD PTR [rdx], rax
	mov rdx, rcx
	mov r8, r8
	movabs r14, 71777214294589695
	mov QWORD PTR [r9+384], r14
	movabs r14, -71777214294589696
	mov QWORD PTR [r9+392], r14
	movabs r14, 72056494526300160
	mov QWORD PTR [r9+400], r14
	mov r14, 16776960
	mov QWORD PTR [r9+408], r14
	movabs r14, 1099494850560
	mov QWORD PTR [r9+416], r14
	cmp rsi, 18
	je 20f
	call {vg_camellia_table_encrypt_24}
	mov rdi, 24
	jmp 21f
20:
	call {vg_camellia_table_encrypt_18}
	mov rdi, 18
21:
	test r8, r8
	je 22f
23:
	mov rax, QWORD PTR [r9+3256]
	mov rbx, QWORD PTR [r9+3264]
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3016], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3024], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3032], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3040], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3048], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3056], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3064], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3072], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3080], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3088], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3096], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3104], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3112], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3120], rcx
	add rbx, 1
	adc rax, 0
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r9+3128], rcx
	mov rcx, rbx
	bswap rcx
	mov QWORD PTR [r9+3136], rcx
	add rbx, 1
	adc rax, 0
	mov QWORD PTR [r9+3256], rax
	mov QWORD PTR [r9+3264], rbx
	mov r12, rdx
	mov r13, r8
	mov r14, rdi
	mov rsi, r9
	mov rdx, 401
	call {vg_camellia_crypt_prepared}
	mov rdx, r12
	mov r8, r13
	mov rdi, r14
	mov rcx, 8
	cmp r8, 8
	jb 24f
	jmp 25f
24:
	mov rcx, r8
25:
	mov rax, r9
	add rax, 3016
	mov rbx, rdx
	mov r10, rcx
26:
	mov rbp, QWORD PTR [rax]
	xor rbp, QWORD PTR [rbx]
	mov QWORD PTR [rbx], rbp
	mov rbp, QWORD PTR [rax+8]
	xor rbp, QWORD PTR [rbx+8]
	mov QWORD PTR [rbx+8], rbp
	add rax, 16
	add rbx, 16
	sub rcx, 1
	jne 26b
	mov rdx, rbx
	sub r8, r10
	jne 23b
22:
	mov rbx, QWORD PTR [r9+3208]
	mov rbp, QWORD PTR [r9+3216]
	mov r12, QWORD PTR [r9+3224]
	mov r13, QWORD PTR [r9+3232]
	mov r14, QWORD PTR [r9+3240]
	mov r15, QWORD PTR [r9+3248]
	add rsp, 3280
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
