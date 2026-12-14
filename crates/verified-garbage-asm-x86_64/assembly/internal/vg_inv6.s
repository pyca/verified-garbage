// The functions of `src/internal/vg_inv6.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv6:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	movq xmm0, rbx
	movq xmm1, rbp
	movq xmm2, r12
	movq xmm3, r13
	movq xmm4, r14
	movq xmm5, r15
	mov r15, QWORD PTR [rdi+4048]
	mov ebx, 1
	mov r14d, 15
	mov rax, QWORD PTR [rdi+880]
	mov QWORD PTR [rdi+3400], rax
	mov rax, QWORD PTR [rdi+888]
	mov QWORD PTR [rdi+3408], rax
	mov rax, QWORD PTR [rdi+896]
	mov QWORD PTR [rdi+3416], rax
	mov rax, QWORD PTR [rdi+904]
	mov QWORD PTR [rdi+3424], rax
	mov rax, QWORD PTR [rdi+912]
	mov QWORD PTR [rdi+3432], rax
	mov rax, QWORD PTR [rdi+920]
	mov QWORD PTR [rdi+3440], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+3448], r8
	mov rax, QWORD PTR [rdi+928]
	mov QWORD PTR [rdi+3456], rax
	mov rax, QWORD PTR [rdi+936]
	mov QWORD PTR [rdi+3464], rax
	mov rax, QWORD PTR [rdi+944]
	mov QWORD PTR [rdi+3472], rax
	mov rax, QWORD PTR [rdi+952]
	mov QWORD PTR [rdi+3480], rax
	mov rax, QWORD PTR [rdi+960]
	mov QWORD PTR [rdi+3488], rax
	mov rax, QWORD PTR [rdi+968]
	mov QWORD PTR [rdi+3496], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+3504], r8
	xor r8d, r8d
	mov QWORD PTR [rdi+3512], r8
	mov QWORD PTR [rdi+3520], r8
	mov QWORD PTR [rdi+3528], r8
	mov QWORD PTR [rdi+3536], r8
	mov QWORD PTR [rdi+3544], r8
	mov QWORD PTR [rdi+3552], r8
	mov QWORD PTR [rdi+3560], r8
	mov rax, QWORD PTR [rdi+1504]
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+1512]
	mov QWORD PTR [rdi+3576], rax
	mov rax, QWORD PTR [rdi+1520]
	mov QWORD PTR [rdi+3584], rax
	mov rax, QWORD PTR [rdi+1528]
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+1536]
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+1544]
	mov QWORD PTR [rdi+3608], rax
	xor r8d, r8d
	mov QWORD PTR [rdi+3616], r8
20:
	mov rax, QWORD PTR [rdi+3400]
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3456]
	mov QWORD PTR [rdi+3744], rax
	xor rbx, -1
	mov r8, QWORD PTR [rdi+3736]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3744]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 63
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 62
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 61
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 60
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 59
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 58
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 57
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 56
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 55
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 54
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 53
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 52
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 51
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 50
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+3736]
	mul r8
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rcx
	add rax, QWORD PTR [rdi+3752]
	shr rax, 15
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3736]
	mul r13
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rbp
	add rax, QWORD PTR [rdi+3736]
	shr rax, 15
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3736], rax
	mov r9, r8
	mov r10, rcx
	mov r11, r13
	mov r12, rbp
	mov r8, QWORD PTR [rdi+3736]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3744]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 63
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 62
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 61
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 60
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 59
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 58
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 57
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 56
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 55
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 54
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 53
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 52
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 51
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 50
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+3736]
	mul r8
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rcx
	add rax, QWORD PTR [rdi+3752]
	shr rax, 15
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3736]
	mul r13
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rbp
	add rax, QWORD PTR [rdi+3736]
	shr rax, 15
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3736], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3752]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3752]
	mov r12, rax
	mov r8, QWORD PTR [rdi+3736]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3744]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 63
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 62
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 61
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 60
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 59
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 58
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 57
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 56
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 55
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 54
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 53
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 52
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 51
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 50
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 49
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, QWORD PTR [rdi+3736]
	mul r8
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rcx
	add rax, QWORD PTR [rdi+3752]
	shr rax, 15
	mov QWORD PTR [rdi+3752], rax
	mov rax, QWORD PTR [rdi+3736]
	mul r13
	mov QWORD PTR [rdi+3736], rax
	mov rax, QWORD PTR [rdi+3744]
	mul rbp
	add rax, QWORD PTR [rdi+3736]
	shr rax, 15
	mov QWORD PTR [rdi+3744], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3736], rax
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3752]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3752]
	mov r12, rax
	mov r8, QWORD PTR [rdi+3736]
	and r8, 32767
	movabs rax, 2147483648
	add r8, rax
	mov r13, QWORD PTR [rdi+3744]
	and r13, 32767
	movabs rax, 140737488355328
	add r13, rax
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 63
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 62
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 61
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 60
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 59
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 58
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 57
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 56
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 55
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 54
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 53
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 52
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov rax, r13
	add rax, r8
	mov rdx, r13
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, r13
	shl rbp, 51
	cmove rax, r13
	add rbp, rbx
	cmovb rax, rdx
	cmovb r8, r13
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	mov r13, rax
	add r13, r8
	mov rdx, rax
	sub rdx, r8
	mov rcx, -2
	sub rcx, rbx
	mov rbp, rax
	shl rbp, 50
	cmove r13, rax
	add rbp, rbx
	cmovb r13, rdx
	cmovb r8, rax
	cmovb rbx, rcx
	add r8, r8
	sub rbx, 2
	movabs rcx, 2305878194659524608
	add r8, rcx
	add r13, rcx
	mov rcx, r8
	shr rcx, 47
	sub rcx, 16384
	shl r8, 17
	shr r8, 48
	sub r8, 16384
	mov rbp, r13
	shr rbp, 47
	sub rbp, 16384
	shl r13, 17
	shr r13, 48
	sub r13, 16384
	mov rax, r13
	mul r9
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r9
	mov r9, rax
	mov rax, rcx
	mul r11
	add r9, rax
	mov rax, rbp
	mul r11
	add rax, QWORD PTR [rdi+3752]
	mov r11, rax
	mov rax, r13
	mul r10
	mov QWORD PTR [rdi+3752], rax
	mov rax, r8
	mul r10
	mov r10, rax
	mov rax, rcx
	mul r12
	add r10, rax
	mov rax, rbp
	mul r12
	add rax, QWORD PTR [rdi+3752]
	mov r12, rax
	xor rbx, -1
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3800], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rbp, r10
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3800]
	mov rax, rbp
	and rax, QWORD PTR [rdi+3808]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3400]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3456]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3408]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3464]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3416]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3472]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3424]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3480]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3432]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3488]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3440]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3496]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3448]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3504]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3784], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3736]
	mov r8, QWORD PTR [rdi+3744]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3744]
	mov r8, QWORD PTR [rdi+3752]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+3752]
	mov r8, QWORD PTR [rdi+3760]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+3760]
	mov r8, QWORD PTR [rdi+3768]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3648], rax
	mov rax, QWORD PTR [rdi+3768]
	mov r8, QWORD PTR [rdi+3776]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3656], rax
	mov rax, QWORD PTR [rdi+3776]
	mov r8, QWORD PTR [rdi+3784]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3664], rax
	mov rdx, QWORD PTR [rdi+3784]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3672], rax
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3800], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rbp, r12
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3800]
	mov rax, rbp
	and rax, QWORD PTR [rdi+3808]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3400]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3456]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3408]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3464]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3416]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3472]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3424]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3480]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3432]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3488]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3440]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3496]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3448]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3504]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3784], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3736]
	mov r8, QWORD PTR [rdi+3744]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3680], rax
	mov rax, QWORD PTR [rdi+3744]
	mov r8, QWORD PTR [rdi+3752]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3688], rax
	mov rax, QWORD PTR [rdi+3752]
	mov r8, QWORD PTR [rdi+3760]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3696], rax
	mov rax, QWORD PTR [rdi+3760]
	mov r8, QWORD PTR [rdi+3768]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3704], rax
	mov rax, QWORD PTR [rdi+3768]
	mov r8, QWORD PTR [rdi+3776]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3712], rax
	mov rax, QWORD PTR [rdi+3776]
	mov r8, QWORD PTR [rdi+3784]
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3720], rax
	mov rdx, QWORD PTR [rdi+3784]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov rax, rdx
	shr rax, 59
	shl r8, 5
	add rax, r8
	mov QWORD PTR [rdi+3728], rax
	mov rax, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+3400], rax
	mov rax, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+3408], rax
	mov rax, QWORD PTR [rdi+3640]
	mov QWORD PTR [rdi+3416], rax
	mov rax, QWORD PTR [rdi+3648]
	mov QWORD PTR [rdi+3424], rax
	mov rax, QWORD PTR [rdi+3656]
	mov QWORD PTR [rdi+3432], rax
	mov rax, QWORD PTR [rdi+3664]
	mov QWORD PTR [rdi+3440], rax
	mov rax, QWORD PTR [rdi+3672]
	mov QWORD PTR [rdi+3448], rax
	mov rax, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3456], rax
	mov rax, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3464], rax
	mov rax, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3472], rax
	mov rax, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3480], rax
	mov rax, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3488], rax
	mov rax, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3496], rax
	mov rax, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3504], rax
	mov rax, r9
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3800], rdx
	mov rcx, r9
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r10
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rbp, r10
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3800]
	mov rax, rbp
	and rax, QWORD PTR [rdi+3808]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3512]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3568]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3520]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3576]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3528]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3584]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3536]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3592]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3544]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3600]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3552]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3608]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3560]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3616]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3784], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3736]
	mul r15
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+3784]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+3792], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+3736]
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, QWORD PTR [rdi+3744]
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, QWORD PTR [rdi+3752]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, QWORD PTR [rdi+3760]
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, QWORD PTR [rdi+3768]
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, QWORD PTR [rdi+3776]
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, QWORD PTR [rdi+3784]
	add r8, rbp
	mov QWORD PTR [rdi+3784], r8
	mov r8, QWORD PTR [rdi+3792]
	adc r8, 0
	mov QWORD PTR [rdi+3792], r8
	mov rax, QWORD PTR [rdi+3744]
	mov QWORD PTR [rdi+3624], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3632], rax
	mov rax, QWORD PTR [rdi+3760]
	mov QWORD PTR [rdi+3640], rax
	mov rax, QWORD PTR [rdi+3768]
	mov QWORD PTR [rdi+3648], rax
	mov rax, QWORD PTR [rdi+3776]
	mov QWORD PTR [rdi+3656], rax
	mov rax, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+3664], rax
	mov rax, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+3672], rax
	mov rax, r11
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3800], rdx
	mov rcx, r11
	xor rcx, rdx
	sub rcx, rdx
	mov rax, r12
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [rdi+3808], rdx
	mov rbp, r12
	xor rbp, rdx
	sub rbp, rdx
	mov r8, rcx
	and r8, QWORD PTR [rdi+3800]
	mov rax, rbp
	and rax, QWORD PTR [rdi+3808]
	add r8, rax
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3512]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3568]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3520]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3576]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3528]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3584]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3536]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3592]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3544]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3600]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3552]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3608]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3560]
	xor rax, QWORD PTR [rdi+3800]
	mul rcx
	add r8, rax
	adc r13, rdx
	mov rax, QWORD PTR [rdi+3616]
	xor rax, QWORD PTR [rdi+3808]
	mul rbp
	add r8, rax
	adc r13, rdx
	mov QWORD PTR [rdi+3784], r8
	mov r8, r13
	xor r13d, r13d
	mov rax, QWORD PTR [rdi+3736]
	mul r15
	mov rcx, rax
	mov rdx, QWORD PTR [rdi+3784]
	mov r8, rdx
	shr r8, 63
	xor eax, eax
	sub rax, r8
	mov r8, rax
	mov QWORD PTR [rdi+3792], r8
	xor ebp, ebp
	mov r8, QWORD PTR [rdi+3736]
	mov rax, QWORD PTR [rdi+880]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3736], r8
	mov r8, QWORD PTR [rdi+3744]
	mov rax, QWORD PTR [rdi+888]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3744], r8
	mov r8, QWORD PTR [rdi+3752]
	mov rax, QWORD PTR [rdi+896]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3752], r8
	mov r8, QWORD PTR [rdi+3760]
	mov rax, QWORD PTR [rdi+904]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3760], r8
	mov r8, QWORD PTR [rdi+3768]
	mov rax, QWORD PTR [rdi+912]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3768], r8
	mov r8, QWORD PTR [rdi+3776]
	mov rax, QWORD PTR [rdi+920]
	mul rcx
	add rax, rbp
	adc rdx, 0
	add r8, rax
	adc rdx, 0
	mov rbp, rdx
	mov QWORD PTR [rdi+3776], r8
	mov r8, QWORD PTR [rdi+3784]
	add r8, rbp
	mov QWORD PTR [rdi+3784], r8
	mov r8, QWORD PTR [rdi+3792]
	adc r8, 0
	mov QWORD PTR [rdi+3792], r8
	mov rax, QWORD PTR [rdi+3744]
	mov QWORD PTR [rdi+3568], rax
	mov rax, QWORD PTR [rdi+3752]
	mov QWORD PTR [rdi+3576], rax
	mov rax, QWORD PTR [rdi+3760]
	mov QWORD PTR [rdi+3584], rax
	mov rax, QWORD PTR [rdi+3768]
	mov QWORD PTR [rdi+3592], rax
	mov rax, QWORD PTR [rdi+3776]
	mov QWORD PTR [rdi+3600], rax
	mov rax, QWORD PTR [rdi+3784]
	mov QWORD PTR [rdi+3608], rax
	mov rax, QWORD PTR [rdi+3792]
	mov QWORD PTR [rdi+3616], rax
	mov rax, QWORD PTR [rdi+3624]
	mov QWORD PTR [rdi+3512], rax
	mov rax, QWORD PTR [rdi+3632]
	mov QWORD PTR [rdi+3520], rax
	mov rax, QWORD PTR [rdi+3640]
	mov QWORD PTR [rdi+3528], rax
	mov rax, QWORD PTR [rdi+3648]
	mov QWORD PTR [rdi+3536], rax
	mov rax, QWORD PTR [rdi+3656]
	mov QWORD PTR [rdi+3544], rax
	mov rax, QWORD PTR [rdi+3664]
	mov QWORD PTR [rdi+3552], rax
	mov rax, QWORD PTR [rdi+3672]
	mov QWORD PTR [rdi+3560], rax
	sub r14, 1
	jne 20b
	xor r8d, r8d
	mov QWORD PTR [rdi+3728], r8
	mov rdx, QWORD PTR [rdi+3560]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+880]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+888]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+896]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+904]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+912]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+920]
	and r8, r13
	mov QWORD PTR [rdi+3720], r8
	mov r8, QWORD PTR [rdi+3512]
	add r8, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3520], r8
	mov r8, QWORD PTR [rdi+3528]
	adc r8, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3528], r8
	mov r8, QWORD PTR [rdi+3536]
	adc r8, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3536], r8
	mov r8, QWORD PTR [rdi+3544]
	adc r8, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3544], r8
	mov r8, QWORD PTR [rdi+3552]
	adc r8, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3552], r8
	mov r8, QWORD PTR [rdi+3560]
	adc r8, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3560], r8
	mov r13, -1
	mov r8, QWORD PTR [rdi+880]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+888]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+896]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+904]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+912]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+920]
	and r8, r13
	mov QWORD PTR [rdi+3720], r8
	mov r8, QWORD PTR [rdi+3512]
	sub r8, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	sbb r8, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3520], r8
	mov r8, QWORD PTR [rdi+3528]
	sbb r8, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3528], r8
	mov r8, QWORD PTR [rdi+3536]
	sbb r8, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3536], r8
	mov r8, QWORD PTR [rdi+3544]
	sbb r8, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3544], r8
	mov r8, QWORD PTR [rdi+3552]
	sbb r8, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3552], r8
	mov r8, QWORD PTR [rdi+3560]
	sbb r8, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3560], r8
	mov rdx, QWORD PTR [rdi+3560]
	mov r13, rdx
	shr r13, 63
	xor eax, eax
	sub rax, r13
	mov r13, rax
	mov r8, QWORD PTR [rdi+880]
	and r8, r13
	mov QWORD PTR [rdi+3680], r8
	mov r8, QWORD PTR [rdi+888]
	and r8, r13
	mov QWORD PTR [rdi+3688], r8
	mov r8, QWORD PTR [rdi+896]
	and r8, r13
	mov QWORD PTR [rdi+3696], r8
	mov r8, QWORD PTR [rdi+904]
	and r8, r13
	mov QWORD PTR [rdi+3704], r8
	mov r8, QWORD PTR [rdi+912]
	and r8, r13
	mov QWORD PTR [rdi+3712], r8
	mov r8, QWORD PTR [rdi+920]
	and r8, r13
	mov QWORD PTR [rdi+3720], r8
	mov r8, QWORD PTR [rdi+3512]
	add r8, QWORD PTR [rdi+3680]
	mov QWORD PTR [rdi+3512], r8
	mov r8, QWORD PTR [rdi+3520]
	adc r8, QWORD PTR [rdi+3688]
	mov QWORD PTR [rdi+3520], r8
	mov r8, QWORD PTR [rdi+3528]
	adc r8, QWORD PTR [rdi+3696]
	mov QWORD PTR [rdi+3528], r8
	mov r8, QWORD PTR [rdi+3536]
	adc r8, QWORD PTR [rdi+3704]
	mov QWORD PTR [rdi+3536], r8
	mov r8, QWORD PTR [rdi+3544]
	adc r8, QWORD PTR [rdi+3712]
	mov QWORD PTR [rdi+3544], r8
	mov r8, QWORD PTR [rdi+3552]
	adc r8, QWORD PTR [rdi+3720]
	mov QWORD PTR [rdi+3552], r8
	mov r8, QWORD PTR [rdi+3560]
	adc r8, QWORD PTR [rdi+3728]
	mov QWORD PTR [rdi+3560], r8
	mov rdx, QWORD PTR [rdi+3448]
	mov rcx, rdx
	shr rcx, 63
	xor eax, eax
	sub rax, rcx
	mov rcx, rax
	mov r8, QWORD PTR [rdi+880]
	sub r8, QWORD PTR [rdi+3512]
	mov QWORD PTR [rdi+1456], r8
	mov r8, QWORD PTR [rdi+888]
	sbb r8, QWORD PTR [rdi+3520]
	mov QWORD PTR [rdi+1464], r8
	mov r8, QWORD PTR [rdi+896]
	sbb r8, QWORD PTR [rdi+3528]
	mov QWORD PTR [rdi+1472], r8
	mov r8, QWORD PTR [rdi+904]
	sbb r8, QWORD PTR [rdi+3536]
	mov QWORD PTR [rdi+1480], r8
	mov r8, QWORD PTR [rdi+912]
	sbb r8, QWORD PTR [rdi+3544]
	mov QWORD PTR [rdi+1488], r8
	mov r8, QWORD PTR [rdi+920]
	sbb r8, QWORD PTR [rdi+3552]
	mov QWORD PTR [rdi+1496], r8
	mov rax, rcx
	mov rdx, QWORD PTR [rdi+1456]
	mov r8, QWORD PTR [rdi+3512]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1456], rdx
	mov rdx, QWORD PTR [rdi+1464]
	mov r8, QWORD PTR [rdi+3520]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1464], rdx
	mov rdx, QWORD PTR [rdi+1472]
	mov r8, QWORD PTR [rdi+3528]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1472], rdx
	mov rdx, QWORD PTR [rdi+1480]
	mov r8, QWORD PTR [rdi+3536]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1480], rdx
	mov rdx, QWORD PTR [rdi+1488]
	mov r8, QWORD PTR [rdi+3544]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1488], rdx
	mov rdx, QWORD PTR [rdi+1496]
	mov r8, QWORD PTR [rdi+3552]
	xor rdx, r8
	and rdx, rax
	xor rdx, r8
	mov QWORD PTR [rdi+1496], rdx
	movq rbx, xmm0
	movq rbp, xmm1
	movq r12, xmm2
	movq r13, xmm3
	movq r14, xmm4
	movq r15, xmm5
	ret
	.cfi_endproc
	.p2align 6
