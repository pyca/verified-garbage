// The functions of `src/internal/vg_slhdsa_chains_n32_s112.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_chains_n32_s112:
	mov ecx, 0
	mov esi, 0
20:
	mov edx, 0
21:
	movzx eax, BYTE PTR [rbx+rdx*1+30368]
	xor rax, rcx
	sub rax, 1
	shr rax, 63
	mov BYTE PTR [rbx+rsi*1+3040], dl
	add rsi, rax
	add rdx, 1
	cmp rdx, 67
	jne 21b
	add rcx, 1
	cmp rcx, 16
	jne 20b
22:
	mov eax, 15
	mov QWORD PTR [rbx+2592], rax
	mov r8, QWORD PTR [rbx+2576]
	mov rdi, rbx
23:
	movzx r10d, BYTE PTR [rbx+r8*1+3040]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov eax, 0
	mov DWORD PTR [rdi+3344], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rdi+3348], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rdi+3352], eax
	imul rsi, r10, 32
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3360], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3368], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3376], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3384], rax
	mov rax, QWORD PTR [rbx+2592]
	sub rax, r11
	shr rax, 63
	mov edx, 0
	sub rdx, rax
	mov rax, r11
	xor rax, QWORD PTR [rbx+2592]
	and rax, rdx
	xor rax, r11
	mov QWORD PTR [rbx+2592], rax
	cmp r8, 66
	adc r8, 0
	add rdi, 128
	mov rax, rdi
	sub rax, rbx
	cmp rax, 512
	jne 23b
	mov rax, QWORD PTR [rbx+2592]
	mov QWORD PTR [rbx+2584], rax
	cmp rax, 15
	jb 24f
	jmp 25f
24:
26:
	mov r10, QWORD PTR [rbx+2584]
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3740], eax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 96
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+112]
	mov r8, QWORD PTR [rbx+2576]
	mov rdi, rbx
27:
	movzx r10d, BYTE PTR [rbx+r8*1+3040]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov rax, QWORD PTR [rbx+2584]
	cmp rax, r11
	jb 28f
	jmp 29f
28:
	imul rsi, r10, 32
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3360], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3368], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3376], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3384], rax
29:
	cmp r8, 66
	adc r8, 0
	add rdi, 128
	mov rax, rdi
	sub rax, rbx
	cmp rax, 512
	jne 27b
	mov rax, QWORD PTR [rbx+2584]
	add rax, 1
	mov QWORD PTR [rbx+2584], rax
	cmp rax, 15
	jne 26b
25:
	mov r8, QWORD PTR [rbx+2576]
	mov rdi, rbx
210:
	movzx r10d, BYTE PTR [rbx+r8*1+3040]
	imul rdx, r10, 32
	add rdx, rbx
	mov rax, QWORD PTR [rdi+3360]
	mov QWORD PTR [rdx+3872], rax
	mov rax, QWORD PTR [rdi+3368]
	mov QWORD PTR [rdx+3880], rax
	mov rax, QWORD PTR [rdi+3376]
	mov QWORD PTR [rdx+3888], rax
	mov rax, QWORD PTR [rdi+3384]
	mov QWORD PTR [rdx+3896], rax
	cmp r8, 66
	adc r8, 0
	add rdi, 128
	mov rax, rdi
	sub rax, rbx
	cmp rax, 512
	jne 210b
	mov rax, QWORD PTR [rbx+2576]
	add rax, 4
	mov QWORD PTR [rbx+2576], rax
	cmp rax, 67
	jb 22b
	ret
	.p2align 6
