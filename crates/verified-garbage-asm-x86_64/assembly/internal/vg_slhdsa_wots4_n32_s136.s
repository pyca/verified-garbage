// The functions of `src/internal/vg_slhdsa_wots4_n32_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_wots4_n32_s136:
	mov QWORD PTR [rdi+2400], rbx
	mov QWORD PTR [rdi+2408], r12
	mov QWORD PTR [rdi+2416], r13
	mov QWORD PTR [rdi+2424], r14
	mov QWORD PTR [rdi+2432], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, rcx
	mov QWORD PTR [rbx+2448], rdx
	mov r13d, 0
	mov r11, rbx
	mov r10, rbx
	mov r9, r12
20:
	mov eax, r9d
	bswap eax
	mov DWORD PTR [r11+3348], eax
	mov eax, r9d
	bswap eax
	mov DWORD PTR [r10+3860], eax
	mov eax, 16777216
	mov DWORD PTR [r10+3856], eax
	mov eax, 0
	mov DWORD PTR [r10+3864], eax
	mov eax, 0
	mov DWORD PTR [r10+3868], eax
	add r11, 128
	add r10, 2208
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 20b
21:
	mov r14d, 0
	mov r11, rbx
	mov r9, r12
22:
	mov eax, 83886080
	mov DWORD PTR [r11+3344], eax
	mov eax, r13d
	bswap eax
	mov DWORD PTR [r11+3352], eax
	mov eax, 0
	mov DWORD PTR [r11+3356], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [r11+3360], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [r11+3368], rax
	mov rax, QWORD PTR [rbx+3184]
	mov QWORD PTR [r11+3376], rax
	mov rax, QWORD PTR [rbx+3192]
	mov QWORD PTR [r11+3384], rax
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 22b
23:
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 96
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+136]
	movzx ecx, BYTE PTR [rbx+r13*1+30368]
	mov rdx, r14
	xor rdx, rcx
	mov rsi, r13
	shl rsi, 5
	add rsi, r15
	mov r11, rbx
	mov r9, r12
24:
	mov rax, r9
	xor rax, QWORD PTR [rbx+2448]
	or rax, rdx
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rsi]
	mov rcx, QWORD PTR [r11+3360]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [r11+3368]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rsi+16]
	mov rcx, QWORD PTR [r11+3376]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rsi+24]
	mov rcx, QWORD PTR [r11+3384]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+24], rax
	mov eax, r14d
	bswap eax
	mov DWORD PTR [r11+3356], eax
	mov eax, 0
	mov DWORD PTR [r11+3344], eax
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 24b
	add r14, 1
	cmp r14, 16
	jne 23b
	mov rdx, r13
	shl rdx, 5
	add rdx, rbx
	mov r11, rbx
	mov r9, r12
25:
	mov rax, QWORD PTR [r11+3360]
	mov QWORD PTR [rdx+3872], rax
	mov rax, QWORD PTR [r11+3368]
	mov QWORD PTR [rdx+3880], rax
	mov rax, QWORD PTR [r11+3376]
	mov QWORD PTR [rdx+3888], rax
	mov rax, QWORD PTR [r11+3384]
	mov QWORD PTR [rdx+3896], rax
	add rdx, 2208
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 25b
	add r13, 1
	cmp r13, 67
	jne 21b
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 2208
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rdx, r12
	shl rdx, 5
	add rdx, rbx
	add rdx, 12640
	mov r10, rbx
	mov r9, r12
26:
	mov rax, QWORD PTR [r10+3872]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [r10+3880]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [r10+3888]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [r10+3896]
	mov QWORD PTR [rdx+24], rax
	add rdx, 32
	add r10, 2208
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 26b
	mov r15, QWORD PTR [rbx+2432]
	mov r14, QWORD PTR [rbx+2424]
	mov r13, QWORD PTR [rbx+2416]
	mov r12, QWORD PTR [rbx+2408]
	mov rbx, QWORD PTR [rbx+2400]
	ret
	.p2align 6
