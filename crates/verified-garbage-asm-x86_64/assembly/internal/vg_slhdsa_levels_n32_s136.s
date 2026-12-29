// The functions of `src/internal/vg_slhdsa_levels_n32_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_levels_n32_s136:
	mov QWORD PTR [rdi+2912], rbx
	mov QWORD PTR [rdi+2920], r12
	mov QWORD PTR [rdi+2928], r13
	mov QWORD PTR [rdi+2936], r14
	mov QWORD PTR [rdi+2944], r15
	mov rbx, rdi
	mov r12, rsi
	mov r15, rdx
	mov r14, rcx
	mov QWORD PTR [rbx+2968], r8
	mov QWORD PTR [rbx+2960], r9
20:
	mov rcx, r14
	mov rax, QWORD PTR [rbx+2960]
	shr rax, cl
	xor rax, 1
	mov QWORD PTR [rbx+2984], rax
	mov r8, QWORD PTR [rbx+2968]
	mov r13d, 0
21:
	mov rax, QWORD PTR [rbx+3000]
	mov rcx, r14
	shr rax, cl
	add rax, r13
	xor rax, QWORD PTR [rbx+2984]
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rdx, r13
	shl rdx, 5
	add rdx, r12
	mov rax, QWORD PTR [rdx]
	and rax, rdi
	xor rax, QWORD PTR [r8]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdx+8]
	and rax, rdi
	xor rax, QWORD PTR [r8+8]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rdx+16]
	and rax, rdi
	xor rax, QWORD PTR [r8+16]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rdx+24]
	and rax, rdi
	xor rax, QWORD PTR [r8+24]
	mov QWORD PTR [r8+24], rax
	add r13, 1
	cmp r13, r15
	jne 21b
	shr r15, 1
	mov r13d, 0
22:
	mov rsi, r13
	shl rsi, 5
	add rsi, rsi
	add rsi, r12
	mov r10, r14
	add r10, 1
	mov rdx, QWORD PTR [rbx+3008]
	mov rcx, r10
	shr rdx, cl
	mov rcx, rdx
	mov r9, r13
	mov r11, rbx
23:
	mov rdx, QWORD PTR [rbx+3016]
	mov eax, edx
	bswap eax
	mov DWORD PTR [r11+3344], eax
	mov rdx, QWORD PTR [rbx+3024]
	mov eax, edx
	bswap eax
	mov DWORD PTR [r11+3348], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [r11+3352], eax
	mov rdx, rcx
	add rdx, r9
	mov eax, edx
	bswap eax
	mov DWORD PTR [r11+3356], eax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [r11+3360], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [r11+3368], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [r11+3376], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [r11+3384], rax
	mov rax, QWORD PTR [rsi+32]
	mov QWORD PTR [r11+3392], rax
	mov rax, QWORD PTR [rsi+40]
	mov QWORD PTR [r11+3400], rax
	mov rax, QWORD PTR [rsi+48]
	mov QWORD PTR [r11+3408], rax
	mov rax, QWORD PTR [rsi+56]
	mov QWORD PTR [r11+3416], rax
	add rsi, 64
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 23b
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 128
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rdx, r13
	shl rdx, 5
	add rdx, r12
	mov r9, r13
	mov r11, rbx
24:
	mov rax, QWORD PTR [r11+3360]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [r11+3368]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [r11+3376]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [r11+3384]
	mov QWORD PTR [rdx+24], rax
	add rdx, 32
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 24b
	mov r13, r9
	cmp r13, r15
	jb 22b
	mov rax, QWORD PTR [rbx+2968]
	add rax, 32
	mov QWORD PTR [rbx+2968], rax
	add r14, 1
	cmp r15, 1
	jne 20b
	mov r15, QWORD PTR [rbx+2944]
	mov r14, QWORD PTR [rbx+2936]
	mov r13, QWORD PTR [rbx+2928]
	mov r12, QWORD PTR [rbx+2920]
	mov rbx, QWORD PTR [rbx+2912]
	ret
	.p2align 6
