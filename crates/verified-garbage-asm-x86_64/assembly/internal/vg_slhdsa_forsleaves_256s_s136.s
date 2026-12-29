// The functions of `src/internal/vg_slhdsa_forsleaves_256s_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_forsleaves_256s_s136:
	mov eax, 0
	mov QWORD PTR [rbx+2728], rax
20:
	mov r10, QWORD PTR [rbx+2736]
	add r10, QWORD PTR [rbx+2720]
	add r10, QWORD PTR [rbx+2728]
	mov eax, 100663296
	mov DWORD PTR [rbx+3344], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3348], eax
	mov eax, 0
	mov DWORD PTR [rbx+3352], eax
	mov r11, r10
	add r11, 0
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3356], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [rbx+3360], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [rbx+3368], rax
	mov rax, QWORD PTR [rbx+3184]
	mov QWORD PTR [rbx+3376], rax
	mov rax, QWORD PTR [rbx+3192]
	mov QWORD PTR [rbx+3384], rax
	mov eax, 100663296
	mov DWORD PTR [rbx+3472], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3476], eax
	mov eax, 0
	mov DWORD PTR [rbx+3480], eax
	mov r11, r10
	add r11, 1
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3484], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [rbx+3488], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [rbx+3496], rax
	mov rax, QWORD PTR [rbx+3184]
	mov QWORD PTR [rbx+3504], rax
	mov rax, QWORD PTR [rbx+3192]
	mov QWORD PTR [rbx+3512], rax
	mov eax, 100663296
	mov DWORD PTR [rbx+3600], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3604], eax
	mov eax, 0
	mov DWORD PTR [rbx+3608], eax
	mov r11, r10
	add r11, 2
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3612], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [rbx+3616], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [rbx+3624], rax
	mov rax, QWORD PTR [rbx+3184]
	mov QWORD PTR [rbx+3632], rax
	mov rax, QWORD PTR [rbx+3192]
	mov QWORD PTR [rbx+3640], rax
	mov eax, 100663296
	mov DWORD PTR [rbx+3728], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3732], eax
	mov eax, 0
	mov DWORD PTR [rbx+3736], eax
	mov r11, r10
	add r11, 3
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3740], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [rbx+3744], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [rbx+3752], rax
	mov rax, QWORD PTR [rbx+3184]
	mov QWORD PTR [rbx+3760], rax
	mov rax, QWORD PTR [rbx+3192]
	mov QWORD PTR [rbx+3768], rax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 96
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rsi, QWORD PTR [rbx+2712]
	mov rdx, QWORD PTR [rbx+2720]
	add rdx, QWORD PTR [rbx+2728]
	mov rax, rdx
	add rax, 0
	xor rax, r13
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rbx+3360]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+3368]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rbx+3376]
	and rax, rdi
	xor rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rbx+3384]
	and rax, rdi
	xor rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rsi+24], rax
	mov rax, rdx
	add rax, 1
	xor rax, r13
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rbx+3488]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+3496]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rbx+3504]
	and rax, rdi
	xor rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rbx+3512]
	and rax, rdi
	xor rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rsi+24], rax
	mov rax, rdx
	add rax, 2
	xor rax, r13
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rbx+3616]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+3624]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rbx+3632]
	and rax, rdi
	xor rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rbx+3640]
	and rax, rdi
	xor rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rsi+24], rax
	mov rax, rdx
	add rax, 3
	xor rax, r13
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rbx+3744]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+3752]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov rax, QWORD PTR [rbx+3760]
	and rax, rdi
	xor rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rsi+16], rax
	mov rax, QWORD PTR [rbx+3768]
	and rax, rdi
	xor rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rsi+24], rax
	mov eax, 50331648
	mov DWORD PTR [rbx+3344], eax
	mov eax, 50331648
	mov DWORD PTR [rbx+3472], eax
	mov eax, 50331648
	mov DWORD PTR [rbx+3600], eax
	mov eax, 50331648
	mov DWORD PTR [rbx+3728], eax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 96
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rbx+2728]
	shl rdx, 5
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3360]
	mov QWORD PTR [rdx+12640], rax
	mov rax, QWORD PTR [rbx+3368]
	mov QWORD PTR [rdx+12648], rax
	mov rax, QWORD PTR [rbx+3376]
	mov QWORD PTR [rdx+12656], rax
	mov rax, QWORD PTR [rbx+3384]
	mov QWORD PTR [rdx+12664], rax
	mov rax, QWORD PTR [rbx+3488]
	mov QWORD PTR [rdx+12672], rax
	mov rax, QWORD PTR [rbx+3496]
	mov QWORD PTR [rdx+12680], rax
	mov rax, QWORD PTR [rbx+3504]
	mov QWORD PTR [rdx+12688], rax
	mov rax, QWORD PTR [rbx+3512]
	mov QWORD PTR [rdx+12696], rax
	mov rax, QWORD PTR [rbx+3616]
	mov QWORD PTR [rdx+12704], rax
	mov rax, QWORD PTR [rbx+3624]
	mov QWORD PTR [rdx+12712], rax
	mov rax, QWORD PTR [rbx+3632]
	mov QWORD PTR [rdx+12720], rax
	mov rax, QWORD PTR [rbx+3640]
	mov QWORD PTR [rdx+12728], rax
	mov rax, QWORD PTR [rbx+3744]
	mov QWORD PTR [rdx+12736], rax
	mov rax, QWORD PTR [rbx+3752]
	mov QWORD PTR [rdx+12744], rax
	mov rax, QWORD PTR [rbx+3760]
	mov QWORD PTR [rdx+12752], rax
	mov rax, QWORD PTR [rbx+3768]
	mov QWORD PTR [rdx+12760], rax
	mov rax, QWORD PTR [rbx+2728]
	add rax, 4
	mov QWORD PTR [rbx+2728], rax
	cmp rax, 512
	jb 20b
	ret
	.p2align 6
