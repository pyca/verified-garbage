// The functions of `src/internal/vg_slhdsa_forspk_256s_s104.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_forspk_256s_s104:
	mov QWORD PTR [rdi+2656], rbx
	mov QWORD PTR [rdi+2664], r12
	mov QWORD PTR [rdi+2672], r13
	mov QWORD PTR [rdi+2680], r14
	mov QWORD PTR [rdi+2688], r15
	mov rbx, rdi
	mov r14, rsi
	mov r12, rdx
	mov r15, rdi
	add r15, 30496
	mov esi, 0
	mov r8d, 0
20:
	mov rdx, rsi
	shr rdx, 3
	movzx eax, BYTE PTR [rbx+rdx*1+30304]
	shl rax, 16
	movzx ecx, BYTE PTR [rbx+rdx*1+30305]
	shl rcx, 8
	or rax, rcx
	movzx ecx, BYTE PTR [rbx+rdx*1+30306]
	or rax, rcx
	mov rcx, rsi
	and rcx, 7
	xor rcx, 7
	add rcx, 3
	shr rax, cl
	and rax, 16383
	mov QWORD PTR [rbx+r8*8+31328], rax
	add rsi, 14
	add r8, 1
	cmp r8, 22
	jne 20b
	mov eax, 0
	mov QWORD PTR [rbx+2704], rax
	mov QWORD PTR [rbx+2736], rax
	mov QWORD PTR [rbx+2712], r14
21:
	mov r8, QWORD PTR [rbx+2704]
	mov rdi, rbx
22:
	mov r11, QWORD PTR [rbx+r8*8+31328]
	mov rax, r8
	shl rax, 14
	add r11, rax
	imul rsi, r8, 480
	add rsi, r14
	mov eax, 50331648
	mov DWORD PTR [rdi+3344], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rdi+3348], eax
	mov eax, 0
	mov DWORD PTR [rdi+3352], eax
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rdi+3356], eax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3360], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3368], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3376], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3384], rax
	cmp r8, 21
	adc r8, 0
	add rdi, 128
	mov rax, rdi
	sub rax, rbx
	cmp rax, 512
	jne 22b
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 96
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+104]
	mov eax, 0
	mov QWORD PTR [rbx+2712], rax
23:
	mov r8, QWORD PTR [rbx+2704]
	mov rdi, rbx
24:
	mov r11, QWORD PTR [rbx+r8*8+31328]
	mov rax, r8
	shl rax, 14
	add r11, rax
	imul rsi, r8, 480
	add rsi, r14
	mov rcx, QWORD PTR [rbx+2712]
	mov rax, r11
	shr rax, cl
	mov rdx, QWORD PTR [rbx+2712]
	shl rdx, 5
	add rsi, rdx
	add rsi, 32
	and rax, 1
	je 25f
	mov rax, QWORD PTR [rdi+3360]
	mov QWORD PTR [rdi+3392], rax
	mov rax, QWORD PTR [rdi+3368]
	mov QWORD PTR [rdi+3400], rax
	mov rax, QWORD PTR [rdi+3376]
	mov QWORD PTR [rdi+3408], rax
	mov rax, QWORD PTR [rdi+3384]
	mov QWORD PTR [rdi+3416], rax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3360], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3368], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3376], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3384], rax
	jmp 26f
25:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi+3392], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rdi+3400], rax
	mov rax, QWORD PTR [rsi+16]
	mov QWORD PTR [rdi+3408], rax
	mov rax, QWORD PTR [rsi+24]
	mov QWORD PTR [rdi+3416], rax
26:
	mov r10, QWORD PTR [rbx+2712]
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rdi+3352], eax
	mov rcx, r10
	shr r11, cl
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rdi+3356], eax
	cmp r8, 21
	adc r8, 0
	add rdi, 128
	mov rax, rdi
	sub rax, rbx
	cmp rax, 512
	jne 24b
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 128
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+104]
	mov rax, QWORD PTR [rbx+2712]
	add rax, 1
	mov QWORD PTR [rbx+2712], rax
	cmp rax, 14
	jne 23b
	mov r8, QWORD PTR [rbx+2704]
	mov rdi, rbx
27:
	imul rdx, r8, 32
	add rdx, rbx
	mov rax, QWORD PTR [rdi+3360]
	mov QWORD PTR [rdx+3872], rax
	mov rax, QWORD PTR [rdi+3368]
	mov QWORD PTR [rdx+3880], rax
	mov rax, QWORD PTR [rdi+3376]
	mov QWORD PTR [rdx+3888], rax
	mov rax, QWORD PTR [rdi+3384]
	mov QWORD PTR [rdx+3896], rax
	cmp r8, 21
	adc r8, 0
	add rdi, 128
	mov rax, rdi
	sub rax, rbx
	cmp rax, 512
	jne 27b
	mov rax, QWORD PTR [rbx+2704]
	add rax, 4
	mov QWORD PTR [rbx+2704], rax
	cmp rax, 22
	jb 21b
	mov eax, 67108864
	mov DWORD PTR [rbx+3856], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3860], eax
	mov eax, 0
	mov DWORD PTR [rbx+3864], eax
	mov eax, 0
	mov DWORD PTR [rbx+3868], eax
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 768
	mov rcx, rdi
	add rcx, 64
	mov r8, rbx
	call QWORD PTR [rsp+104]
	mov rax, QWORD PTR [rbx+3872]
	mov QWORD PTR [r15], rax
	mov rax, QWORD PTR [rbx+3880]
	mov QWORD PTR [r15+8], rax
	mov rax, QWORD PTR [rbx+3888]
	mov QWORD PTR [r15+16], rax
	mov rax, QWORD PTR [rbx+3896]
	mov QWORD PTR [r15+24], rax
	mov r15, QWORD PTR [rbx+2688]
	mov r14, QWORD PTR [rbx+2680]
	mov r13, QWORD PTR [rbx+2672]
	mov r12, QWORD PTR [rbx+2664]
	mov rbx, QWORD PTR [rbx+2656]
	ret
	.p2align 6
