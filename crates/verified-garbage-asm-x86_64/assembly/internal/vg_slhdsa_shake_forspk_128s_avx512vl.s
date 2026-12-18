// The functions of `src/internal/vg_slhdsa_shake_forspk_128s_avx512vl.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_shake_forspk_128s_avx512vl:
	mov QWORD PTR [rdi+2656], rbx
	mov QWORD PTR [rdi+2664], rbp
	mov QWORD PTR [rdi+2672], r12
	mov QWORD PTR [rdi+2680], r13
	mov QWORD PTR [rdi+2688], r14
	mov QWORD PTR [rdi+2696], r15
	mov rbx, rdi
	mov r14, rsi
	mov r12, rdx
	mov rbp, rdi
	add rbp, 30304
	mov r15, rdi
	add r15, 30496
	mov esi, 0
	mov r8d, 0
20:
	mov rdx, rsi
	shr rdx, 3
	movzx eax, BYTE PTR [rbp+rdx*1]
	shl rax, 16
	movzx ecx, BYTE PTR [rbp+rdx*1+1]
	shl rcx, 8
	or rax, rcx
	movzx ecx, BYTE PTR [rbp+rdx*1+2]
	or rax, rcx
	mov rcx, rsi
	and rcx, 7
	xor rcx, 7
	add rcx, 5
	shr rax, cl
	and rax, 4095
	mov QWORD PTR [rbx+r8*8+31328], rax
	add rsi, 12
	add r8, 1
	cmp r8, 14
	jne 20b
	mov eax, 0
	mov QWORD PTR [rbx+2704], rax
	mov QWORD PTR [rbx+2736], rax
	mov QWORD PTR [rbx+2712], r14
21:
	mov r10, QWORD PTR [rbx+2704]
	add r10, 0
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov eax, 3
	bswap eax
	mov DWORD PTR [rbx+3328], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3332], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3336], eax
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3340], eax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3344], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3352], rax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 1
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov eax, 3
	bswap eax
	mov DWORD PTR [rbx+3456], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3460], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3464], eax
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3468], eax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3472], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3480], rax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 2
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov eax, 3
	bswap eax
	mov DWORD PTR [rbx+3584], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3588], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3592], eax
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3596], eax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3600], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3608], rax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 3
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov eax, 3
	bswap eax
	mov DWORD PTR [rbx+3712], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3716], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3720], eax
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3724], eax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3728], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3736], rax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 64
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call {vg_slhdsa_shake_thash4_n16_avx512vl}
	mov eax, 0
	mov QWORD PTR [rbx+2712], rax
22:
	mov r10, QWORD PTR [rbx+2704]
	add r10, 0
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov rcx, QWORD PTR [rbx+2712]
	mov rax, r11
	shr rax, cl
	mov rdx, QWORD PTR [rbx+2712]
	shl rdx, 4
	add rsi, rdx
	add rsi, 16
	and rax, 1
	je 23f
	mov rax, QWORD PTR [rbx+3344]
	mov QWORD PTR [rbx+3360], rax
	mov rax, QWORD PTR [rbx+3352]
	mov QWORD PTR [rbx+3368], rax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3344], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3352], rax
	jmp 24f
23:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3360], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3368], rax
24:
	mov r10, QWORD PTR [rbx+2712]
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3336], eax
	mov rcx, r10
	shr r11, cl
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3340], eax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 1
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov rcx, QWORD PTR [rbx+2712]
	mov rax, r11
	shr rax, cl
	mov rdx, QWORD PTR [rbx+2712]
	shl rdx, 4
	add rsi, rdx
	add rsi, 16
	and rax, 1
	je 25f
	mov rax, QWORD PTR [rbx+3472]
	mov QWORD PTR [rbx+3488], rax
	mov rax, QWORD PTR [rbx+3480]
	mov QWORD PTR [rbx+3496], rax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3472], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3480], rax
	jmp 26f
25:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3488], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3496], rax
26:
	mov r10, QWORD PTR [rbx+2712]
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3464], eax
	mov rcx, r10
	shr r11, cl
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3468], eax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 2
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov rcx, QWORD PTR [rbx+2712]
	mov rax, r11
	shr rax, cl
	mov rdx, QWORD PTR [rbx+2712]
	shl rdx, 4
	add rsi, rdx
	add rsi, 16
	and rax, 1
	je 27f
	mov rax, QWORD PTR [rbx+3600]
	mov QWORD PTR [rbx+3616], rax
	mov rax, QWORD PTR [rbx+3608]
	mov QWORD PTR [rbx+3624], rax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3600], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3608], rax
	jmp 28f
27:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3616], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3624], rax
28:
	mov r10, QWORD PTR [rbx+2712]
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3592], eax
	mov rcx, r10
	shr r11, cl
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3596], eax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 3
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov rcx, QWORD PTR [rbx+2712]
	mov rax, r11
	shr rax, cl
	mov rdx, QWORD PTR [rbx+2712]
	shl rdx, 4
	add rsi, rdx
	add rsi, 16
	and rax, 1
	je 29f
	mov rax, QWORD PTR [rbx+3728]
	mov QWORD PTR [rbx+3744], rax
	mov rax, QWORD PTR [rbx+3736]
	mov QWORD PTR [rbx+3752], rax
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3728], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3736], rax
	jmp 210f
29:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3744], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3752], rax
210:
	mov r10, QWORD PTR [rbx+2712]
	add r10, 1
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3720], eax
	mov rcx, r10
	shr r11, cl
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3724], eax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 80
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call {vg_slhdsa_shake_thash4_n16_avx512vl}
	mov rax, QWORD PTR [rbx+2712]
	add rax, 1
	mov QWORD PTR [rbx+2712], rax
	cmp rax, 12
	jne 22b
	mov r10, QWORD PTR [rbx+2704]
	add r10, 0
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov rdx, r10
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3344]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3352]
	mov QWORD PTR [rdx+3864], rax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 1
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov rdx, r10
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3472]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3480]
	mov QWORD PTR [rdx+3864], rax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 2
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov rdx, r10
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3600]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3608]
	mov QWORD PTR [rdx+3864], rax
	mov r10, QWORD PTR [rbx+2704]
	add r10, 3
	cmp r10, 14
	mov eax, 13
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 13
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	mov r11, QWORD PTR [rbx+r10*8+31328]
	mov rax, r10
	shl rax, 12
	add r11, rax
	mov rsi, r10
	shl rsi, 4
	mov rax, rsi
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, rax
	add rsi, r14
	mov rdx, r10
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3728]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3736]
	mov QWORD PTR [rdx+3864], rax
	mov rax, QWORD PTR [rbx+2704]
	add rax, 4
	mov QWORD PTR [rbx+2704], rax
	cmp rax, 14
	jb 21b
	mov eax, 4
	bswap eax
	mov DWORD PTR [rbx+3840], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3844], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3848], eax
	mov eax, 0
	bswap eax
	mov DWORD PTR [rbx+3852], eax
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 272
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call {vg_slhdsa_shake_thash4_n16_avx512vl}
	mov rax, QWORD PTR [rbx+3856]
	mov QWORD PTR [r15], rax
	mov rax, QWORD PTR [rbx+3864]
	mov QWORD PTR [r15+8], rax
	mov r15, QWORD PTR [rbx+2696]
	mov r14, QWORD PTR [rbx+2688]
	mov r13, QWORD PTR [rbx+2680]
	mov r12, QWORD PTR [rbx+2672]
	mov rbp, QWORD PTR [rbx+2664]
	mov rbx, QWORD PTR [rbx+2656]
	ret
	.p2align 6
