// The functions of `src/internal/vg_slhdsa_sha2_chains_n16_s112.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_sha2_chains_n16_s112:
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
	cmp rdx, 35
	jne 21b
	add rcx, 1
	cmp rcx, 16
	jne 20b
22:
	mov r10, QWORD PTR [rbx+2576]
	add r10, 0
	mov eax, 34
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 34
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	movzx r10d, BYTE PTR [rbx+r10*1+3040]
	mov QWORD PTR [rbx+2608], r10
	mov r10, QWORD PTR [rbx+2576]
	add r10, 1
	mov eax, 34
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 34
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	movzx r10d, BYTE PTR [rbx+r10*1+3040]
	mov QWORD PTR [rbx+2616], r10
	mov r10, QWORD PTR [rbx+2576]
	add r10, 2
	mov eax, 34
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 34
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	movzx r10d, BYTE PTR [rbx+r10*1+3040]
	mov QWORD PTR [rbx+2624], r10
	mov r10, QWORD PTR [rbx+2576]
	add r10, 3
	mov eax, 34
	sub rax, r10
	shr rax, 63
	mov rcx, r10
	sub rcx, 34
	mov edx, 0
	sub rdx, rax
	and rcx, rdx
	sub r10, rcx
	movzx r10d, BYTE PTR [rbx+r10*1+3040]
	mov QWORD PTR [rbx+2632], r10
	mov eax, 15
	mov QWORD PTR [rbx+2592], rax
	mov r10, QWORD PTR [rbx+2608]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov eax, 0
	mov DWORD PTR [rbx+3328], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3332], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3336], eax
	mov rsi, r10
	shl rsi, 4
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3344], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3352], rax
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
	mov r10, QWORD PTR [rbx+2616]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov eax, 0
	mov DWORD PTR [rbx+3456], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3460], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3464], eax
	mov rsi, r10
	shl rsi, 4
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3472], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3480], rax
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
	mov r10, QWORD PTR [rbx+2624]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov eax, 0
	mov DWORD PTR [rbx+3584], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3588], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3592], eax
	mov rsi, r10
	shl rsi, 4
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3600], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3608], rax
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
	mov r10, QWORD PTR [rbx+2632]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov eax, 0
	mov DWORD PTR [rbx+3712], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3716], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3720], eax
	mov rsi, r10
	shl rsi, 4
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3728], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3736], rax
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
	mov rax, QWORD PTR [rbx+2592]
	mov QWORD PTR [rbx+2584], rax
	cmp rax, 15
	jb 23f
	jmp 24f
23:
25:
	mov r10, QWORD PTR [rbx+2584]
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3340], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3468], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3596], eax
	mov eax, r10d
	bswap eax
	mov DWORD PTR [rbx+3724], eax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 64
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call QWORD PTR [rsp+112]
	mov r10, QWORD PTR [rbx+2608]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	cmp r11, QWORD PTR [rbx+2584]
	je 26f
	jb 27f
	mov rsi, r10
	shl rsi, 4
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3344], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3352], rax
27:
26:
	mov r10, QWORD PTR [rbx+2616]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	cmp r11, QWORD PTR [rbx+2584]
	je 28f
	jb 29f
	mov rsi, r10
	shl rsi, 4
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3472], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3480], rax
29:
28:
	mov r10, QWORD PTR [rbx+2624]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	cmp r11, QWORD PTR [rbx+2584]
	je 210f
	jb 211f
	mov rsi, r10
	shl rsi, 4
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3600], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3608], rax
211:
210:
	mov r10, QWORD PTR [rbx+2632]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	cmp r11, QWORD PTR [rbx+2584]
	je 212f
	jb 213f
	mov rsi, r10
	shl rsi, 4
	add rsi, r13
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rbx+3728], rax
	mov rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rbx+3736], rax
213:
212:
	mov rax, QWORD PTR [rbx+2584]
	add rax, 1
	mov QWORD PTR [rbx+2584], rax
	cmp rax, 15
	jne 25b
24:
	mov r10, QWORD PTR [rbx+2608]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov rdx, r10
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3344]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3352]
	mov QWORD PTR [rdx+3864], rax
	mov r10, QWORD PTR [rbx+2616]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov rdx, r10
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3472]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3480]
	mov QWORD PTR [rdx+3864], rax
	mov r10, QWORD PTR [rbx+2624]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov rdx, r10
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3600]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3608]
	mov QWORD PTR [rdx+3864], rax
	mov r10, QWORD PTR [rbx+2632]
	movzx r11d, BYTE PTR [rbx+r10*1+30368]
	mov rdx, r10
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3728]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [rbx+3736]
	mov QWORD PTR [rdx+3864], rax
	mov rax, QWORD PTR [rbx+2576]
	add rax, 4
	mov QWORD PTR [rbx+2576], rax
	cmp rax, 35
	jb 22b
	ret
	.p2align 6
