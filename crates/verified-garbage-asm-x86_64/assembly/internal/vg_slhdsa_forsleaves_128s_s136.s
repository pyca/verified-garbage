// The functions of `src/internal/vg_slhdsa_forsleaves_128s_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_forsleaves_128s_s136:
	mov eax, 0
	mov QWORD PTR [rbx+2728], rax
20:
	mov r10, QWORD PTR [rbx+2736]
	add r10, QWORD PTR [rbx+2720]
	add r10, QWORD PTR [rbx+2728]
	mov eax, 100663296
	mov DWORD PTR [rbx+3328], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3332], eax
	mov eax, 0
	mov DWORD PTR [rbx+3336], eax
	mov r11, r10
	add r11, 0
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3340], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [rbx+3344], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [rbx+3352], rax
	mov eax, 100663296
	mov DWORD PTR [rbx+3456], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3460], eax
	mov eax, 0
	mov DWORD PTR [rbx+3464], eax
	mov r11, r10
	add r11, 1
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3468], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [rbx+3472], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [rbx+3480], rax
	mov eax, 100663296
	mov DWORD PTR [rbx+3584], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3588], eax
	mov eax, 0
	mov DWORD PTR [rbx+3592], eax
	mov r11, r10
	add r11, 2
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3596], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [rbx+3600], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [rbx+3608], rax
	mov eax, 100663296
	mov DWORD PTR [rbx+3712], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [rbx+3716], eax
	mov eax, 0
	mov DWORD PTR [rbx+3720], eax
	mov r11, r10
	add r11, 3
	mov eax, r11d
	bswap eax
	mov DWORD PTR [rbx+3724], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [rbx+3728], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [rbx+3736], rax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 64
	mov rcx, rdi
	add rcx, 48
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
	mov rax, QWORD PTR [rbx+3344]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+3352]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov rax, rdx
	add rax, 1
	xor rax, r13
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rbx+3472]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+3480]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov rax, rdx
	add rax, 2
	xor rax, r13
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rbx+3600]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+3608]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov rax, rdx
	add rax, 3
	xor rax, r13
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [rbx+3728]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rbx+3736]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov eax, 50331648
	mov DWORD PTR [rbx+3328], eax
	mov eax, 50331648
	mov DWORD PTR [rbx+3456], eax
	mov eax, 50331648
	mov DWORD PTR [rbx+3584], eax
	mov eax, 50331648
	mov DWORD PTR [rbx+3712], eax
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 64
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rdx, QWORD PTR [rbx+2728]
	shl rdx, 4
	add rdx, rbx
	mov rax, QWORD PTR [rbx+3344]
	mov QWORD PTR [rdx+12640], rax
	mov rax, QWORD PTR [rbx+3352]
	mov QWORD PTR [rdx+12648], rax
	mov rax, QWORD PTR [rbx+3472]
	mov QWORD PTR [rdx+12656], rax
	mov rax, QWORD PTR [rbx+3480]
	mov QWORD PTR [rdx+12664], rax
	mov rax, QWORD PTR [rbx+3600]
	mov QWORD PTR [rdx+12672], rax
	mov rax, QWORD PTR [rbx+3608]
	mov QWORD PTR [rdx+12680], rax
	mov rax, QWORD PTR [rbx+3728]
	mov QWORD PTR [rdx+12688], rax
	mov rax, QWORD PTR [rbx+3736]
	mov QWORD PTR [rdx+12696], rax
	mov rax, QWORD PTR [rbx+2728]
	add rax, 4
	mov QWORD PTR [rbx+2728], rax
	cmp rax, 512
	jb 20b
	ret
	.p2align 6
