// The functions of `src/internal/vg_slhdsa_forsleaves_128s_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_forsleaves_128s_s136:
	mov eax, 0
	mov QWORD PTR [rbx+2728], rax
20:
	mov r9, QWORD PTR [rbx+2720]
	add r9, QWORD PTR [rbx+2728]
	mov r11, rbx
21:
	mov eax, 100663296
	mov DWORD PTR [r11+3328], eax
	mov eax, r12d
	bswap eax
	mov DWORD PTR [r11+3332], eax
	mov eax, 0
	mov DWORD PTR [r11+3336], eax
	mov r10, QWORD PTR [rbx+2736]
	add r10, r9
	mov eax, r10d
	bswap eax
	mov DWORD PTR [r11+3340], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [r11+3344], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [r11+3352], rax
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 21b
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 64
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rsi, QWORD PTR [rbx+2712]
	mov r9, QWORD PTR [rbx+2720]
	add r9, QWORD PTR [rbx+2728]
	mov r11, rbx
22:
	mov rax, r9
	xor rax, r13
	sub rax, 1
	shr rax, 63
	mov edi, 0
	sub rdi, rax
	mov rax, QWORD PTR [r11+3344]
	and rax, rdi
	xor rax, QWORD PTR [rsi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [r11+3352]
	and rax, rdi
	xor rax, QWORD PTR [rsi+8]
	mov QWORD PTR [rsi+8], rax
	mov eax, 50331648
	mov DWORD PTR [r11+3328], eax
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 22b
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
	mov r9, QWORD PTR [rbx+2728]
	mov r11, rbx
23:
	mov rax, QWORD PTR [r11+3344]
	mov QWORD PTR [rdx+12640], rax
	mov rax, QWORD PTR [r11+3352]
	mov QWORD PTR [rdx+12648], rax
	add rdx, 16
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 23b
	mov QWORD PTR [rbx+2728], r9
	cmp r9, 512
	jb 20b
	ret
	.p2align 6
