// The functions of `src/internal/vg_slhdsa_wots4_n16_s136.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_slhdsa_wots4_n16_s136:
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
	mov DWORD PTR [r11+3332], eax
	mov eax, r9d
	bswap eax
	mov DWORD PTR [r10+3844], eax
	mov eax, 16777216
	mov DWORD PTR [r10+3840], eax
	mov eax, 0
	mov DWORD PTR [r10+3848], eax
	mov eax, 0
	mov DWORD PTR [r10+3852], eax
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
	mov DWORD PTR [r11+3328], eax
	mov eax, r13d
	bswap eax
	mov DWORD PTR [r11+3336], eax
	mov eax, 0
	mov DWORD PTR [r11+3340], eax
	mov rax, QWORD PTR [rbx+3168]
	mov QWORD PTR [r11+3344], rax
	mov rax, QWORD PTR [rbx+3176]
	mov QWORD PTR [r11+3352], rax
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 22b
23:
	mov rdi, rbx
	add rdi, 3296
	mov esi, 128
	mov edx, 64
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call QWORD PTR [rsp+136]
	movzx ecx, BYTE PTR [rbx+r13*1+30368]
	mov rdx, r14
	xor rdx, rcx
	mov rsi, r13
	shl rsi, 4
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
	mov rcx, QWORD PTR [r11+3344]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rsi+8]
	mov rcx, QWORD PTR [r11+3352]
	xor rcx, rax
	and rcx, rdi
	xor rax, rcx
	mov QWORD PTR [rsi+8], rax
	mov eax, r14d
	bswap eax
	mov DWORD PTR [r11+3340], eax
	mov eax, 0
	mov DWORD PTR [r11+3328], eax
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 24b
	add r14, 1
	cmp r14, 16
	jne 23b
	mov rdx, r13
	shl rdx, 4
	add rdx, rbx
	mov r11, rbx
	mov r9, r12
25:
	mov rax, QWORD PTR [r11+3344]
	mov QWORD PTR [rdx+3856], rax
	mov rax, QWORD PTR [r11+3352]
	mov QWORD PTR [rdx+3864], rax
	add rdx, 2208
	add r11, 128
	add r9, 1
	mov rax, r9
	and rax, 3
	jne 25b
	add r13, 1
	cmp r13, 35
	jne 21b
	mov rdi, rbx
	add rdi, 3808
	mov esi, 2208
	mov edx, 608
	mov rcx, rdi
	add rcx, 48
	mov r8, rbx
	call QWORD PTR [rsp+136]
	mov rdx, r12
	shl rdx, 4
	add rdx, rbx
	add rdx, 12640
	mov r10, rbx
	mov r9, r12
26:
	mov rax, QWORD PTR [r10+3856]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [r10+3864]
	mov QWORD PTR [rdx+8], rax
	add rdx, 16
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
