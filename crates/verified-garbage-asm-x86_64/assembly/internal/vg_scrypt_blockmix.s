// The functions of `src/internal/vg_scrypt_blockmix.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_scrypt_blockmix:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [r8+64], rbx
	mov QWORD PTR [r8+80], r12
	mov QWORD PTR [r8+88], r14
	mov QWORD PTR [r8+96], r15
	mov QWORD PTR [r8+104], r13
	mov r14, rsi
	mov rbx, rdi
	mov r13, r8
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	mov r12, rdx
	add r12, rsi
	mov r15, rdi
	add r15, rsi
	add r15, rsi
	sub r15, 64
	mov QWORD PTR [r13+24], rbx
	mov QWORD PTR [r13+32], rdx
	mov QWORD PTR [r13+40], r12
	mov QWORD PTR [r13+48], r14
	mov rsi, r13
	mov rdi, r15
	mov ecx, DWORD PTR [rdi]
	mov edx, DWORD PTR [rdi+4]
	mov r8d, DWORD PTR [rdi+8]
	mov r9d, DWORD PTR [rdi+12]
	mov r10d, DWORD PTR [rdi+16]
	mov r11d, DWORD PTR [rdi+20]
	mov ebx, DWORD PTR [rdi+24]
	mov eax, DWORD PTR [rdi+28]
	mov DWORD PTR [rsi+16], eax
	mov r12d, DWORD PTR [rdi+32]
	mov r13d, DWORD PTR [rdi+36]
	mov r14d, DWORD PTR [rdi+40]
	mov r15d, DWORD PTR [rdi+44]
	mov eax, DWORD PTR [rdi+48]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rdi+52]
	mov DWORD PTR [rsi+4], eax
	mov eax, DWORD PTR [rdi+56]
	mov DWORD PTR [rsi+8], eax
	mov eax, DWORD PTR [rdi+60]
	mov DWORD PTR [rsi+12], eax
20:
	mov rax, QWORD PTR [rsi+24]
	add rax, 0
	mov rdi, QWORD PTR [rsi+32]
	xor ecx, DWORD PTR [rax]
	mov DWORD PTR [rdi], ecx
	xor edx, DWORD PTR [rax+4]
	mov DWORD PTR [rdi+4], edx
	xor r8d, DWORD PTR [rax+8]
	mov DWORD PTR [rdi+8], r8d
	xor r9d, DWORD PTR [rax+12]
	mov DWORD PTR [rdi+12], r9d
	xor r10d, DWORD PTR [rax+16]
	mov DWORD PTR [rdi+16], r10d
	xor r11d, DWORD PTR [rax+20]
	mov DWORD PTR [rdi+20], r11d
	xor ebx, DWORD PTR [rax+24]
	mov DWORD PTR [rdi+24], ebx
	xor r12d, DWORD PTR [rax+32]
	mov DWORD PTR [rdi+32], r12d
	xor r13d, DWORD PTR [rax+36]
	mov DWORD PTR [rdi+36], r13d
	xor r14d, DWORD PTR [rax+40]
	mov DWORD PTR [rdi+40], r14d
	xor r15d, DWORD PTR [rax+44]
	mov DWORD PTR [rdi+44], r15d
	mov QWORD PTR [rsi+56], rcx
	mov ecx, DWORD PTR [rsi]
	xor ecx, DWORD PTR [rax+48]
	mov DWORD PTR [rdi+48], ecx
	mov DWORD PTR [rsi], ecx
	mov ecx, DWORD PTR [rsi+4]
	xor ecx, DWORD PTR [rax+52]
	mov DWORD PTR [rdi+52], ecx
	mov DWORD PTR [rsi+4], ecx
	mov ecx, DWORD PTR [rsi+8]
	xor ecx, DWORD PTR [rax+56]
	mov DWORD PTR [rdi+56], ecx
	mov DWORD PTR [rsi+8], ecx
	mov ecx, DWORD PTR [rsi+12]
	xor ecx, DWORD PTR [rax+60]
	mov DWORD PTR [rdi+60], ecx
	mov DWORD PTR [rsi+12], ecx
	mov ecx, DWORD PTR [rsi+16]
	xor ecx, DWORD PTR [rax+28]
	mov DWORD PTR [rdi+28], ecx
	mov DWORD PTR [rsi+16], ecx
	mov rcx, QWORD PTR [rsi+56]
	movq xmm0, rdi
	mov edi, DWORD PTR [rsi+16]
	mov eax, ecx
	add eax, DWORD PTR [rsi]
	ror eax, 25
	xor r10d, eax
	mov eax, r11d
	add eax, edx
	ror eax, 25
	xor r13d, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, r15d
	ror eax, 25
	xor r9d, eax
	mov eax, r14d
	add eax, ebx
	ror eax, 25
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r10d
	add eax, ecx
	ror eax, 23
	xor r12d, eax
	mov eax, r13d
	add eax, r11d
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r9d
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, r14d
	ror eax, 23
	xor r8d, eax
	mov eax, r12d
	add eax, r10d
	ror eax, 19
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, r13d
	ror eax, 19
	xor edx, eax
	mov eax, edi
	add eax, r9d
	ror eax, 19
	xor r15d, eax
	mov eax, r8d
	add eax, DWORD PTR [rsi+8]
	ror eax, 19
	xor ebx, eax
	mov eax, DWORD PTR [rsi]
	add eax, r12d
	ror eax, 14
	xor ecx, eax
	mov eax, edx
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor r11d, eax
	mov eax, r15d
	add eax, edi
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, ebx
	add eax, r8d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, r9d
	ror eax, 25
	xor edx, eax
	mov eax, r11d
	add eax, r10d
	ror eax, 25
	xor ebx, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+8]
	ror eax, 25
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, r14d
	add eax, r13d
	ror eax, 25
	xor r15d, eax
	mov eax, edx
	add eax, ecx
	ror eax, 23
	xor r8d, eax
	mov eax, ebx
	add eax, r11d
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r15d
	add eax, r14d
	ror eax, 23
	xor r12d, eax
	mov eax, r8d
	add eax, edx
	ror eax, 19
	xor r9d, eax
	mov eax, edi
	add eax, ebx
	ror eax, 19
	xor r10d, eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi]
	ror eax, 19
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r12d
	add eax, r15d
	ror eax, 19
	xor r13d, eax
	mov eax, r9d
	add eax, r8d
	ror eax, 14
	xor ecx, eax
	mov eax, r10d
	add eax, edi
	ror eax, 14
	xor r11d, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, r13d
	add eax, r12d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, DWORD PTR [rsi]
	ror eax, 25
	xor r10d, eax
	mov eax, r11d
	add eax, edx
	ror eax, 25
	xor r13d, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, r15d
	ror eax, 25
	xor r9d, eax
	mov eax, r14d
	add eax, ebx
	ror eax, 25
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r10d
	add eax, ecx
	ror eax, 23
	xor r12d, eax
	mov eax, r13d
	add eax, r11d
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r9d
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, r14d
	ror eax, 23
	xor r8d, eax
	mov eax, r12d
	add eax, r10d
	ror eax, 19
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, r13d
	ror eax, 19
	xor edx, eax
	mov eax, edi
	add eax, r9d
	ror eax, 19
	xor r15d, eax
	mov eax, r8d
	add eax, DWORD PTR [rsi+8]
	ror eax, 19
	xor ebx, eax
	mov eax, DWORD PTR [rsi]
	add eax, r12d
	ror eax, 14
	xor ecx, eax
	mov eax, edx
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor r11d, eax
	mov eax, r15d
	add eax, edi
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, ebx
	add eax, r8d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, r9d
	ror eax, 25
	xor edx, eax
	mov eax, r11d
	add eax, r10d
	ror eax, 25
	xor ebx, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+8]
	ror eax, 25
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, r14d
	add eax, r13d
	ror eax, 25
	xor r15d, eax
	mov eax, edx
	add eax, ecx
	ror eax, 23
	xor r8d, eax
	mov eax, ebx
	add eax, r11d
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r15d
	add eax, r14d
	ror eax, 23
	xor r12d, eax
	mov eax, r8d
	add eax, edx
	ror eax, 19
	xor r9d, eax
	mov eax, edi
	add eax, ebx
	ror eax, 19
	xor r10d, eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi]
	ror eax, 19
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r12d
	add eax, r15d
	ror eax, 19
	xor r13d, eax
	mov eax, r9d
	add eax, r8d
	ror eax, 14
	xor ecx, eax
	mov eax, r10d
	add eax, edi
	ror eax, 14
	xor r11d, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, r13d
	add eax, r12d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, DWORD PTR [rsi]
	ror eax, 25
	xor r10d, eax
	mov eax, r11d
	add eax, edx
	ror eax, 25
	xor r13d, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, r15d
	ror eax, 25
	xor r9d, eax
	mov eax, r14d
	add eax, ebx
	ror eax, 25
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r10d
	add eax, ecx
	ror eax, 23
	xor r12d, eax
	mov eax, r13d
	add eax, r11d
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r9d
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, r14d
	ror eax, 23
	xor r8d, eax
	mov eax, r12d
	add eax, r10d
	ror eax, 19
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, r13d
	ror eax, 19
	xor edx, eax
	mov eax, edi
	add eax, r9d
	ror eax, 19
	xor r15d, eax
	mov eax, r8d
	add eax, DWORD PTR [rsi+8]
	ror eax, 19
	xor ebx, eax
	mov eax, DWORD PTR [rsi]
	add eax, r12d
	ror eax, 14
	xor ecx, eax
	mov eax, edx
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor r11d, eax
	mov eax, r15d
	add eax, edi
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, ebx
	add eax, r8d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, r9d
	ror eax, 25
	xor edx, eax
	mov eax, r11d
	add eax, r10d
	ror eax, 25
	xor ebx, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+8]
	ror eax, 25
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, r14d
	add eax, r13d
	ror eax, 25
	xor r15d, eax
	mov eax, edx
	add eax, ecx
	ror eax, 23
	xor r8d, eax
	mov eax, ebx
	add eax, r11d
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r15d
	add eax, r14d
	ror eax, 23
	xor r12d, eax
	mov eax, r8d
	add eax, edx
	ror eax, 19
	xor r9d, eax
	mov eax, edi
	add eax, ebx
	ror eax, 19
	xor r10d, eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi]
	ror eax, 19
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r12d
	add eax, r15d
	ror eax, 19
	xor r13d, eax
	mov eax, r9d
	add eax, r8d
	ror eax, 14
	xor ecx, eax
	mov eax, r10d
	add eax, edi
	ror eax, 14
	xor r11d, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, r13d
	add eax, r12d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, DWORD PTR [rsi]
	ror eax, 25
	xor r10d, eax
	mov eax, r11d
	add eax, edx
	ror eax, 25
	xor r13d, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, r15d
	ror eax, 25
	xor r9d, eax
	mov eax, r14d
	add eax, ebx
	ror eax, 25
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r10d
	add eax, ecx
	ror eax, 23
	xor r12d, eax
	mov eax, r13d
	add eax, r11d
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r9d
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, r14d
	ror eax, 23
	xor r8d, eax
	mov eax, r12d
	add eax, r10d
	ror eax, 19
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, r13d
	ror eax, 19
	xor edx, eax
	mov eax, edi
	add eax, r9d
	ror eax, 19
	xor r15d, eax
	mov eax, r8d
	add eax, DWORD PTR [rsi+8]
	ror eax, 19
	xor ebx, eax
	mov eax, DWORD PTR [rsi]
	add eax, r12d
	ror eax, 14
	xor ecx, eax
	mov eax, edx
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor r11d, eax
	mov eax, r15d
	add eax, edi
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, ebx
	add eax, r8d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, r9d
	ror eax, 25
	xor edx, eax
	mov eax, r11d
	add eax, r10d
	ror eax, 25
	xor ebx, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+8]
	ror eax, 25
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, r14d
	add eax, r13d
	ror eax, 25
	xor r15d, eax
	mov eax, edx
	add eax, ecx
	ror eax, 23
	xor r8d, eax
	mov eax, ebx
	add eax, r11d
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r15d
	add eax, r14d
	ror eax, 23
	xor r12d, eax
	mov eax, r8d
	add eax, edx
	ror eax, 19
	xor r9d, eax
	mov eax, edi
	add eax, ebx
	ror eax, 19
	xor r10d, eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi]
	ror eax, 19
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r12d
	add eax, r15d
	ror eax, 19
	xor r13d, eax
	mov eax, r9d
	add eax, r8d
	ror eax, 14
	xor ecx, eax
	mov eax, r10d
	add eax, edi
	ror eax, 14
	xor r11d, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, r13d
	add eax, r12d
	ror eax, 14
	xor r14d, eax
	mov DWORD PTR [rsi+16], edi
	movq rdi, xmm0
	add ecx, DWORD PTR [rdi]
	mov DWORD PTR [rdi], ecx
	add edx, DWORD PTR [rdi+4]
	mov DWORD PTR [rdi+4], edx
	add r8d, DWORD PTR [rdi+8]
	mov DWORD PTR [rdi+8], r8d
	add r9d, DWORD PTR [rdi+12]
	mov DWORD PTR [rdi+12], r9d
	add r10d, DWORD PTR [rdi+16]
	mov DWORD PTR [rdi+16], r10d
	add r11d, DWORD PTR [rdi+20]
	mov DWORD PTR [rdi+20], r11d
	add ebx, DWORD PTR [rdi+24]
	mov DWORD PTR [rdi+24], ebx
	mov eax, DWORD PTR [rsi+16]
	add eax, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi+28], eax
	mov DWORD PTR [rsi+16], eax
	add r12d, DWORD PTR [rdi+32]
	mov DWORD PTR [rdi+32], r12d
	add r13d, DWORD PTR [rdi+36]
	mov DWORD PTR [rdi+36], r13d
	add r14d, DWORD PTR [rdi+40]
	mov DWORD PTR [rdi+40], r14d
	add r15d, DWORD PTR [rdi+44]
	mov DWORD PTR [rdi+44], r15d
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rdi+48]
	mov DWORD PTR [rdi+48], eax
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rdi+52]
	mov DWORD PTR [rdi+52], eax
	mov DWORD PTR [rsi+4], eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rdi+56]
	mov DWORD PTR [rdi+56], eax
	mov DWORD PTR [rsi+8], eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rdi+60]
	mov DWORD PTR [rdi+60], eax
	mov DWORD PTR [rsi+12], eax
	mov rax, QWORD PTR [rsi+24]
	add rax, 64
	mov rdi, QWORD PTR [rsi+40]
	xor ecx, DWORD PTR [rax]
	mov DWORD PTR [rdi], ecx
	xor edx, DWORD PTR [rax+4]
	mov DWORD PTR [rdi+4], edx
	xor r8d, DWORD PTR [rax+8]
	mov DWORD PTR [rdi+8], r8d
	xor r9d, DWORD PTR [rax+12]
	mov DWORD PTR [rdi+12], r9d
	xor r10d, DWORD PTR [rax+16]
	mov DWORD PTR [rdi+16], r10d
	xor r11d, DWORD PTR [rax+20]
	mov DWORD PTR [rdi+20], r11d
	xor ebx, DWORD PTR [rax+24]
	mov DWORD PTR [rdi+24], ebx
	xor r12d, DWORD PTR [rax+32]
	mov DWORD PTR [rdi+32], r12d
	xor r13d, DWORD PTR [rax+36]
	mov DWORD PTR [rdi+36], r13d
	xor r14d, DWORD PTR [rax+40]
	mov DWORD PTR [rdi+40], r14d
	xor r15d, DWORD PTR [rax+44]
	mov DWORD PTR [rdi+44], r15d
	mov QWORD PTR [rsi+56], rcx
	mov ecx, DWORD PTR [rsi]
	xor ecx, DWORD PTR [rax+48]
	mov DWORD PTR [rdi+48], ecx
	mov DWORD PTR [rsi], ecx
	mov ecx, DWORD PTR [rsi+4]
	xor ecx, DWORD PTR [rax+52]
	mov DWORD PTR [rdi+52], ecx
	mov DWORD PTR [rsi+4], ecx
	mov ecx, DWORD PTR [rsi+8]
	xor ecx, DWORD PTR [rax+56]
	mov DWORD PTR [rdi+56], ecx
	mov DWORD PTR [rsi+8], ecx
	mov ecx, DWORD PTR [rsi+12]
	xor ecx, DWORD PTR [rax+60]
	mov DWORD PTR [rdi+60], ecx
	mov DWORD PTR [rsi+12], ecx
	mov ecx, DWORD PTR [rsi+16]
	xor ecx, DWORD PTR [rax+28]
	mov DWORD PTR [rdi+28], ecx
	mov DWORD PTR [rsi+16], ecx
	mov rcx, QWORD PTR [rsi+56]
	movq xmm0, rdi
	mov edi, DWORD PTR [rsi+16]
	mov eax, ecx
	add eax, DWORD PTR [rsi]
	ror eax, 25
	xor r10d, eax
	mov eax, r11d
	add eax, edx
	ror eax, 25
	xor r13d, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, r15d
	ror eax, 25
	xor r9d, eax
	mov eax, r14d
	add eax, ebx
	ror eax, 25
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r10d
	add eax, ecx
	ror eax, 23
	xor r12d, eax
	mov eax, r13d
	add eax, r11d
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r9d
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, r14d
	ror eax, 23
	xor r8d, eax
	mov eax, r12d
	add eax, r10d
	ror eax, 19
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, r13d
	ror eax, 19
	xor edx, eax
	mov eax, edi
	add eax, r9d
	ror eax, 19
	xor r15d, eax
	mov eax, r8d
	add eax, DWORD PTR [rsi+8]
	ror eax, 19
	xor ebx, eax
	mov eax, DWORD PTR [rsi]
	add eax, r12d
	ror eax, 14
	xor ecx, eax
	mov eax, edx
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor r11d, eax
	mov eax, r15d
	add eax, edi
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, ebx
	add eax, r8d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, r9d
	ror eax, 25
	xor edx, eax
	mov eax, r11d
	add eax, r10d
	ror eax, 25
	xor ebx, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+8]
	ror eax, 25
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, r14d
	add eax, r13d
	ror eax, 25
	xor r15d, eax
	mov eax, edx
	add eax, ecx
	ror eax, 23
	xor r8d, eax
	mov eax, ebx
	add eax, r11d
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r15d
	add eax, r14d
	ror eax, 23
	xor r12d, eax
	mov eax, r8d
	add eax, edx
	ror eax, 19
	xor r9d, eax
	mov eax, edi
	add eax, ebx
	ror eax, 19
	xor r10d, eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi]
	ror eax, 19
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r12d
	add eax, r15d
	ror eax, 19
	xor r13d, eax
	mov eax, r9d
	add eax, r8d
	ror eax, 14
	xor ecx, eax
	mov eax, r10d
	add eax, edi
	ror eax, 14
	xor r11d, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, r13d
	add eax, r12d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, DWORD PTR [rsi]
	ror eax, 25
	xor r10d, eax
	mov eax, r11d
	add eax, edx
	ror eax, 25
	xor r13d, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, r15d
	ror eax, 25
	xor r9d, eax
	mov eax, r14d
	add eax, ebx
	ror eax, 25
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r10d
	add eax, ecx
	ror eax, 23
	xor r12d, eax
	mov eax, r13d
	add eax, r11d
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r9d
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, r14d
	ror eax, 23
	xor r8d, eax
	mov eax, r12d
	add eax, r10d
	ror eax, 19
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, r13d
	ror eax, 19
	xor edx, eax
	mov eax, edi
	add eax, r9d
	ror eax, 19
	xor r15d, eax
	mov eax, r8d
	add eax, DWORD PTR [rsi+8]
	ror eax, 19
	xor ebx, eax
	mov eax, DWORD PTR [rsi]
	add eax, r12d
	ror eax, 14
	xor ecx, eax
	mov eax, edx
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor r11d, eax
	mov eax, r15d
	add eax, edi
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, ebx
	add eax, r8d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, r9d
	ror eax, 25
	xor edx, eax
	mov eax, r11d
	add eax, r10d
	ror eax, 25
	xor ebx, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+8]
	ror eax, 25
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, r14d
	add eax, r13d
	ror eax, 25
	xor r15d, eax
	mov eax, edx
	add eax, ecx
	ror eax, 23
	xor r8d, eax
	mov eax, ebx
	add eax, r11d
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r15d
	add eax, r14d
	ror eax, 23
	xor r12d, eax
	mov eax, r8d
	add eax, edx
	ror eax, 19
	xor r9d, eax
	mov eax, edi
	add eax, ebx
	ror eax, 19
	xor r10d, eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi]
	ror eax, 19
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r12d
	add eax, r15d
	ror eax, 19
	xor r13d, eax
	mov eax, r9d
	add eax, r8d
	ror eax, 14
	xor ecx, eax
	mov eax, r10d
	add eax, edi
	ror eax, 14
	xor r11d, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, r13d
	add eax, r12d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, DWORD PTR [rsi]
	ror eax, 25
	xor r10d, eax
	mov eax, r11d
	add eax, edx
	ror eax, 25
	xor r13d, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, r15d
	ror eax, 25
	xor r9d, eax
	mov eax, r14d
	add eax, ebx
	ror eax, 25
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r10d
	add eax, ecx
	ror eax, 23
	xor r12d, eax
	mov eax, r13d
	add eax, r11d
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r9d
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, r14d
	ror eax, 23
	xor r8d, eax
	mov eax, r12d
	add eax, r10d
	ror eax, 19
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, r13d
	ror eax, 19
	xor edx, eax
	mov eax, edi
	add eax, r9d
	ror eax, 19
	xor r15d, eax
	mov eax, r8d
	add eax, DWORD PTR [rsi+8]
	ror eax, 19
	xor ebx, eax
	mov eax, DWORD PTR [rsi]
	add eax, r12d
	ror eax, 14
	xor ecx, eax
	mov eax, edx
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor r11d, eax
	mov eax, r15d
	add eax, edi
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, ebx
	add eax, r8d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, r9d
	ror eax, 25
	xor edx, eax
	mov eax, r11d
	add eax, r10d
	ror eax, 25
	xor ebx, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+8]
	ror eax, 25
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, r14d
	add eax, r13d
	ror eax, 25
	xor r15d, eax
	mov eax, edx
	add eax, ecx
	ror eax, 23
	xor r8d, eax
	mov eax, ebx
	add eax, r11d
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r15d
	add eax, r14d
	ror eax, 23
	xor r12d, eax
	mov eax, r8d
	add eax, edx
	ror eax, 19
	xor r9d, eax
	mov eax, edi
	add eax, ebx
	ror eax, 19
	xor r10d, eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi]
	ror eax, 19
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r12d
	add eax, r15d
	ror eax, 19
	xor r13d, eax
	mov eax, r9d
	add eax, r8d
	ror eax, 14
	xor ecx, eax
	mov eax, r10d
	add eax, edi
	ror eax, 14
	xor r11d, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, r13d
	add eax, r12d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, DWORD PTR [rsi]
	ror eax, 25
	xor r10d, eax
	mov eax, r11d
	add eax, edx
	ror eax, 25
	xor r13d, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, r15d
	ror eax, 25
	xor r9d, eax
	mov eax, r14d
	add eax, ebx
	ror eax, 25
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r10d
	add eax, ecx
	ror eax, 23
	xor r12d, eax
	mov eax, r13d
	add eax, r11d
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r9d
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, r14d
	ror eax, 23
	xor r8d, eax
	mov eax, r12d
	add eax, r10d
	ror eax, 19
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, r13d
	ror eax, 19
	xor edx, eax
	mov eax, edi
	add eax, r9d
	ror eax, 19
	xor r15d, eax
	mov eax, r8d
	add eax, DWORD PTR [rsi+8]
	ror eax, 19
	xor ebx, eax
	mov eax, DWORD PTR [rsi]
	add eax, r12d
	ror eax, 14
	xor ecx, eax
	mov eax, edx
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor r11d, eax
	mov eax, r15d
	add eax, edi
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, ebx
	add eax, r8d
	ror eax, 14
	xor r14d, eax
	mov eax, ecx
	add eax, r9d
	ror eax, 25
	xor edx, eax
	mov eax, r11d
	add eax, r10d
	ror eax, 25
	xor ebx, eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rsi+8]
	ror eax, 25
	xor eax, DWORD PTR [rsi]
	mov DWORD PTR [rsi], eax
	mov eax, r14d
	add eax, r13d
	ror eax, 25
	xor r15d, eax
	mov eax, edx
	add eax, ecx
	ror eax, 23
	xor r8d, eax
	mov eax, ebx
	add eax, r11d
	ror eax, 23
	xor edi, eax
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rsi+12]
	ror eax, 23
	xor eax, DWORD PTR [rsi+4]
	mov DWORD PTR [rsi+4], eax
	mov eax, r15d
	add eax, r14d
	ror eax, 23
	xor r12d, eax
	mov eax, r8d
	add eax, edx
	ror eax, 19
	xor r9d, eax
	mov eax, edi
	add eax, ebx
	ror eax, 19
	xor r10d, eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rsi]
	ror eax, 19
	xor eax, DWORD PTR [rsi+8]
	mov DWORD PTR [rsi+8], eax
	mov eax, r12d
	add eax, r15d
	ror eax, 19
	xor r13d, eax
	mov eax, r9d
	add eax, r8d
	ror eax, 14
	xor ecx, eax
	mov eax, r10d
	add eax, edi
	ror eax, 14
	xor r11d, eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rsi+4]
	ror eax, 14
	xor eax, DWORD PTR [rsi+12]
	mov DWORD PTR [rsi+12], eax
	mov eax, r13d
	add eax, r12d
	ror eax, 14
	xor r14d, eax
	mov DWORD PTR [rsi+16], edi
	movq rdi, xmm0
	add ecx, DWORD PTR [rdi]
	mov DWORD PTR [rdi], ecx
	add edx, DWORD PTR [rdi+4]
	mov DWORD PTR [rdi+4], edx
	add r8d, DWORD PTR [rdi+8]
	mov DWORD PTR [rdi+8], r8d
	add r9d, DWORD PTR [rdi+12]
	mov DWORD PTR [rdi+12], r9d
	add r10d, DWORD PTR [rdi+16]
	mov DWORD PTR [rdi+16], r10d
	add r11d, DWORD PTR [rdi+20]
	mov DWORD PTR [rdi+20], r11d
	add ebx, DWORD PTR [rdi+24]
	mov DWORD PTR [rdi+24], ebx
	mov eax, DWORD PTR [rsi+16]
	add eax, DWORD PTR [rdi+28]
	mov DWORD PTR [rdi+28], eax
	mov DWORD PTR [rsi+16], eax
	add r12d, DWORD PTR [rdi+32]
	mov DWORD PTR [rdi+32], r12d
	add r13d, DWORD PTR [rdi+36]
	mov DWORD PTR [rdi+36], r13d
	add r14d, DWORD PTR [rdi+40]
	mov DWORD PTR [rdi+40], r14d
	add r15d, DWORD PTR [rdi+44]
	mov DWORD PTR [rdi+44], r15d
	mov eax, DWORD PTR [rsi]
	add eax, DWORD PTR [rdi+48]
	mov DWORD PTR [rdi+48], eax
	mov DWORD PTR [rsi], eax
	mov eax, DWORD PTR [rsi+4]
	add eax, DWORD PTR [rdi+52]
	mov DWORD PTR [rdi+52], eax
	mov DWORD PTR [rsi+4], eax
	mov eax, DWORD PTR [rsi+8]
	add eax, DWORD PTR [rdi+56]
	mov DWORD PTR [rdi+56], eax
	mov DWORD PTR [rsi+8], eax
	mov eax, DWORD PTR [rsi+12]
	add eax, DWORD PTR [rdi+60]
	mov DWORD PTR [rdi+60], eax
	mov DWORD PTR [rsi+12], eax
	mov rax, QWORD PTR [rsi+24]
	add rax, 128
	mov QWORD PTR [rsi+24], rax
	mov rax, QWORD PTR [rsi+32]
	add rax, 64
	mov QWORD PTR [rsi+32], rax
	mov rax, QWORD PTR [rsi+40]
	add rax, 64
	mov QWORD PTR [rsi+40], rax
	mov rax, QWORD PTR [rsi+48]
	sub rax, 1
	mov QWORD PTR [rsi+48], rax
	jne 20b
	mov rbx, QWORD PTR [rsi+64]
	mov r12, QWORD PTR [rsi+80]
	mov r14, QWORD PTR [rsi+88]
	mov r15, QWORD PTR [rsi+96]
	mov r13, QWORD PTR [rsi+104]
	ret
	.cfi_endproc
	.p2align 6
