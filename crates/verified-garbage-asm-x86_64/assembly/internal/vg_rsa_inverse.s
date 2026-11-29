// The functions of `src/internal/vg_rsa_inverse.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_inverse:
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rax, QWORD PTR [r8]
	and rax, 1
	sub rax, 1
	mov r15, rax
	add r12, 1
	xor ebp, ebp
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	xor r14d, r14d
20:
	mov rax, QWORD PTR [r10+r14*8]
	and rax, r15
	add rbp, rbp
	adc rax, QWORD PTR [r8+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 20b
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, rdi
	add rbx, 256
	mov eax, 1
	mov QWORD PTR [rbx], rax
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rbx, QWORD PTR [r8]
	mov rcx, rbx
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	mov rax, rbx
	mul rcx
	mov esi, 2
	sub rsi, rax
	mov rax, rcx
	mul rsi
	mov rcx, rax
	xor r15d, r15d
	sub r15, rcx
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, rdi
	add r8, 256
	mov QWORD PTR [r8+80], r15
	mov eax, 1
	mov QWORD PTR [r8+24], rax
	mov r15, r13
	mov rsi, r13
	add rsi, r13
	add rsi, r13
	add rsi, 2
	mov rdi, rdi
	add rdi, 256
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
	add rdi, r9
21:
	call {vg_rsa_divsteps}
	mov r8, rdi
	add r8, r9
	add r8, r9
	add r8, r9
	add r15, 1
	shl r15, 3
	add r15, r8
	mov rcx, QWORD PTR [rdi+32]
	mov r14, QWORD PTR [rdi+40]
	mov r10, QWORD PTR [rdi+32]
	and r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [rdi+40]
	and rax, QWORD PTR [rdi+72]
	add r10, rax
	xor r11d, r11d
	mov r12, QWORD PTR [rdi+48]
	and r12, QWORD PTR [rdi]
	mov rax, QWORD PTR [rdi+56]
	and rax, QWORD PTR [rdi+8]
	add r12, rax
	xor r13d, r13d
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc r11, rdx
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+72]
	mul r14
	add r10, rax
	adc r11, rdx
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi]
	mov rdx, QWORD PTR [rdi+48]
	mul rdx
	add r12, rax
	adc r13, rdx
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+8]
	mov rdx, QWORD PTR [rdi+56]
	mul rdx
	add r12, rax
	adc r13, rdx
	mov rbx, r10
	mov r10, r11
	xor r11d, r11d
	mov rbp, r12
	mov r12, r13
	xor r13d, r13d
	add r8, 8
22:
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc r11, rdx
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+72]
	mul r14
	add r10, rax
	adc r11, rdx
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi]
	mov rdx, QWORD PTR [rdi+48]
	mul rdx
	add r12, rax
	adc r13, rdx
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+8]
	mov rdx, QWORD PTR [rdi+56]
	mul rdx
	add r12, rax
	adc r13, rdx
	mov rax, rbx
	shr rax, 59
	mov rbx, r10
	shl r10, 5
	add rax, r10
	mov QWORD PTR [r8-8], rax
	mov r10, r11
	xor r11d, r11d
	mov rax, rbp
	shr rax, 59
	mov rbp, r12
	shl r12, 5
	add rax, r12
	mov QWORD PTR [r8+r9*1-8], rax
	mov r12, r13
	xor r13d, r13d
	add r8, 8
	cmp r8, r15
	jne 22b
	mov rax, rbx
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	shl rdx, 5
	mov rax, rbx
	shr rax, 59
	add rax, rdx
	mov QWORD PTR [r8-8], rax
	mov rax, rbp
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	shl rdx, 5
	mov rax, rbp
	shr rax, 59
	add rax, rdx
	mov QWORD PTR [r8+r9*1-8], rax
	mov rax, rdi
	add rax, r9
	add rax, r9
	add rax, r9
	sub r15, rax
	shr r15, 3
	sub r15, 1
	mov r8, rdi
	add r8, r9
	add r8, r9
	add r8, r9
	add r8, r9
	add r8, r9
	add r15, 1
	shl r15, 3
	add r15, r8
	mov rcx, QWORD PTR [rdi+32]
	mov rbp, QWORD PTR [rdi+40]
	mov r10, QWORD PTR [rdi+32]
	and r10, QWORD PTR [rdi+64]
	mov rax, QWORD PTR [rdi+40]
	and rax, QWORD PTR [rdi+72]
	add r10, rax
	xor r11d, r11d
	xor r12d, r12d
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+72]
	mul rbp
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, r10
	mov rdx, QWORD PTR [rdi+80]
	mul rdx
	mov QWORD PTR [rdi+16], rax
	mov rax, QWORD PTR [r8+r9*4]
	mov rdx, QWORD PTR [rdi+16]
	mul rdx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov r10, r11
	mov r11, r12
	xor r12d, r12d
	mov r13, QWORD PTR [rdi+48]
	and r13, QWORD PTR [rdi]
	mov rax, QWORD PTR [rdi+56]
	and rax, QWORD PTR [rdi+8]
	add r13, rax
	xor r14d, r14d
	xor ebx, ebx
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi]
	mov rdx, QWORD PTR [rdi+48]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+8]
	mov rdx, QWORD PTR [rdi+56]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, r13
	mov rdx, QWORD PTR [rdi+80]
	mul rdx
	mov QWORD PTR [rdi+88], rax
	mov rax, QWORD PTR [r8+r9*4]
	mov rdx, QWORD PTR [rdi+88]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov r13, r14
	mov r14, rbx
	xor ebx, ebx
	add r8, 8
23:
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi+64]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+72]
	mul rbp
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8+r9*4]
	mov rdx, QWORD PTR [rdi+16]
	mul rdx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8]
	xor rax, QWORD PTR [rdi]
	mov rdx, QWORD PTR [rdi+48]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, QWORD PTR [r8+r9*1]
	xor rax, QWORD PTR [rdi+8]
	mov rdx, QWORD PTR [rdi+56]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, QWORD PTR [r8+r9*4]
	mov rdx, QWORD PTR [rdi+88]
	mul rdx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov QWORD PTR [r8-8], r10
	mov QWORD PTR [r8+r9*1-8], r13
	mov r10, r11
	mov r11, r12
	xor r12d, r12d
	mov r13, r14
	mov r14, rbx
	xor ebx, ebx
	add r8, 8
	cmp r8, r15
	jne 23b
	mov rax, QWORD PTR [r8-8]
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov rax, rdx
	xor rax, QWORD PTR [rdi+64]
	mov rcx, QWORD PTR [rdi+32]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8-8]
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov rax, rdx
	xor rax, QWORD PTR [rdi]
	mov rcx, QWORD PTR [rdi+48]
	mul rcx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov rax, QWORD PTR [r8+r9*1-8]
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov rax, rdx
	xor rax, QWORD PTR [rdi+72]
	mov rcx, QWORD PTR [rdi+40]
	mul rcx
	add r10, rax
	adc r11, rdx
	adc r12, 0
	mov rax, QWORD PTR [r8+r9*1-8]
	shr rax, 63
	xor edx, edx
	sub rdx, rax
	mov rax, rdx
	xor rax, QWORD PTR [rdi+8]
	mov rcx, QWORD PTR [rdi+56]
	mul rcx
	add r13, rax
	adc r14, rdx
	adc rbx, 0
	mov QWORD PTR [r8-8], r10
	mov QWORD PTR [r8+r9*1-8], r13
	mov rax, rdi
	add rax, r9
	add rax, r9
	add rax, r9
	add rax, r9
	add rax, r9
	sub r15, rax
	shr r15, 3
	sub r15, 1
	sub rsi, 1
	jne 21b
	sub rdi, 256
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	sub rdi, r9
	mov r13, r15
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
24:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 24b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, r13
	add r12, 1
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rax, QWORD PTR [r8+r13*8]
	shr rax, 63
	xor r15d, r15d
	sub r15, rax
	xor ebp, ebp
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	xor r14d, r14d
25:
	mov rax, QWORD PTR [r10+r14*8]
	and rax, r15
	add rbp, rbp
	adc rax, QWORD PTR [r8+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 25b
	xor ebp, ebp
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
26:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 26b
	xor r14d, r14d
27:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 27b
	xor ebp, ebp
	mov r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
28:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 28b
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, QWORD PTR [rbx+r13*8]
	shr rax, 63
	sub rax, 1
	mov rbp, rax
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
29:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 29b
	mov r11, r13
	shl r11, 4
	sub r11, r13
	add r11, 10
210:
	xor ebp, ebp
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	xor r14d, r14d
211:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [rbx+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 211b
	xor ebp, ebp
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
212:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 212b
	xor r14d, r14d
213:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 213b
	sub r11, 1
	jne 210b
	xor ebp, ebp
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
214:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 214b
	xor r14d, r14d
215:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 215b
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	xor eax, eax
	xor r14d, r14d
216:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 216b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov r12, r13
	add r12, 1
	xor ebp, ebp
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov r10, r9
	add r10, r10
	add r10, r10
	add r10, r10
	add r10, r9
	add r10, r10
	add r10, r9
	add r10, rdi
	add r10, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
217:
	add rbp, rbp
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 217b
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, QWORD PTR [rbx+r13*8]
	shr rax, 63
	xor ebp, ebp
	sub rbp, rax
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
218:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 218b
	mov rbx, r9
	add rbx, rbx
	add rbx, rbx
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	mov rax, QWORD PTR [rbx+r13*8]
	shr rax, 63
	sub rax, 1
	mov rbp, rax
	mov r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, r8
	add r8, r8
	add r8, r9
	add r8, rdi
	add r8, 256
	mov rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, rsi
	add rsi, rdi
	add rsi, 256
	xor r14d, r14d
219:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, rbp
	xor rax, rdx
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 219b
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	xor r14d, r14d
220:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 220b
	mov r12, r9
	shr r12, 3
	sub r12, 2
	mov rsi, r9
	add rsi, rsi
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rsi
	add rsi, r9
	add rsi, rdi
	add rsi, 256
	mov rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rbx
	add rbx, r9
	add rbx, rdi
	add rbx, 256
	xor r14d, r14d
221:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 221b
	ret
	.p2align 6
