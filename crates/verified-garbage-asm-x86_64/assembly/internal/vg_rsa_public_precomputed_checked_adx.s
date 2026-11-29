// The functions of `src/internal/vg_rsa_public_precomputed_checked_adx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_public_precomputed_checked_adx:
	xor r11d, r11d
	xor r10d, r10d
20:
	ror r11, 56
	movzx eax, BYTE PTR [r8+r10*1]
	add r11, rax
	mov rax, r11
	shr rax, 33
	cmp rax, 1
	sbb rax, rax
	and r11, rax
	xor rax, -1
	shr rax, 30
	or r11, rax
	add r10, 1
	cmp r10, r9
	jne 20b
	mov rax, r11
	shr rax, 33
	mov r10, r11
	and r10, 1
	xor r10, 1
	or rax, r10
	cmp r11, 3
	sbb r10, r10
	or rax, r10
	test rax, rax
	jne 21f
	mov r11, QWORD PTR [rsp+24]
	mov QWORD PTR [r11], rbx
	mov QWORD PTR [r11+8], rbp
	mov QWORD PTR [r11+16], r12
	mov QWORD PTR [r11+24], r13
	mov QWORD PTR [r11+32], r14
	mov QWORD PTR [r11+40], r15
	mov QWORD PTR [r11+128], rdi
	mov QWORD PTR [r11+136], rdx
	mov QWORD PTR [r11+144], rsi
	mov QWORD PTR [r11+152], r8
	mov QWORD PTR [r11+160], r9
	mov rax, QWORD PTR [rsp+8]
	mov QWORD PTR [r11+168], rax
	mov rdi, r11
	mov rcx, QWORD PTR [rdi+144]
	mov r12, rcx
	add r12, 7
	shr r12, 3
	mov QWORD PTR [rdi+48], r12
	mov rax, r12
	add rax, 2
	add rax, rax
	add rax, rax
	add rax, rax
	mov rdx, rdi
	add rdx, 256
	mov QWORD PTR [rdi+64], rdx
	add rdx, rax
	mov QWORD PTR [rdi+72], rdx
	add rdx, rax
	mov QWORD PTR [rdi+80], rdx
	add rdx, rax
	mov QWORD PTR [rdi+88], rdx
	add rdx, rax
	mov QWORD PTR [rdi+96], rdx
	add rdx, rax
	mov QWORD PTR [rdi+104], rdx
	add rdx, rax
	mov QWORD PTR [rdi+112], rdx
	add rdx, rax
	mov QWORD PTR [rdi+120], rdx
	add rdx, rax
	mov rsi, QWORD PTR [rdi+136]
	mov rbx, QWORD PTR [rdi+64]
	xor r14d, r14d
23:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 23b
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	add rsi, rax
	mov rbx, QWORD PTR [rdi+96]
	xor r14d, r14d
24:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 24b
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	mov rax, r12
	and rax, 7
	cmp rax, 0
	je 25f
	xor r14d, r14d
27:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 27b
	jmp 26f
25:
	xor r14d, r14d
28:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov rax, QWORD PTR [rbx+r14*8+8]
	sbb rax, QWORD PTR [r10+r14*8+8]
	mov rax, QWORD PTR [rbx+r14*8+16]
	sbb rax, QWORD PTR [r10+r14*8+16]
	mov rax, QWORD PTR [rbx+r14*8+24]
	sbb rax, QWORD PTR [r10+r14*8+24]
	mov rax, QWORD PTR [rbx+r14*8+32]
	sbb rax, QWORD PTR [r10+r14*8+32]
	mov rax, QWORD PTR [rbx+r14*8+40]
	sbb rax, QWORD PTR [r10+r14*8+40]
	mov rax, QWORD PTR [rbx+r14*8+48]
	sbb rax, QWORD PTR [r10+r14*8+48]
	mov rax, QWORD PTR [rbx+r14*8+56]
	sbb rax, QWORD PTR [r10+r14*8+56]
	sbb rbp, rbp
	add r14, 8
	cmp r14, r12
	jne 28b
26:
	mov rax, QWORD PTR [r10]
	and rax, 1
	and rax, rbp
	mov rdx, QWORD PTR [r10+r12*8-8]
	cmp rdx, 1
	sbb rdx, rdx
	add rdx, 1
	and rax, rdx
	test rax, rax
	je 29f
	mov rsi, QWORD PTR [rdi+168]
	mov rcx, QWORD PTR [rdi+144]
	mov rbx, QWORD PTR [rdi+72]
	mov rax, rcx
	and rax, 7
	cmp rax, 0
	je 211f
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
213:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 214f
	jmp 215f
214:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
215:
	test rdx, rdx
	jne 213b
	jmp 212f
211:
	mov r14, rsi
	add r14, rcx
	xor edx, edx
216:
	sub r14, 8
	mov rax, QWORD PTR [r14]
	bswap rax
	mov QWORD PTR [rbx+rdx*1], rax
	add rdx, 8
	cmp rdx, rcx
	jne 216b
212:
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+72]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	mov rax, r12
	and rax, 7
	cmp rax, 0
	je 217f
	xor r14d, r14d
219:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 219b
	jmp 218f
217:
	xor r14d, r14d
220:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov rax, QWORD PTR [rbx+r14*8+8]
	sbb rax, QWORD PTR [r10+r14*8+8]
	mov rax, QWORD PTR [rbx+r14*8+16]
	sbb rax, QWORD PTR [r10+r14*8+16]
	mov rax, QWORD PTR [rbx+r14*8+24]
	sbb rax, QWORD PTR [r10+r14*8+24]
	mov rax, QWORD PTR [rbx+r14*8+32]
	sbb rax, QWORD PTR [r10+r14*8+32]
	mov rax, QWORD PTR [rbx+r14*8+40]
	sbb rax, QWORD PTR [r10+r14*8+40]
	mov rax, QWORD PTR [rbx+r14*8+48]
	sbb rax, QWORD PTR [r10+r14*8+48]
	mov rax, QWORD PTR [rbx+r14*8+56]
	sbb rax, QWORD PTR [r10+r14*8+56]
	sbb rbp, rbp
	add r14, 8
	cmp r14, r12
	jne 220b
218:
	mov QWORD PTR [rdi+176], rbp
	mov rbx, QWORD PTR [r10]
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
	mov QWORD PTR [rdi+56], r15
	mov edx, 1
	xor ecx, ecx
	mov r8, QWORD PTR [rdi+120]
	xor eax, eax
	xor r14d, r14d
221:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 221b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	call {vg_rsa_public_exp_adx}
	mov rbx, QWORD PTR [rdi+112]
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov r15, QWORD PTR [rdi+176]
	mov rax, rcx
	and rax, 7
	cmp rax, 0
	je 222f
	xor edx, edx
	mov r14, rsi
	add r14, rcx
224:
	mov rbp, rdx
	and rbp, 7
	je 225f
	jmp 226f
225:
	mov rbp, rdx
	shr rbp, 3
	mov rax, QWORD PTR [rbx+rbp*8]
	and rax, r15
226:
	sub r14, 1
	mov BYTE PTR [r14], al
	shr rax, 8
	add rdx, 1
	cmp rdx, rcx
	jne 224b
	jmp 223f
222:
	mov r14, rsi
	add r14, rcx
	xor edx, edx
227:
	mov rax, QWORD PTR [rbx+rdx*1]
	and rax, r15
	bswap rax
	sub r14, 8
	mov QWORD PTR [r14], rax
	add rdx, 8
	cmp rdx, rcx
	jne 227b
223:
	mov rax, QWORD PTR [rdi+176]
	and rax, 1
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	jmp 210f
29:
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	xor eax, eax
228:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 228b
	mov rbx, QWORD PTR [rdi]
	mov rbp, QWORD PTR [rdi+8]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
210:
	jmp 22f
21:
	xor eax, eax
	mov r10, rdi
	mov r11, rsi
229:
	mov BYTE PTR [r10], al
	add r10, 1
	sub r11, 1
	jne 229b
22:
	ret
	.p2align 6
