// The functions of `src/rsa.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_rsa_public_precompute:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	mov QWORD PTR [r8], rbx
	mov QWORD PTR [r8+8], rbp
	mov QWORD PTR [r8+16], r12
	mov QWORD PTR [r8+24], r13
	mov QWORD PTR [r8+32], r14
	mov QWORD PTR [r8+40], r15
	mov QWORD PTR [r8+128], rdi
	mov QWORD PTR [r8+136], rdx
	mov QWORD PTR [r8+144], rcx
	mov rdi, r8
	movzx eax, BYTE PTR [rdx]
	cmp rax, 1
	sbb r8, r8
	movzx eax, BYTE PTR [rdx+rcx*1-1]
	and rax, 1
	cmp rax, 1
	sbb rsi, rsi
	or r8, rsi
	mov rsi, rcx
	sub rsi, 64
	ror rsi, 56
	movzx eax, BYTE PTR [rdx]
	add rsi, rax
	cmp rsi, 128
	sbb rsi, rsi
	or r8, rsi
	test r8, r8
	jne 20f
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
	mov rax, rcx
	and rax, 7
	cmp rax, 0
	je 22f
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
24:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 25f
	jmp 26f
25:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
26:
	test rdx, rdx
	jne 24b
	jmp 23f
22:
	mov r14, rsi
	add r14, rcx
	xor edx, edx
27:
	sub r14, 8
	mov rax, QWORD PTR [r14]
	bswap rax
	mov QWORD PTR [rbx+rdx*1], rax
	add rdx, 8
	cmp rdx, rcx
	jne 27b
23:
	mov r10, rbx
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rbx]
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
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 28f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 210f
211:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 211b
210:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
212:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 212b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	mov QWORD PTR [rdi+208], rcx
213:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
214:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 214b
	xor eax, eax
	add r15, r15
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	xor r15d, r15d
	xor r14d, r14d
215:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 215b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
216:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 216b
	mov rcx, QWORD PTR [rdi+208]
	sub rcx, 1
	mov QWORD PTR [rdi+208], rcx
	jne 213b
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
217:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call {vg_rsa_mont_mul}
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 217b
	jmp 29f
28:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
218:
	xor eax, eax
	add r15, r15
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 218b
	mov rsi, QWORD PTR [r10+r12*8-8]
	mov rdx, rsi
	xor rdx, -1
	mov rax, -1
	xor ecx, ecx
	mov r13d, 64
219:
	add rax, rax
	adc rdx, rdx
	sbb r11, r11
	mov r14, rdx
	sub r14, rsi
	sbb r15, r15
	xor r15, -1
	or r15, r11
	test r15, r15
	cmovne rdx, r14
	add rcx, rcx
	sub rcx, r15
	sub r13, 1
	jne 219b
	mov QWORD PTR [r8], rcx
	mov rcx, QWORD PTR [rdi+48]
	shr rcx, 2
	mov QWORD PTR [rdi+208], rcx
220:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov r11, QWORD PTR [rdi+88]
	mov rsi, QWORD PTR [r10+r12*8-8]
	mov rdx, QWORD PTR [rbx+r12*8-8]
	mov rax, QWORD PTR [rbx+r12*8-16]
	mov r9, rsi
	sub r9, rdx
	cmp r9, 1
	sbb r9, r9
	mov r13, r9
	xor r13, -1
	and rdx, r13
	mov r14, rax
	mov r13, rdx
	mov rax, QWORD PTR [r11]
	mul r13
	add rax, r14
	adc rdx, r13
	mov rcx, rdx
	add rcx, 1
	mov r13, rax
	mov rax, rcx
	mul rsi
	sub r14, rax
	cmp r13, r14
	sbb r15, r15
	add rcx, r15
	and r15, rsi
	add r14, r15
	mov r15, rsi
	sub r15, 1
	cmp r15, r14
	adc rcx, 0
	or rcx, r9
	mov rax, QWORD PTR [r10+r12*8-16]
	mul rcx
	mov r9, rax
	mov rsi, rdx
	mov rax, QWORD PTR [r10+r12*8-8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r13, QWORD PTR [rbx+r12*8-24]
	sub r13, r9
	mov r14, QWORD PTR [rbx+r12*8-16]
	sbb r14, rax
	mov r15, QWORD PTR [rbx+r12*8-8]
	sbb r15, rdx
	mov rsi, r15
	add rsi, rsi
	sbb rsi, rsi
	add rcx, rsi
	mov rax, QWORD PTR [r10+r12*8-16]
	and rax, rsi
	mov rdx, QWORD PTR [r10+r12*8-8]
	and rdx, rsi
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov rsi, r15
	add rsi, rsi
	sbb rsi, rsi
	add rcx, rsi
	mov rax, QWORD PTR [r10+r12*8-16]
	and rax, rsi
	mov rdx, QWORD PTR [r10+r12*8-8]
	and rdx, rsi
	add r13, rax
	adc r14, rdx
	adc r15, 0
	mov rax, QWORD PTR [r10]
	mul rcx
	mov r9, rdx
	xor edx, edx
	sub rdx, rax
	mov QWORD PTR [r8], rdx
	sbb r15, r15
	mov r14d, 1
221:
	mov rax, QWORD PTR [r10+r14*8]
	mul rcx
	add rax, r9
	adc rdx, 0
	mov r9, rdx
	mov rdx, QWORD PTR [rbx+r14*8-8]
	add r15, r15
	sbb rdx, rax
	sbb r15, r15
	mov QWORD PTR [r8+r14*8], rdx
	add r14, 1
	cmp r14, r12
	jne 221b
	mov rdx, QWORD PTR [rbx+r12*8-8]
	add r15, r15
	sbb rdx, r9
	mov QWORD PTR [r8+r12*8], rdx
	mov rax, QWORD PTR [r8+r12*8]
	add rax, rax
	sbb r11, r11
	xor r15d, r15d
	xor r14d, r14d
222:
	mov rax, QWORD PTR [r10+r14*8]
	and rax, r11
	add r15, r15
	adc rax, QWORD PTR [r8+r14*8]
	sbb r15, r15
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 222b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	mov rsi, r8
	xor r14d, r14d
223:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 223b
	mov rcx, QWORD PTR [rdi+208]
	sub rcx, 1
	mov QWORD PTR [rdi+208], rcx
	jne 220b
	mov eax, 2
	mov QWORD PTR [rdi+208], rax
224:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call {vg_rsa_mont_mul}
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 224b
29:
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+64]
	mov rbx, QWORD PTR [rdi+128]
	xor r14d, r14d
225:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 225b
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	add rbx, rax
	mov rsi, QWORD PTR [rdi+96]
	xor r14d, r14d
226:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 226b
	mov eax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	jmp 21f
20:
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	add rcx, 7
	shr rcx, 3
	add rcx, rcx
	add rcx, rcx
	add rcx, rcx
	add rcx, rcx
	xor eax, eax
227:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 227b
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
21:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_public_precompute_adx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	push rbx
	mov QWORD PTR [r8], rbx
	mov QWORD PTR [r8+8], rbp
	mov QWORD PTR [r8+16], r12
	mov QWORD PTR [r8+24], r13
	mov QWORD PTR [r8+32], r14
	mov QWORD PTR [r8+40], r15
	mov QWORD PTR [r8+128], rdi
	mov QWORD PTR [r8+136], rdx
	mov QWORD PTR [r8+144], rcx
	mov rdi, r8
	movzx eax, BYTE PTR [rdx]
	cmp rax, 1
	sbb r8, r8
	movzx eax, BYTE PTR [rdx+rcx*1-1]
	and rax, 1
	cmp rax, 1
	sbb rsi, rsi
	or r8, rsi
	mov rsi, rcx
	sub rsi, 64
	ror rsi, 56
	movzx eax, BYTE PTR [rdx]
	add rsi, rax
	cmp rsi, 128
	sbb rsi, rsi
	or r8, rsi
	test r8, r8
	jne 20f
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
	mov rax, rcx
	and rax, 7
	cmp rax, 0
	je 22f
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
24:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 25f
	jmp 26f
25:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
26:
	test rdx, rdx
	jne 24b
	jmp 23f
22:
	mov r14, rsi
	add r14, rcx
	xor edx, edx
27:
	sub r14, 8
	mov rax, QWORD PTR [r14]
	bswap rax
	mov QWORD PTR [rbx+rdx*1], rax
	add rdx, 8
	cmp rdx, rcx
	jne 27b
23:
	mov r10, rbx
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rbx]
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
	mov rax, QWORD PTR [r10+r12*8-8]
	shr rax, 63
	xor rax, 1
	mov rcx, r12
	and rcx, 3
	or rax, rcx
	je 28f
	mov rax, QWORD PTR [r10+r12*8-8]
	mov edx, 1
	mov ecx, 64
	cmp rax, 1
	je 210f
211:
	shr rax, 1
	add rdx, rdx
	sub rcx, 1
	cmp rax, 1
	jne 211b
210:
	mov QWORD PTR [rdi+208], rcx
	mov rcx, r12
	sub rcx, 1
	mov r8, QWORD PTR [rdi+96]
	xor eax, eax
	xor r14d, r14d
212:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 212b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov QWORD PTR [r8+rcx*8], rdx
	mov rcx, QWORD PTR [rdi+208]
	add rcx, QWORD PTR [rdi+48]
	mov QWORD PTR [rdi+208], rcx
213:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
214:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	adc rax, rax
	mov QWORD PTR [r8+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 214b
	xor eax, eax
	add r15, r15
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
	xor r15d, r15d
	xor r14d, r14d
215:
	add r15, r15
	mov rax, QWORD PTR [r8+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	mov QWORD PTR [rsi+r14*8], rax
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 215b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	sbb rax, 0
	sbb r15, r15
	xor r14d, r14d
216:
	mov rax, QWORD PTR [r8+r14*8]
	mov rdx, QWORD PTR [rsi+r14*8]
	xor rax, rdx
	and rax, r15
	xor rax, rdx
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 216b
	mov rcx, QWORD PTR [rdi+208]
	sub rcx, 1
	mov QWORD PTR [rdi+208], rcx
	jne 213b
	mov eax, 6
	mov QWORD PTR [rdi+208], rax
217:
	mov edx, 4
	mov ecx, 4
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+208]
	sub rax, 1
	mov QWORD PTR [rdi+208], rax
	jne 217b
	jmp 29f
28:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	mov r8, QWORD PTR [rdi+88]
	xor r15d, r15d
	xor r14d, r14d
218:
	xor eax, eax
	add r15, r15
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 218b
	mov r8, rbx
	mov rbx, QWORD PTR [rdi+80]
	mov rsi, r8
	xor r14d, r14d
219:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 219b
	mov rbx, QWORD PTR [rdi+96]
	mov r8, QWORD PTR [rdi+88]
	mov rsi, QWORD PTR [r10+r12*8-8]
	mov rcx, rsi
	xor rcx, -1
	mov rdx, rcx
	mulx r14, rax, rsi
	add r14, rsi
	xor r14, -1
	mov rdx, r14
	mulx r11, rax, rcx
	add r14, r11
	add rcx, r14
	mov rdx, rcx
	mulx r14, rax, rsi
	add r14, rsi
	xor r14, -1
	mov rdx, r14
	mulx r11, rax, rcx
	add r14, r11
	add rcx, r14
	mov rdx, rcx
	mulx r14, rax, rsi
	add r14, rsi
	xor r14, -1
	mov rdx, r14
	mulx r11, rax, rcx
	add r14, r11
	add rcx, r14
	mov rdx, rcx
	mulx r14, rax, rsi
	add r14, rsi
	xor r14, -1
	mov rdx, r14
	mulx r11, rax, rcx
	add r14, r11
	add rcx, r14
	mov rdx, rcx
	mulx r14, rax, rsi
	add r14, rsi
	xor r14, -1
	mov rdx, r14
	mulx r11, rax, rcx
	add r14, r11
	add rcx, r14
	mov rdx, rcx
	mulx r14, rax, rsi
	add r14, rsi
	xor r14, -1
	mov rdx, r14
	mulx r11, rax, rcx
	add r14, r11
	add rcx, r14
220:
	mov rdx, rcx
	mulx r14, rax, rsi
	add r14, rsi
	sbb rax, rax
	add rcx, rax
	test rax, rax
	jne 220b
221:
	mov rdx, rcx
	add rdx, 1
	sbb r11, r11
	mulx r14, rax, rsi
	add r14, rsi
	sbb rax, rax
	or rax, r11
	xor rax, -1
	sub rcx, rax
	test rax, rax
	jne 221b
	mov QWORD PTR [r8], rcx
	mov rcx, QWORD PTR [rdi+48]
	mov QWORD PTR [rdi+208], rcx
222:
	mov rbx, QWORD PTR [rdi+96]
	mov r10, QWORD PTR [rdi+64]
	mov r8, QWORD PTR [rdi+80]
	mov r12, QWORD PTR [rdi+48]
	mov r11, QWORD PTR [rdi+88]
	mov rsi, QWORD PTR [r10+r12*8-8]
	mov rdx, QWORD PTR [rbx+r12*8-8]
	mov rax, QWORD PTR [rbx+r12*8-16]
	mov r9, rsi
	sub r9, rdx
	cmp r9, 1
	sbb r9, r9
	mov r13, r9
	xor r13, -1
	and rdx, r13
	mov r14, rax
	mov r13, rdx
	mov rax, QWORD PTR [r11]
	mul r13
	add rax, r14
	adc rdx, r13
	mov rcx, rdx
	add rcx, 1
	mov r13, rax
	mov rax, rcx
	mul rsi
	sub r14, rax
	cmp r13, r14
	sbb r15, r15
	add rcx, r15
	and r15, rsi
	add r14, r15
	mov r15, rsi
	sub r15, 1
	cmp r15, r14
	adc rcx, 0
	or rcx, r9
	mov rax, QWORD PTR [r10+r12*8-16]
	mul rcx
	mov r9, rax
	mov rsi, rdx
	mov rax, QWORD PTR [r10+r12*8-8]
	mul rcx
	add rax, rsi
	adc rdx, 0
	mov r13, QWORD PTR [rbx+r12*8-24]
	sub r13, r9
	mov r14, QWORD PTR [rbx+r12*8-16]
	sbb r14, rax
	mov r15, QWORD PTR [rbx+r12*8-8]
	sbb r15, rdx
	mov r11, r15
	add r11, r11
	jb 223f
	jmp 224f
223:
	sub rcx, 1
	add r13, QWORD PTR [r10+r12*8-16]
	adc r14, QWORD PTR [r10+r12*8-8]
	adc r15, 0
224:
	mov r11, r15
	add r11, r11
	jb 225f
	jmp 226f
225:
	sub rcx, 1
	add r13, QWORD PTR [r10+r12*8-16]
	adc r14, QWORD PTR [r10+r12*8-8]
	adc r15, 0
226:
	mov rdx, rcx
	mov rsi, QWORD PTR [rdi+80]
	xor r8d, r8d
	xor r9d, r9d
	xor r14d, r14d
	xor r15d, r15d
	mov rax, r12
	and rax, 31
	je 227f
	mov rax, r12
	and rax, 15
	je 229f
231:
	xor rcx, rcx
	add r14, r14
	mulx rax, r11, QWORD PTR [rsi+r15*8]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+8]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+8]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+8], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+16]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+16]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+16], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+24]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+24]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+24], r13
	adox r9, rcx
	sbb r14, r14
	add r15, 4
	cmp r15, r12
	jne 231b
	jmp 230f
229:
232:
	xor rcx, rcx
	add r14, r14
	mulx rax, r11, QWORD PTR [rsi+r15*8]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+8]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+8]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+8], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+16]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+16]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+16], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+24]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+24]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+24], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+32]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+32]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+32], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+40]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+40]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+40], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+48]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+48]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+48], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+56]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+56]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+56], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+64]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+64]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+64], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+72]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+72]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+72], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+80]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+80]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+80], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+88]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+88]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+88], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+96]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+96]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+96], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+104]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+104]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+104], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+112]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+112]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+112], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+120]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+120]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+120], r13
	adox r9, rcx
	sbb r14, r14
	add r15, 16
	cmp r15, r12
	jne 232b
230:
	jmp 228f
227:
233:
	xor rcx, rcx
	add r14, r14
	mulx rax, r11, QWORD PTR [rsi+r15*8]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+8]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+8]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+8], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+16]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+16]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+16], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+24]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+24]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+24], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+32]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+32]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+32], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+40]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+40]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+40], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+48]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+48]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+48], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+56]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+56]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+56], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+64]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+64]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+64], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+72]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+72]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+72], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+80]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+80]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+80], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+88]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+88]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+88], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+96]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+96]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+96], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+104]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+104]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+104], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+112]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+112]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+112], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+120]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+120]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+120], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+128]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+128]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+128], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+136]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+136]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+136], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+144]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+144]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+144], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+152]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+152]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+152], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+160]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+160]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+160], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+168]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+168]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+168], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+176]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+176]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+176], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+184]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+184]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+184], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+192]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+192]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+192], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+200]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+200]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+200], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+208]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+208]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+208], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+216]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+216]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+216], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+224]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+224]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+224], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+232]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+232]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+232], r13
	mulx rax, r11, QWORD PTR [rsi+r15*8+240]
	adox r11, r9
	mov r13, QWORD PTR [rbx+r15*8+240]
	adcx r8, r11
	mov QWORD PTR [rbx+r15*8+240], r8
	mulx r9, r11, QWORD PTR [rsi+r15*8+248]
	adox r11, rax
	mov r8, QWORD PTR [rbx+r15*8+248]
	adcx r13, r11
	mov QWORD PTR [rbx+r15*8+248], r13
	adox r9, rcx
	sbb r14, r14
	add r15, 32
	cmp r15, r12
	jne 233b
228:
	xor rcx, rcx
	add r14, r14
	adcx r8, r9
	sub r8, rdx
	mov QWORD PTR [rbx+r12*8], r8
	mov rax, QWORD PTR [rbx+r12*8]
	add rax, rax
	jb 234f
	jmp 235f
234:
	mov r8, rbx
	mov rax, QWORD PTR [r8+r12*8]
	add rax, rax
	sbb r11, r11
	xor r15d, r15d
	xor r14d, r14d
236:
	mov rax, QWORD PTR [r10+r14*8]
	and rax, r11
	add r15, r15
	adc rax, QWORD PTR [r8+r14*8]
	sbb r15, r15
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 236b
	mov rax, QWORD PTR [r8+r12*8]
	add r15, r15
	adc rax, 0
	mov QWORD PTR [r8+r12*8], rax
235:
	mov rcx, QWORD PTR [rdi+208]
	sub rcx, 1
	mov QWORD PTR [rdi+208], rcx
	jne 222b
29:
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+64]
	mov rbx, QWORD PTR [rdi+128]
	xor r14d, r14d
237:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 237b
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	add rbx, rax
	mov rsi, QWORD PTR [rdi+96]
	xor r14d, r14d
238:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 238b
	mov eax, 1
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
	jmp 21f
20:
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	add rcx, 7
	shr rcx, 3
	add rcx, rcx
	add rcx, rcx
	add rcx, rcx
	add rcx, rcx
	xor eax, eax
239:
	mov BYTE PTR [rsi], al
	add rsi, 1
	sub rcx, 1
	jne 239b
	mov rbx, QWORD PTR [rdi]
	mov r12, QWORD PTR [rdi+16]
	mov r13, QWORD PTR [rdi+24]
	mov r14, QWORD PTR [rdi+32]
	mov r15, QWORD PTR [rdi+40]
21:
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_private_precompute:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 40
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+80]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_rsa_mont_mul}
	mov QWORD PTR [rsp+32], rax
	call {vg_rsa_private_precompute_shared}
	add rsp, 40
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 48
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 48
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_private_precompute_adx:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 40
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+80]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+88]
	mov QWORD PTR [rsp+24], rax
	lea rax, {vg_rsa_mont_mul_adx}
	mov QWORD PTR [rsp+32], rax
	call {vg_rsa_private_precompute_shared}
	add rsp, 40
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 48
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 48
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_crt_values:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 104
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+72], rax
	call {vg_rsa_crt_values_body}
	add rsp, 104
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, -128
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+112], xmm0
	movdqu XMMWORD PTR [rsp+96], xmm0
	movdqu XMMWORD PTR [rsp+80], xmm0
	movdqu XMMWORD PTR [rsp+64], xmm0
	movdqu XMMWORD PTR [rsp+48], xmm0
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	sub rsp, -128
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_recover_primes_det:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 72
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+96]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+104]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+112]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+120]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+40], rax
	call {vg_rsa_recover_primes_det_body}
	add rsp, 72
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 88
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 88
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6

vg_rsa_check_key:
	.cfi_startproc
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset rbp, -16
	mov rbp, rsp
	.cfi_def_cfa_register rbp
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 8
	test byte ptr [rsp], 0
	sub rsp, 104
	test byte ptr [rsp], 0
	mov rax, QWORD PTR [rsp+128]
	mov QWORD PTR [rsp], rax
	mov rax, QWORD PTR [rsp+136]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+144]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+152]
	mov QWORD PTR [rsp+24], rax
	mov rax, QWORD PTR [rsp+160]
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+168]
	mov QWORD PTR [rsp+40], rax
	mov rax, QWORD PTR [rsp+176]
	mov QWORD PTR [rsp+48], rax
	mov rax, QWORD PTR [rsp+184]
	mov QWORD PTR [rsp+56], rax
	mov rax, QWORD PTR [rsp+192]
	mov QWORD PTR [rsp+64], rax
	mov rax, QWORD PTR [rsp+200]
	mov QWORD PTR [rsp+72], rax
	mov rax, QWORD PTR [rsp+208]
	mov QWORD PTR [rsp+80], rax
	mov rax, QWORD PTR [rsp+216]
	mov QWORD PTR [rsp+88], rax
	call {vg_rsa_check_key_body}
	add rsp, 104
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	sub rsp, 120
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 120
	add rsp, 8
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	add rsp, 8
	pop rbp
	.cfi_def_cfa rsp, 8
	.cfi_restore rbp
	ret
	.cfi_endproc
	.p2align 6
