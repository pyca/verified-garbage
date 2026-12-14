// The functions of `src/internal/vg_dsa_probable_prime_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	sub rsp, 56
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], rbx
	mov QWORD PTR [rsp+8], rbp
	mov QWORD PTR [rsp+16], r12
	mov QWORD PTR [rsp+24], r13
	mov QWORD PTR [rsp+32], r14
	mov QWORD PTR [rsp+40], r15
	mov QWORD PTR [rsp+48], r8
	mov r8, r9
	mov r9, rdx
	mov rsi, rdi
	add rdi, 28672
	mov r12, r8
	shr r12, 6
	mov eax, 4
	cmp r8, 257
	cmovb r12, rax
	mov QWORD PTR [rdi+48], r12
	xor eax, eax
	mov QWORD PTR [rdi+56], rax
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
	mov rax, r12
	add rax, 2
	shl rax, 3
	mov QWORD PTR [rdi+224], rax
	mov rax, rsi
	add rax, 26624
	mov QWORD PTR [rdi+128], rax
	mov rdx, r8
	shr rdx, 3
	mov rax, rdx
	mov r10d, 24
	cmp r8, 160
	cmove rax, r10
	mov QWORD PTR [rdi+136], rax
	mov QWORD PTR [rdi+144], rdx
	mov eax, 64
	mov edx, 128
	cmp r8, 2049
	cmovae rax, rdx
	mov QWORD PTR [rdi+152], rax
	mov eax, 25472
	mov edx, 25408
	cmp r8, 257
	cmovb rax, rdx
	mov rdx, rsi
	add rdx, rax
	mov QWORD PTR [rdi+160], rdx
	mov QWORD PTR [rdi+184], r9
	mov QWORD PTR [rdi+192], rcx
	xor eax, eax
	mov QWORD PTR [rdi+200], rax
	mov r8, QWORD PTR [rdi+64]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
20:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 20b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rsi, QWORD PTR [rdi+160]
	mov rcx, QWORD PTR [rdi+144]
	mov rbx, QWORD PTR [rdi+64]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
21:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 22f
	jmp 23f
22:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
23:
	test rdx, rdx
	jne 21b
	call {vg_rsa_keygen_trial}
	je 24f
	mov eax, 3
	mov QWORD PTR [rdi+232], rax
	jmp 25f
24:
	call {vg_dsa_prime_setup_adx}
	mov eax, 1
	mov QWORD PTR [rdi+160], rax
	xor eax, eax
	mov QWORD PTR [rdi+168], rax
26:
	mov rcx, QWORD PTR [rdi+192]
	mov rax, QWORD PTR [rdi+200]
	sub rcx, rax
	mov rax, QWORD PTR [rdi+136]
	cmp rcx, rax
	jb 27f
	mov r15, rdi
	mov rsi, QWORD PTR [rdi+184]
	mov rax, QWORD PTR [rdi+200]
	add rax, QWORD PTR [rdi+136]
	mov QWORD PTR [rdi+200], rax
	add rsi, rax
	mov rcx, QWORD PTR [rdi+144]
	sub rsi, rcx
	mov rdi, QWORD PTR [rdi+128]
	mov rdx, rcx
	shl rdx, 3
	sub rdx, 1
	and rdx, 7
	mov r8d, 127
	mov r9d, 128
	cmp rdx, 0
	mov r10d, 0
	cmove r8, r10
	mov r10d, 1
	cmove r9, r10
	cmp rdx, 1
	mov r10d, 1
	cmove r8, r10
	mov r10d, 2
	cmove r9, r10
	cmp rdx, 2
	mov r10d, 3
	cmove r8, r10
	mov r10d, 4
	cmove r9, r10
	cmp rdx, 3
	mov r10d, 7
	cmove r8, r10
	mov r10d, 8
	cmove r9, r10
	cmp rdx, 4
	mov r10d, 15
	cmove r8, r10
	mov r10d, 16
	cmove r9, r10
	cmp rdx, 5
	mov r10d, 31
	cmove r8, r10
	mov r10d, 32
	cmove r9, r10
	cmp rdx, 6
	mov r10d, 63
	cmove r8, r10
	mov r10d, 64
	cmove r9, r10
	or r8, r9
	xor r9d, r9d
	mov r10, rsi
	mov r11, rdi
	movzx eax, BYTE PTR [r10]
	and rax, r8
	or rax, r9
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
29:
	movzx eax, BYTE PTR [r10]
	mov BYTE PTR [r11], al
	add r10, 1
	add r11, 1
	sub rcx, 1
	jne 29b
	mov rdi, r15
	mov r8, QWORD PTR [rdi+104]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
210:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 210b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
211:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 212f
	jmp 213f
212:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
213:
	test rdx, rdx
	jne 211b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+120]
	mov r10, QWORD PTR [rdi+104]
	xor ebp, ebp
	xor r14d, r14d
214:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 214b
	mov rax, rbp
	and rax, 1
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
215:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 215b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor ebp, ebp
	xor r14d, r14d
216:
	add rbp, rbp
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb rbp, rbp
	add r14, 1
	cmp r14, r12
	jne 216b
	mov rax, rbp
	and rax, 1
	and rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	test rax, rax
	xor ecx, ecx
	sub rcx, rax
	mov QWORD PTR [rdi+240], rcx
	test rax, rax
	je 217f
	jmp 218f
217:
	mov rbx, rdi
	mov rcx, QWORD PTR [rdi+144]
	mov rdi, QWORD PTR [rdi+128]
	movzx eax, BYTE PTR [rdi]
	and rax, 127
	mov BYTE PTR [rdi], al
	movzx eax, BYTE PTR [rdi+rcx*1-1]
	or rax, 2
	mov BYTE PTR [rdi+rcx*1-1], al
	mov rdi, rbx
	mov r8, QWORD PTR [rdi+104]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
219:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 219b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
220:
	sub rdx, 1
	ror rax, 56
	movzx ebp, BYTE PTR [r14]
	add rax, rbp
	add r14, 1
	mov rbp, rdx
	and rbp, 7
	je 221f
	jmp 222f
221:
	mov rbp, rdx
	shr rbp, 3
	mov QWORD PTR [rbx+rbp*8], rax
	xor eax, eax
222:
	test rdx, rdx
	jne 220b
218:
	mov edx, 5
	mov ecx, 5
	mov r8d, 4
	call {vg_rsa_mont_mul_adx}
	mov rax, QWORD PTR [rdi+48]
	mov rcx, 208
	imul rcx, rax
	add rcx, 656
	add rcx, rdi
	mov QWORD PTR [rcx], rbx
	mov rbx, rdi
	mov rsi, rax
	mov rdx, 28
	imul rsi, rdx
	add rsi, 88
	call {vg_miller_rabin_round_ifma}
	mov rdi, rbx
	mov eax, eax
	xor ecx, ecx
	sub rcx, rax
	mov QWORD PTR [rdi+176], rcx
	mov rax, QWORD PTR [rdi+48]
	mov rcx, 208
	imul rcx, rax
	add rcx, 656
	add rcx, rdi
	mov rbx, QWORD PTR [rcx]
	mov ecx, 3
	mov rax, QWORD PTR [rdi+176]
	test rax, rax
	je 223f
	mov rax, QWORD PTR [rdi+160]
	add rax, 1
	mov QWORD PTR [rdi+160], rax
	mov rdx, QWORD PTR [rdi+240]
	and rdx, 1
	add rdx, QWORD PTR [rdi+168]
	mov QWORD PTR [rdi+168], rdx
	cmp rax, 17
	sbb rcx, rcx
	cmp rdx, QWORD PTR [rdi+152]
	sbb rax, rax
	or rcx, rax
	and rcx, 3
	add rcx, 1
223:
	mov QWORD PTR [rdi+232], rcx
	jmp 28f
27:
	xor eax, eax
	mov QWORD PTR [rdi+232], rax
28:
	mov rax, QWORD PTR [rdi+232]
	cmp rax, 4
	je 26b
25:
	mov rax, QWORD PTR [rdi+200]
	mov r8, QWORD PTR [rsp+48]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rdi+232]
	mov rcx, rax
	shr rcx, 1
	sub rax, rcx
	mov rbx, QWORD PTR [rsp]
	mov rbp, QWORD PTR [rsp+8]
	mov r12, QWORD PTR [rsp+16]
	mov r13, QWORD PTR [rsp+24]
	mov r14, QWORD PTR [rsp+32]
	mov r15, QWORD PTR [rsp+40]
	add rsp, 56
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
