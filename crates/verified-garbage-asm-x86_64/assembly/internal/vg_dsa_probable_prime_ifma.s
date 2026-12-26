// The functions of `src/internal/vg_dsa_probable_prime_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_dsa_probable_prime_ifma:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	sub rsp, 56
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], rbx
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
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 22f
	jmp 23f
22:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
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
	call {vg_ffdh_witness_cut}
	mov rdi, r15
	mov r8, QWORD PTR [rdi+104]
	mov r12, QWORD PTR [rdi+48]
	xor eax, eax
	xor r14d, r14d
29:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 29b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
210:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 211f
	jmp 212f
211:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
212:
	test rdx, rdx
	jne 210b
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+120]
	mov r10, QWORD PTR [rdi+104]
	xor r15d, r15d
	xor r14d, r14d
213:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 213b
	mov rax, r15
	and rax, 1
	mov QWORD PTR [rdi+240], rax
	mov r12, QWORD PTR [rdi+48]
	mov rsi, QWORD PTR [rdi+104]
	mov rbx, QWORD PTR [rdi+88]
	xor r14d, r14d
214:
	mov rax, QWORD PTR [rsi+r14*8]
	mov QWORD PTR [rbx+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 214b
	mov rbx, QWORD PTR [rdi+88]
	mov rax, QWORD PTR [rbx]
	or rax, 1
	mov QWORD PTR [rbx], rax
	mov r12, QWORD PTR [rdi+48]
	mov rbx, QWORD PTR [rdi+88]
	mov r10, QWORD PTR [rdi+64]
	xor r15d, r15d
	xor r14d, r14d
215:
	add r15, r15
	mov rax, QWORD PTR [rbx+r14*8]
	sbb rax, QWORD PTR [r10+r14*8]
	sbb r15, r15
	add r14, 1
	cmp r14, r12
	jne 215b
	mov rax, r15
	and rax, 1
	and rax, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+240], rax
	test rax, rax
	xor ecx, ecx
	sub rcx, rax
	mov QWORD PTR [rdi+240], rcx
	test rax, rax
	je 216f
	jmp 217f
216:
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
218:
	mov QWORD PTR [r8+r14*8], rax
	add r14, 1
	cmp r14, r12
	jne 218b
	mov QWORD PTR [r8+r12*8], rax
	mov QWORD PTR [r8+r12*8+8], rax
	mov rsi, QWORD PTR [rdi+128]
	mov rcx, QWORD PTR [rdi+144]
	mov rbx, QWORD PTR [rdi+104]
	xor eax, eax
	mov rdx, rcx
	mov r14, rsi
219:
	sub rdx, 1
	ror rax, 56
	movzx esi, BYTE PTR [r14]
	add rax, rsi
	add r14, 1
	mov rsi, rdx
	and rsi, 7
	je 220f
	jmp 221f
220:
	mov rsi, rdx
	shr rsi, 3
	mov QWORD PTR [rbx+rsi*8], rax
	xor eax, eax
221:
	test rdx, rdx
	jne 219b
217:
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
	je 222f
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
222:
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
	mov r12, QWORD PTR [rsp+16]
	mov r13, QWORD PTR [rsp+24]
	mov r14, QWORD PTR [rsp+32]
	mov r15, QWORD PTR [rsp+40]
	add rsp, 56
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
	.p2align 6
