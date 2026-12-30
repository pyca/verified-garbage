// The functions of `src/cmac_triple_des.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_triple_des_stream_init:
	push rbp
	mov rbp, rsp
	push rbx
	add rsp, -128
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	xor eax, eax
	mov QWORD PTR [rdi+400], rax
	mov rax, rdi
	mov rdi, rsi
	mov rsi, rdx
	mov rdx, rax
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], r12
	mov QWORD PTR [rcx+16], r13
	mov QWORD PTR [rcx+24], r14
	mov QWORD PTR [rcx+32], r15
	mov rax, QWORD PTR [rdi]
	bswap rax
	mov r15, rdx
	add r15, 0
	call {vg_triple_des_key_schedule}
	mov rax, QWORD PTR [rdi+8]
	bswap rax
	mov r15, rdx
	add r15, 128
	call {vg_triple_des_key_schedule}
	cmp rsi, 16
	je 20f
	mov rax, QWORD PTR [rdi+16]
	bswap rax
	mov r15, rdx
	add r15, 256
	call {vg_triple_des_key_schedule}
	jmp 21f
20:
	mov rax, QWORD PTR [rdx]
	mov QWORD PTR [rdx+256], rax
	mov rax, QWORD PTR [rdx+8]
	mov QWORD PTR [rdx+264], rax
	mov rax, QWORD PTR [rdx+16]
	mov QWORD PTR [rdx+272], rax
	mov rax, QWORD PTR [rdx+24]
	mov QWORD PTR [rdx+280], rax
	mov rax, QWORD PTR [rdx+32]
	mov QWORD PTR [rdx+288], rax
	mov rax, QWORD PTR [rdx+40]
	mov QWORD PTR [rdx+296], rax
	mov rax, QWORD PTR [rdx+48]
	mov QWORD PTR [rdx+304], rax
	mov rax, QWORD PTR [rdx+56]
	mov QWORD PTR [rdx+312], rax
	mov rax, QWORD PTR [rdx+64]
	mov QWORD PTR [rdx+320], rax
	mov rax, QWORD PTR [rdx+72]
	mov QWORD PTR [rdx+328], rax
	mov rax, QWORD PTR [rdx+80]
	mov QWORD PTR [rdx+336], rax
	mov rax, QWORD PTR [rdx+88]
	mov QWORD PTR [rdx+344], rax
	mov rax, QWORD PTR [rdx+96]
	mov QWORD PTR [rdx+352], rax
	mov rax, QWORD PTR [rdx+104]
	mov QWORD PTR [rdx+360], rax
	mov rax, QWORD PTR [rdx+112]
	mov QWORD PTR [rdx+368], rax
	mov rax, QWORD PTR [rdx+120]
	mov QWORD PTR [rdx+376], rax
21:
	mov rbx, QWORD PTR [rcx]
	mov r12, QWORD PTR [rcx+8]
	mov r13, QWORD PTR [rcx+16]
	mov r14, QWORD PTR [rcx+24]
	mov r15, QWORD PTR [rcx+32]
	mov QWORD PTR [rcx+48], rbx
	mov QWORD PTR [rcx+64], r12
	mov QWORD PTR [rcx+72], r13
	mov QWORD PTR [rcx+80], r14
	mov QWORD PTR [rcx+88], r15
	mov r15, rcx
	mov r14, rdx
	xor eax, eax
	call {vg_cmac_triple_des_block}
	mov rcx, rax
	shr rcx, 63
	xor edx, edx
	sub rdx, rcx
	and rdx, 27
	add rax, rax
	xor rax, rdx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r14+384], rcx
	mov rcx, rax
	shr rcx, 63
	xor edx, edx
	sub rdx, rcx
	and rdx, 27
	add rax, rax
	xor rax, rdx
	mov rcx, rax
	bswap rcx
	mov QWORD PTR [r14+392], rcx
	mov rbx, QWORD PTR [r15+48]
	mov r12, QWORD PTR [r15+64]
	mov r13, QWORD PTR [r15+72]
	mov r14, QWORD PTR [r15+80]
	mov r15, QWORD PTR [r15+88]
	sub rsp, -128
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
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6

vg_cmac_triple_des_absorb:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 168
	test byte ptr [rsp], 0
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+120], rbx
	mov QWORD PTR [r8+128], r12
	mov QWORD PTR [r8+136], r13
	mov QWORD PTR [r8+144], r14
	mov QWORD PTR [r8+152], r15
	mov rbx, rdi
	mov r13, rdx
	mov r14, rcx
	mov r15, r8
	test rsi, rsi
	je 20f
	mov rax, rsi
	sub rax, 1
	and rax, 7
	add rax, 1
	jmp 21f
20:
	xor eax, eax
21:
	mov ecx, 8
	sub rcx, rax
	cmp r14, rcx
	jb 22f
	jmp 23f
22:
	mov rcx, r14
23:
	mov rdx, rbx
	add rdx, 408
	add rdx, rax
	xor r10d, r10d
	test rcx, rcx
	je 24f
25:
	movzx eax, BYTE PTR [r13+r10*1]
	mov BYTE PTR [rdx+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 25b
24:
	add r13, rcx
	sub r14, rcx
	mov ecx, 0
	je 26f
	mov ecx, 1
26:
	mov rdi, rbx
	mov rdx, rbx
	add rdx, 408
	mov r8, r15
	mov rax, QWORD PTR [rbx+400]
	mov QWORD PTR [r15+112], rax
	mov QWORD PTR [r8+48], rbx
	mov QWORD PTR [r8+64], r12
	mov QWORD PTR [r8+72], r13
	mov QWORD PTR [r8+80], r14
	mov QWORD PTR [r8+88], r15
	mov r15, r8
	mov r14, rdi
	mov QWORD PTR [r15+96], rdx
	mov QWORD PTR [r15+104], rcx
	test rcx, rcx
	je 27f
28:
	mov rcx, QWORD PTR [r15+96]
	mov rax, QWORD PTR [r15+112]
	xor rax, QWORD PTR [rcx]
	bswap rax
	call {vg_cmac_triple_des_block}
	bswap rax
	mov QWORD PTR [r15+112], rax
	mov rcx, QWORD PTR [r15+96]
	add rcx, 8
	mov QWORD PTR [r15+96], rcx
	mov rax, QWORD PTR [r15+104]
	sub rax, 1
	mov QWORD PTR [r15+104], rax
	jne 28b
27:
	mov rbx, QWORD PTR [r15+48]
	mov r12, QWORD PTR [r15+64]
	mov r13, QWORD PTR [r15+72]
	mov r14, QWORD PTR [r15+80]
	mov r15, QWORD PTR [r15+88]
	xor r12d, r12d
	test r14, r14
	je 29f
	mov r12, r14
	sub r12, 1
	mov rax, r12
	and rax, 7
	sub r12, rax
29:
	mov rcx, r12
	shr rcx, 3
	mov rdi, rbx
	mov rdx, r13
	mov r8, r15
	mov QWORD PTR [r8+48], rbx
	mov QWORD PTR [r8+64], r12
	mov QWORD PTR [r8+72], r13
	mov QWORD PTR [r8+80], r14
	mov QWORD PTR [r8+88], r15
	mov r15, r8
	mov r14, rdi
	mov QWORD PTR [r15+96], rdx
	mov QWORD PTR [r15+104], rcx
	test rcx, rcx
	je 210f
211:
	mov rcx, QWORD PTR [r15+96]
	mov rax, QWORD PTR [r15+112]
	xor rax, QWORD PTR [rcx]
	bswap rax
	call {vg_cmac_triple_des_block}
	bswap rax
	mov QWORD PTR [r15+112], rax
	mov rcx, QWORD PTR [r15+96]
	add rcx, 8
	mov QWORD PTR [r15+96], rcx
	mov rax, QWORD PTR [r15+104]
	sub rax, 1
	mov QWORD PTR [r15+104], rax
	jne 211b
210:
	mov rbx, QWORD PTR [r15+48]
	mov r12, QWORD PTR [r15+64]
	mov r13, QWORD PTR [r15+72]
	mov r14, QWORD PTR [r15+80]
	mov r15, QWORD PTR [r15+88]
	add r13, r12
	sub r14, r12
	mov rax, QWORD PTR [r15+112]
	mov QWORD PTR [rbx+400], rax
	mov rdx, rbx
	add rdx, 408
	mov rcx, r14
	xor r10d, r10d
	test rcx, rcx
	je 212f
213:
	movzx eax, BYTE PTR [r13+r10*1]
	mov BYTE PTR [rdx+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 213b
212:
	mov rbx, QWORD PTR [r15+120]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	add rsp, 168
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
	sub rsp, 168
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+152], xmm0
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 168
	add rsp, 8
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6

vg_cmac_triple_des_finish:
	push rbp
	mov rbp, rsp
	push rbx
	add rsp, -128
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	mov rax, QWORD PTR [rdi+400]
	mov QWORD PTR [rdx], rax
	mov r8, rcx
	mov rcx, rsi
	mov rsi, rdx
	mov rdx, rdi
	add rdx, 408
	test rcx, rcx
	je 20f
	sub rcx, 1
	and rcx, 7
	add rcx, 1
20:
	mov QWORD PTR [r8+48], rbx
	mov QWORD PTR [r8+64], r12
	mov QWORD PTR [r8+72], r13
	mov QWORD PTR [r8+80], r14
	mov QWORD PTR [r8+88], r15
	mov r15, r8
	mov r14, rdi
	cmp rcx, 8
	je 21f
	xor eax, eax
	mov QWORD PTR [r15+96], rax
	test rcx, rcx
	je 23f
	xor r10d, r10d
24:
	movzx eax, BYTE PTR [rdx+r10*1]
	mov BYTE PTR [r15+r10*1+96], al
	add r10, 1
	cmp r10, rcx
	jne 24b
23:
	mov eax, 128
	mov BYTE PTR [r15+rcx*1+96], al
	mov rax, QWORD PTR [r15+96]
	xor rax, QWORD PTR [rdi+392]
	jmp 22f
21:
	mov rax, QWORD PTR [rdx]
	xor rax, QWORD PTR [rdi+384]
22:
	xor rax, QWORD PTR [rsi]
	bswap rax
	mov QWORD PTR [r15+112], rsi
	call {vg_cmac_triple_des_block}
	mov rcx, QWORD PTR [r15+112]
	bswap rax
	mov QWORD PTR [rcx], rax
	mov rbx, QWORD PTR [r15+48]
	mov r12, QWORD PTR [r15+64]
	mov r13, QWORD PTR [r15+72]
	mov r14, QWORD PTR [r15+80]
	mov r15, QWORD PTR [r15+88]
	sub rsp, -128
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
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbx
	pop rbp
	ret
	.p2align 6
