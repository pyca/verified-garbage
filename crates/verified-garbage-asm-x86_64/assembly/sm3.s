// The functions of `src/sm3.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sm3_init:
	.cfi_startproc
	mov eax, 1937774191
	mov DWORD PTR [rdi], eax
	mov eax, 1226093241
	mov DWORD PTR [rdi+4], eax
	mov eax, 388252375
	mov DWORD PTR [rdi+8], eax
	mov eax, -628488704
	mov DWORD PTR [rdi+12], eax
	mov eax, -1452330820
	mov DWORD PTR [rdi+16], eax
	mov eax, 372324522
	mov DWORD PTR [rdi+20], eax
	mov eax, -477237683
	mov DWORD PTR [rdi+24], eax
	mov eax, -1325724082
	mov DWORD PTR [rdi+28], eax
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
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	xor r11d, r11d
	ret
	.cfi_endproc
	.p2align 6

vg_sm3_update:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+112], rbx
	mov QWORD PTR [r8+120], rbp
	mov QWORD PTR [r8+128], r12
	mov QWORD PTR [r8+136], r13
	mov QWORD PTR [r8+144], r14
	mov QWORD PTR [r8+152], r15
	mov rbx, rdi
	mov r15, r8
	mov rbp, rdx
	mov r12, rcx
	mov r13, rsi
	and r13, 63
20:
	test r13, r13
	je 21f
	mov eax, 64
	sub rax, r13
	cmp r12, rax
	jb 23f
	jmp 24f
23:
	mov rax, r12
24:
	sub r12, rax
	cmp rax, 8
	jb 25f
26:
	mov r9, QWORD PTR [rbp]
	mov r10d, 56
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+32], r9
	add rbp, 8
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 26b
25:
	test rax, rax
	je 27f
28:
	movzx r9d, BYTE PTR [rbp]
	mov r10d, 63
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+32], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 28b
27:
	xor r14d, r14d
	cmp r13, 64
	je 29f
	jmp 210f
29:
	mov rsi, rbx
	add rsi, 32
	xor r13d, r13d
	mov r14d, 1
210:
	jmp 22f
21:
	cmp r12, 64
	jae 211f
	mov eax, 64
	sub rax, r13
	cmp r12, rax
	jb 213f
	jmp 214f
213:
	mov rax, r12
214:
	sub r12, rax
	cmp rax, 8
	jb 215f
216:
	mov r9, QWORD PTR [rbp]
	mov r10d, 56
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+32], r9
	add rbp, 8
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 216b
215:
	test rax, rax
	je 217f
218:
	movzx r9d, BYTE PTR [rbp]
	mov r10d, 63
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+32], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 218b
217:
	xor r14d, r14d
	cmp r13, 64
	je 219f
	jmp 220f
219:
	mov rsi, rbx
	add rsi, 32
	xor r13d, r13d
	mov r14d, 1
220:
	jmp 212f
211:
	mov rsi, rbp
	mov rax, r12
	and rax, 63
	mov r14, r12
	sub r14, rax
	add rbp, r14
	mov r12, rax
	shr r14, 6
212:
22:
	test r14, r14
	jne 221f
	jmp 222f
221:
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sm3_compress}
	mov rbx, rdi
	mov r15, rcx
222:
	test r14, r14
	jne 20b
	mov rbx, QWORD PTR [r15+112]
	mov rbp, QWORD PTR [r15+120]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	add rsp, 168
	.cfi_def_cfa_offset 16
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
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	sub rsp, 168
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 168
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sm3_finalize:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 168
	.cfi_def_cfa_offset 184
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 184
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+112], rbx
	mov QWORD PTR [rcx+120], rbp
	mov QWORD PTR [rcx+128], r12
	mov QWORD PTR [rcx+136], r13
	mov QWORD PTR [rcx+144], r14
	mov QWORD PTR [rcx+152], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 63
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 56
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 63
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+32], r9b
	add r13, 1
	mov eax, 64
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 56
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 56
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+32], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 63
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+32], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+88], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 48
	jae 213f
214:
	mov r10d, 48
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+32], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 48
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm7, rax
	pslldq xmm7, 8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+80], xmm0
24:
	mov rsi, rbx
	add rsi, 32
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sm3_compress}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov eax, DWORD PTR [rbx]
	bswap eax
	mov DWORD PTR [rbp], eax
	mov eax, DWORD PTR [rbx+4]
	bswap eax
	mov DWORD PTR [rbp+4], eax
	mov eax, DWORD PTR [rbx+8]
	bswap eax
	mov DWORD PTR [rbp+8], eax
	mov eax, DWORD PTR [rbx+12]
	bswap eax
	mov DWORD PTR [rbp+12], eax
	mov eax, DWORD PTR [rbx+16]
	bswap eax
	mov DWORD PTR [rbp+16], eax
	mov eax, DWORD PTR [rbx+20]
	bswap eax
	mov DWORD PTR [rbp+20], eax
	mov eax, DWORD PTR [rbx+24]
	bswap eax
	mov DWORD PTR [rbp+24], eax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [rbp+28], eax
	mov rbx, QWORD PTR [r15+112]
	mov rbp, QWORD PTR [r15+120]
	mov r12, QWORD PTR [r15+128]
	mov r13, QWORD PTR [r15+136]
	mov r14, QWORD PTR [r15+144]
	mov r15, QWORD PTR [r15+152]
	add rsp, 168
	.cfi_def_cfa_offset 16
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
	.cfi_def_cfa_offset 24
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 24
	sub rsp, 168
	.cfi_def_cfa_offset 192
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 192
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 168
	.cfi_def_cfa_offset 24
	add rsp, 8
	.cfi_def_cfa_offset 16
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
