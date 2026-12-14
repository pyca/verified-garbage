// The functions of `src/sha512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_sha384_init:
	.cfi_startproc
	movabs rax, -3766243637369397544
	mov QWORD PTR [rdi], rax
	movabs rax, 7105036623409894663
	mov QWORD PTR [rdi+8], rax
	movabs rax, -7973340178411365097
	mov QWORD PTR [rdi+16], rax
	movabs rax, 1526699215303891257
	mov QWORD PTR [rdi+24], rax
	movabs rax, 7436329637833083697
	mov QWORD PTR [rdi+32], rax
	movabs rax, -8163818279084223215
	mov QWORD PTR [rdi+40], rax
	movabs rax, -2662702644619276377
	mov QWORD PTR [rdi+48], rax
	movabs rax, 5167115440072839076
	mov QWORD PTR [rdi+56], rax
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

vg_sha512_init:
	.cfi_startproc
	movabs rax, 7640891576956012808
	mov QWORD PTR [rdi], rax
	movabs rax, -4942790177534073029
	mov QWORD PTR [rdi+8], rax
	movabs rax, 4354685564936845355
	mov QWORD PTR [rdi+16], rax
	movabs rax, -6534734903238641935
	mov QWORD PTR [rdi+24], rax
	movabs rax, 5840696475078001361
	mov QWORD PTR [rdi+32], rax
	movabs rax, -7276294671716946913
	mov QWORD PTR [rdi+40], rax
	movabs rax, 2270897969802886507
	mov QWORD PTR [rdi+48], rax
	movabs rax, 6620516959819538809
	mov QWORD PTR [rdi+56], rax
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

vg_sha512_224_init:
	.cfi_startproc
	movabs rax, -8341449602262348382
	mov QWORD PTR [rdi], rax
	movabs rax, 8350123849800275158
	mov QWORD PTR [rdi+8], rax
	movabs rax, 2160240930085379202
	mov QWORD PTR [rdi+16], rax
	movabs rax, 7466358040605728719
	mov QWORD PTR [rdi+24], rax
	movabs rax, 1111592415079452072
	mov QWORD PTR [rdi+32], rax
	movabs rax, 8638871050018654530
	mov QWORD PTR [rdi+40], rax
	movabs rax, 4583966954114332360
	mov QWORD PTR [rdi+48], rax
	movabs rax, 1230299281376055969
	mov QWORD PTR [rdi+56], rax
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

vg_sha512_256_init:
	.cfi_startproc
	movabs rax, 2463787394917988140
	mov QWORD PTR [rdi], rax
	movabs rax, -6965556091613846334
	mov QWORD PTR [rdi+8], rax
	movabs rax, 2563595384472711505
	mov QWORD PTR [rdi+16], rax
	movabs rax, -7622211418569250115
	mov QWORD PTR [rdi+24], rax
	movabs rax, -7626776825740460061
	mov QWORD PTR [rdi+32], rax
	movabs rax, -4729309413028513390
	mov QWORD PTR [rdi+40], rax
	movabs rax, 3098927326965381290
	mov QWORD PTR [rdi+48], rax
	movabs rax, 1060366662362279074
	mov QWORD PTR [rdi+56], rax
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

vg_sha384_finalize_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 56
	.cfi_def_cfa_offset 72
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 56
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 56
	.cfi_def_cfa_offset 80
	add rsp, 56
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha384_digest_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 264
	.cfi_def_cfa_offset 280
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, -3766243637369397544
	mov QWORD PTR [rdi], rax
	movabs rax, 7105036623409894663
	mov QWORD PTR [rdi+8], rax
	movabs rax, -7973340178411365097
	mov QWORD PTR [rdi+16], rax
	movabs rax, 1526699215303891257
	mov QWORD PTR [rdi+24], rax
	movabs rax, 7436329637833083697
	mov QWORD PTR [rdi+32], rax
	movabs rax, -8163818279084223215
	mov QWORD PTR [rdi+40], rax
	movabs rax, -2662702644619276377
	mov QWORD PTR [rdi+48], rax
	movabs rax, 5167115440072839076
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 264
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 264
	.cfi_def_cfa_offset 288
	add rsp, 264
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha384_finalize_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1384
	.cfi_def_cfa_offset 1400
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+1328], rbx
	mov QWORD PTR [rcx+1336], rbp
	mov QWORD PTR [rcx+1344], r12
	mov QWORD PTR [rcx+1352], r13
	mov QWORD PTR [rcx+1360], r14
	mov QWORD PTR [rcx+1368], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1384
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1384
	.cfi_def_cfa_offset 1408
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	vmovdqu YMMWORD PTR [rsp+184], ymm0
	vmovdqu YMMWORD PTR [rsp+152], ymm0
	vmovdqu YMMWORD PTR [rsp+120], ymm0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 1384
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

vg_sha384_digest_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1592
	.cfi_def_cfa_offset 1608
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx+1328], rbx
	mov QWORD PTR [rcx+1336], rbp
	mov QWORD PTR [rcx+1344], r12
	mov QWORD PTR [rcx+1352], r13
	mov QWORD PTR [rcx+1360], r14
	mov QWORD PTR [rcx+1368], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, -3766243637369397544
	mov QWORD PTR [rdi], rax
	movabs rax, 7105036623409894663
	mov QWORD PTR [rdi+8], rax
	movabs rax, -7973340178411365097
	mov QWORD PTR [rdi+16], rax
	movabs rax, 1526699215303891257
	mov QWORD PTR [rdi+24], rax
	movabs rax, 7436329637833083697
	mov QWORD PTR [rdi+32], rax
	movabs rax, -8163818279084223215
	mov QWORD PTR [rdi+40], rax
	movabs rax, -2662702644619276377
	mov QWORD PTR [rdi+48], rax
	movabs rax, 5167115440072839076
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1592
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1592
	.cfi_def_cfa_offset 1616
	vmovdqu YMMWORD PTR [rsp+440], ymm0
	vmovdqu YMMWORD PTR [rsp+408], ymm0
	vmovdqu YMMWORD PTR [rsp+376], ymm0
	vmovdqu YMMWORD PTR [rsp+344], ymm0
	vmovdqu YMMWORD PTR [rsp+312], ymm0
	vmovdqu YMMWORD PTR [rsp+280], ymm0
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	add rsp, 1592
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

vg_sha384_finalize:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 248
	.cfi_def_cfa_offset 264
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+192], rbx
	mov QWORD PTR [rcx+200], rbp
	mov QWORD PTR [rcx+208], r12
	mov QWORD PTR [rcx+216], r13
	mov QWORD PTR [rcx+224], r14
	mov QWORD PTR [rcx+232], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 248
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
	sub rsp, 248
	.cfi_def_cfa_offset 272
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 248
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

vg_sha384_digest:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 456
	.cfi_def_cfa_offset 472
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx+192], rbx
	mov QWORD PTR [rcx+200], rbp
	mov QWORD PTR [rcx+208], r12
	mov QWORD PTR [rcx+216], r13
	mov QWORD PTR [rcx+224], r14
	mov QWORD PTR [rcx+232], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, -3766243637369397544
	mov QWORD PTR [rdi], rax
	movabs rax, 7105036623409894663
	mov QWORD PTR [rdi+8], rax
	movabs rax, -7973340178411365097
	mov QWORD PTR [rdi+16], rax
	movabs rax, 1526699215303891257
	mov QWORD PTR [rdi+24], rax
	movabs rax, 7436329637833083697
	mov QWORD PTR [rdi+32], rax
	movabs rax, -8163818279084223215
	mov QWORD PTR [rdi+40], rax
	movabs rax, -2662702644619276377
	mov QWORD PTR [rdi+48], rax
	movabs rax, 5167115440072839076
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 456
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
	sub rsp, 456
	.cfi_def_cfa_offset 480
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	add rsp, 456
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

vg_sha512_update_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 56
	.cfi_def_cfa_offset 72
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8], rbx
	mov QWORD PTR [r8+8], rbp
	mov QWORD PTR [r8+16], r12
	mov QWORD PTR [r8+24], r13
	mov QWORD PTR [r8+32], r14
	mov QWORD PTR [r8+40], r15
	mov rbx, rdi
	mov r15, r8
	mov rbp, rdx
	mov r12, rcx
	mov r13, rsi
	and r13, 127
20:
	test r13, r13
	je 21f
	mov eax, 128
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
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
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
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 28b
27:
	xor r14d, r14d
	cmp r13, 128
	je 29f
	jmp 210f
29:
	mov rsi, rbx
	add rsi, 64
	xor r13d, r13d
	mov r14d, 1
210:
	jmp 22f
21:
	cmp r12, 128
	jae 211f
	mov eax, 128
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
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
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
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 218b
217:
	xor r14d, r14d
	cmp r13, 128
	je 219f
	jmp 220f
219:
	mov rsi, rbx
	add rsi, 64
	xor r13d, r13d
	mov r14d, 1
220:
	jmp 212f
211:
	mov rsi, rbp
	mov rax, r12
	and rax, 127
	mov r14, r12
	sub r14, rax
	add rbp, r14
	mov r12, rax
	shr r14, 7
212:
22:
	test r14, r14
	jne 221f
	jmp 222f
221:
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
222:
	test r14, r14
	jne 20b
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 56
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 56
	.cfi_def_cfa_offset 80
	add rsp, 56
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha512_finalize_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 56
	.cfi_def_cfa_offset 72
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [rbp+56], rax
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 56
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 56
	.cfi_def_cfa_offset 80
	add rsp, 56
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha512_digest_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 264
	.cfi_def_cfa_offset 280
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, 7640891576956012808
	mov QWORD PTR [rdi], rax
	movabs rax, -4942790177534073029
	mov QWORD PTR [rdi+8], rax
	movabs rax, 4354685564936845355
	mov QWORD PTR [rdi+16], rax
	movabs rax, -6534734903238641935
	mov QWORD PTR [rdi+24], rax
	movabs rax, 5840696475078001361
	mov QWORD PTR [rdi+32], rax
	movabs rax, -7276294671716946913
	mov QWORD PTR [rdi+40], rax
	movabs rax, 2270897969802886507
	mov QWORD PTR [rdi+48], rax
	movabs rax, 6620516959819538809
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [rbp+56], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 264
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 264
	.cfi_def_cfa_offset 288
	add rsp, 264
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha512_update_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1384
	.cfi_def_cfa_offset 1400
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+1328], rbx
	mov QWORD PTR [r8+1336], rbp
	mov QWORD PTR [r8+1344], r12
	mov QWORD PTR [r8+1352], r13
	mov QWORD PTR [r8+1360], r14
	mov QWORD PTR [r8+1368], r15
	mov rbx, rdi
	mov r15, r8
	mov rbp, rdx
	mov r12, rcx
	mov r13, rsi
	and r13, 127
20:
	test r13, r13
	je 21f
	mov eax, 128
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
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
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
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 28b
27:
	xor r14d, r14d
	cmp r13, 128
	je 29f
	jmp 210f
29:
	mov rsi, rbx
	add rsi, 64
	xor r13d, r13d
	mov r14d, 1
210:
	jmp 22f
21:
	cmp r12, 128
	jae 211f
	mov eax, 128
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
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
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
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 218b
217:
	xor r14d, r14d
	cmp r13, 128
	je 219f
	jmp 220f
219:
	mov rsi, rbx
	add rsi, 64
	xor r13d, r13d
	mov r14d, 1
220:
	jmp 212f
211:
	mov rsi, rbp
	mov rax, r12
	and rax, 127
	mov r14, r12
	sub r14, rax
	add rbp, r14
	mov r12, rax
	shr r14, 7
212:
22:
	test r14, r14
	jne 221f
	jmp 222f
221:
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
222:
	test r14, r14
	jne 20b
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1384
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1384
	.cfi_def_cfa_offset 1408
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	vmovdqu YMMWORD PTR [rsp+184], ymm0
	vmovdqu YMMWORD PTR [rsp+152], ymm0
	vmovdqu YMMWORD PTR [rsp+120], ymm0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 1384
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

vg_sha512_finalize_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1384
	.cfi_def_cfa_offset 1400
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+1328], rbx
	mov QWORD PTR [rcx+1336], rbp
	mov QWORD PTR [rcx+1344], r12
	mov QWORD PTR [rcx+1352], r13
	mov QWORD PTR [rcx+1360], r14
	mov QWORD PTR [rcx+1368], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [rbp+56], rax
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1384
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1384
	.cfi_def_cfa_offset 1408
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	vmovdqu YMMWORD PTR [rsp+184], ymm0
	vmovdqu YMMWORD PTR [rsp+152], ymm0
	vmovdqu YMMWORD PTR [rsp+120], ymm0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 1384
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

vg_sha512_digest_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1592
	.cfi_def_cfa_offset 1608
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx+1328], rbx
	mov QWORD PTR [rcx+1336], rbp
	mov QWORD PTR [rcx+1344], r12
	mov QWORD PTR [rcx+1352], r13
	mov QWORD PTR [rcx+1360], r14
	mov QWORD PTR [rcx+1368], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, 7640891576956012808
	mov QWORD PTR [rdi], rax
	movabs rax, -4942790177534073029
	mov QWORD PTR [rdi+8], rax
	movabs rax, 4354685564936845355
	mov QWORD PTR [rdi+16], rax
	movabs rax, -6534734903238641935
	mov QWORD PTR [rdi+24], rax
	movabs rax, 5840696475078001361
	mov QWORD PTR [rdi+32], rax
	movabs rax, -7276294671716946913
	mov QWORD PTR [rdi+40], rax
	movabs rax, 2270897969802886507
	mov QWORD PTR [rdi+48], rax
	movabs rax, 6620516959819538809
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [rbp+56], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1592
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1592
	.cfi_def_cfa_offset 1616
	vmovdqu YMMWORD PTR [rsp+440], ymm0
	vmovdqu YMMWORD PTR [rsp+408], ymm0
	vmovdqu YMMWORD PTR [rsp+376], ymm0
	vmovdqu YMMWORD PTR [rsp+344], ymm0
	vmovdqu YMMWORD PTR [rsp+312], ymm0
	vmovdqu YMMWORD PTR [rsp+280], ymm0
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	add rsp, 1592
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

vg_sha512_update:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 248
	.cfi_def_cfa_offset 264
	mov r8, rsp
	add r8, 8
	mov QWORD PTR [r8+192], rbx
	mov QWORD PTR [r8+200], rbp
	mov QWORD PTR [r8+208], r12
	mov QWORD PTR [r8+216], r13
	mov QWORD PTR [r8+224], r14
	mov QWORD PTR [r8+232], r15
	mov rbx, rdi
	mov r15, r8
	mov rbp, rdx
	mov r12, rcx
	mov r13, rsi
	and r13, 127
20:
	test r13, r13
	je 21f
	mov eax, 128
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
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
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
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 28b
27:
	xor r14d, r14d
	cmp r13, 128
	je 29f
	jmp 210f
29:
	mov rsi, rbx
	add rsi, 64
	xor r13d, r13d
	mov r14d, 1
210:
	jmp 22f
21:
	cmp r12, 128
	jae 211f
	mov eax, 128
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
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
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
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add rbp, 1
	add r13, 1
	sub rax, 1
	jne 218b
217:
	xor r14d, r14d
	cmp r13, 128
	je 219f
	jmp 220f
219:
	mov rsi, rbx
	add rsi, 64
	xor r13d, r13d
	mov r14d, 1
220:
	jmp 212f
211:
	mov rsi, rbp
	mov rax, r12
	and rax, 127
	mov r14, r12
	sub r14, rax
	add rbp, r14
	mov r12, rax
	shr r14, 7
212:
22:
	test r14, r14
	jne 221f
	jmp 222f
221:
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
222:
	test r14, r14
	jne 20b
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 248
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
	sub rsp, 248
	.cfi_def_cfa_offset 272
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 248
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

vg_sha512_finalize:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 248
	.cfi_def_cfa_offset 264
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+192], rbx
	mov QWORD PTR [rcx+200], rbp
	mov QWORD PTR [rcx+208], r12
	mov QWORD PTR [rcx+216], r13
	mov QWORD PTR [rcx+224], r14
	mov QWORD PTR [rcx+232], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [rbp+56], rax
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 248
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
	sub rsp, 248
	.cfi_def_cfa_offset 272
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 248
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

vg_sha512_digest:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 456
	.cfi_def_cfa_offset 472
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx+192], rbx
	mov QWORD PTR [rcx+200], rbp
	mov QWORD PTR [rcx+208], r12
	mov QWORD PTR [rcx+216], r13
	mov QWORD PTR [rcx+224], r14
	mov QWORD PTR [rcx+232], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, 7640891576956012808
	mov QWORD PTR [rdi], rax
	movabs rax, -4942790177534073029
	mov QWORD PTR [rdi+8], rax
	movabs rax, 4354685564936845355
	mov QWORD PTR [rdi+16], rax
	movabs rax, -6534734903238641935
	mov QWORD PTR [rdi+24], rax
	movabs rax, 5840696475078001361
	mov QWORD PTR [rdi+32], rax
	movabs rax, -7276294671716946913
	mov QWORD PTR [rdi+40], rax
	movabs rax, 2270897969802886507
	mov QWORD PTR [rdi+48], rax
	movabs rax, 6620516959819538809
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rax, QWORD PTR [rbx+32]
	bswap rax
	mov QWORD PTR [rbp+32], rax
	mov rax, QWORD PTR [rbx+40]
	bswap rax
	mov QWORD PTR [rbp+40], rax
	mov rax, QWORD PTR [rbx+48]
	bswap rax
	mov QWORD PTR [rbp+48], rax
	mov rax, QWORD PTR [rbx+56]
	bswap rax
	mov QWORD PTR [rbp+56], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 456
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
	sub rsp, 456
	.cfi_def_cfa_offset 480
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	add rsp, 456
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

vg_sha512_224_finalize_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 56
	.cfi_def_cfa_offset 72
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [rbp+24], eax
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 56
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 56
	.cfi_def_cfa_offset 80
	add rsp, 56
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha512_224_digest_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 264
	.cfi_def_cfa_offset 280
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, -8341449602262348382
	mov QWORD PTR [rdi], rax
	movabs rax, 8350123849800275158
	mov QWORD PTR [rdi+8], rax
	movabs rax, 2160240930085379202
	mov QWORD PTR [rdi+16], rax
	movabs rax, 7466358040605728719
	mov QWORD PTR [rdi+24], rax
	movabs rax, 1111592415079452072
	mov QWORD PTR [rdi+32], rax
	movabs rax, 8638871050018654530
	mov QWORD PTR [rdi+40], rax
	movabs rax, 4583966954114332360
	mov QWORD PTR [rdi+48], rax
	movabs rax, 1230299281376055969
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [rbp+24], eax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 264
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 264
	.cfi_def_cfa_offset 288
	add rsp, 264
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha512_224_finalize_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1384
	.cfi_def_cfa_offset 1400
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+1328], rbx
	mov QWORD PTR [rcx+1336], rbp
	mov QWORD PTR [rcx+1344], r12
	mov QWORD PTR [rcx+1352], r13
	mov QWORD PTR [rcx+1360], r14
	mov QWORD PTR [rcx+1368], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [rbp+24], eax
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1384
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1384
	.cfi_def_cfa_offset 1408
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	vmovdqu YMMWORD PTR [rsp+184], ymm0
	vmovdqu YMMWORD PTR [rsp+152], ymm0
	vmovdqu YMMWORD PTR [rsp+120], ymm0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 1384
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

vg_sha512_224_digest_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1592
	.cfi_def_cfa_offset 1608
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx+1328], rbx
	mov QWORD PTR [rcx+1336], rbp
	mov QWORD PTR [rcx+1344], r12
	mov QWORD PTR [rcx+1352], r13
	mov QWORD PTR [rcx+1360], r14
	mov QWORD PTR [rcx+1368], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, -8341449602262348382
	mov QWORD PTR [rdi], rax
	movabs rax, 8350123849800275158
	mov QWORD PTR [rdi+8], rax
	movabs rax, 2160240930085379202
	mov QWORD PTR [rdi+16], rax
	movabs rax, 7466358040605728719
	mov QWORD PTR [rdi+24], rax
	movabs rax, 1111592415079452072
	mov QWORD PTR [rdi+32], rax
	movabs rax, 8638871050018654530
	mov QWORD PTR [rdi+40], rax
	movabs rax, 4583966954114332360
	mov QWORD PTR [rdi+48], rax
	movabs rax, 1230299281376055969
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [rbp+24], eax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1592
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1592
	.cfi_def_cfa_offset 1616
	vmovdqu YMMWORD PTR [rsp+440], ymm0
	vmovdqu YMMWORD PTR [rsp+408], ymm0
	vmovdqu YMMWORD PTR [rsp+376], ymm0
	vmovdqu YMMWORD PTR [rsp+344], ymm0
	vmovdqu YMMWORD PTR [rsp+312], ymm0
	vmovdqu YMMWORD PTR [rsp+280], ymm0
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	add rsp, 1592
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

vg_sha512_224_finalize:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 248
	.cfi_def_cfa_offset 264
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+192], rbx
	mov QWORD PTR [rcx+200], rbp
	mov QWORD PTR [rcx+208], r12
	mov QWORD PTR [rcx+216], r13
	mov QWORD PTR [rcx+224], r14
	mov QWORD PTR [rcx+232], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [rbp+24], eax
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 248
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
	sub rsp, 248
	.cfi_def_cfa_offset 272
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 248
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

vg_sha512_224_digest:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 456
	.cfi_def_cfa_offset 472
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx+192], rbx
	mov QWORD PTR [rcx+200], rbp
	mov QWORD PTR [rcx+208], r12
	mov QWORD PTR [rcx+216], r13
	mov QWORD PTR [rcx+224], r14
	mov QWORD PTR [rcx+232], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, -8341449602262348382
	mov QWORD PTR [rdi], rax
	movabs rax, 8350123849800275158
	mov QWORD PTR [rdi+8], rax
	movabs rax, 2160240930085379202
	mov QWORD PTR [rdi+16], rax
	movabs rax, 7466358040605728719
	mov QWORD PTR [rdi+24], rax
	movabs rax, 1111592415079452072
	mov QWORD PTR [rdi+32], rax
	movabs rax, 8638871050018654530
	mov QWORD PTR [rdi+40], rax
	movabs rax, 4583966954114332360
	mov QWORD PTR [rdi+48], rax
	movabs rax, 1230299281376055969
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov eax, DWORD PTR [rbx+28]
	bswap eax
	mov DWORD PTR [rbp+24], eax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 456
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
	sub rsp, 456
	.cfi_def_cfa_offset 480
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	add rsp, 456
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

vg_sha512_256_finalize_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 56
	.cfi_def_cfa_offset 72
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 56
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 56
	.cfi_def_cfa_offset 80
	add rsp, 56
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha512_256_digest_shani:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 264
	.cfi_def_cfa_offset 280
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+8], rbp
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, 2463787394917988140
	mov QWORD PTR [rdi], rax
	movabs rax, -6965556091613846334
	mov QWORD PTR [rdi+8], rax
	movabs rax, 2563595384472711505
	mov QWORD PTR [rdi+16], rax
	movabs rax, -7622211418569250115
	mov QWORD PTR [rdi+24], rax
	movabs rax, -7626776825740460061
	mov QWORD PTR [rdi+32], rax
	movabs rax, -4729309413028513390
	mov QWORD PTR [rdi+40], rax
	movabs rax, 3098927326965381290
	mov QWORD PTR [rdi+48], rax
	movabs rax, 1060366662362279074
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_shani}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r12, QWORD PTR [r15+16]
	mov r13, QWORD PTR [r15+24]
	mov r14, QWORD PTR [r15+32]
	mov r15, QWORD PTR [r15+40]
	add rsp, 264
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 264
	.cfi_def_cfa_offset 288
	add rsp, 264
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
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_sha512_256_finalize_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1384
	.cfi_def_cfa_offset 1400
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+1328], rbx
	mov QWORD PTR [rcx+1336], rbp
	mov QWORD PTR [rcx+1344], r12
	mov QWORD PTR [rcx+1352], r13
	mov QWORD PTR [rcx+1360], r14
	mov QWORD PTR [rcx+1368], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1384
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1384
	.cfi_def_cfa_offset 1408
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	vmovdqu YMMWORD PTR [rsp+184], ymm0
	vmovdqu YMMWORD PTR [rsp+152], ymm0
	vmovdqu YMMWORD PTR [rsp+120], ymm0
	vmovdqu YMMWORD PTR [rsp+88], ymm0
	vmovdqu YMMWORD PTR [rsp+56], ymm0
	vmovdqu YMMWORD PTR [rsp+24], ymm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 1384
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

vg_sha512_256_digest_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 1592
	.cfi_def_cfa_offset 1608
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx+1328], rbx
	mov QWORD PTR [rcx+1336], rbp
	mov QWORD PTR [rcx+1344], r12
	mov QWORD PTR [rcx+1352], r13
	mov QWORD PTR [rcx+1360], r14
	mov QWORD PTR [rcx+1368], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, 2463787394917988140
	mov QWORD PTR [rdi], rax
	movabs rax, -6965556091613846334
	mov QWORD PTR [rdi+8], rax
	movabs rax, 2563595384472711505
	mov QWORD PTR [rdi+16], rax
	movabs rax, -7622211418569250115
	mov QWORD PTR [rdi+24], rax
	movabs rax, -7626776825740460061
	mov QWORD PTR [rdi+32], rax
	movabs rax, -4729309413028513390
	mov QWORD PTR [rdi+40], rax
	movabs rax, 3098927326965381290
	mov QWORD PTR [rdi+48], rax
	movabs rax, 1060366662362279074
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress_avx2}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15+1328]
	mov rbp, QWORD PTR [r15+1336]
	mov r12, QWORD PTR [r15+1344]
	mov r13, QWORD PTR [r15+1352]
	mov r14, QWORD PTR [r15+1360]
	mov r15, QWORD PTR [r15+1368]
	add rsp, 1592
	.cfi_def_cfa_offset 16
	vpxor xmm0, xmm0, xmm0
	vpxor xmm1, xmm1, xmm1
	vpxor xmm2, xmm2, xmm2
	vpxor xmm3, xmm3, xmm3
	vpxor xmm4, xmm4, xmm4
	vpxor xmm5, xmm5, xmm5
	vpxor xmm6, xmm6, xmm6
	vpxor xmm7, xmm7, xmm7
	vpxor xmm8, xmm8, xmm8
	vpxor xmm9, xmm9, xmm9
	vpxor xmm10, xmm10, xmm10
	vpxor xmm11, xmm11, xmm11
	vpxor xmm12, xmm12, xmm12
	vpxor xmm13, xmm13, xmm13
	vpxor xmm14, xmm14, xmm14
	vpxor xmm15, xmm15, xmm15
	xor r11d, r11d
	sub rsp, 8
	.cfi_def_cfa_offset 24
	sub rsp, 1592
	.cfi_def_cfa_offset 1616
	vmovdqu YMMWORD PTR [rsp+440], ymm0
	vmovdqu YMMWORD PTR [rsp+408], ymm0
	vmovdqu YMMWORD PTR [rsp+376], ymm0
	vmovdqu YMMWORD PTR [rsp+344], ymm0
	vmovdqu YMMWORD PTR [rsp+312], ymm0
	vmovdqu YMMWORD PTR [rsp+280], ymm0
	vmovdqu YMMWORD PTR [rsp+248], ymm0
	vmovdqu YMMWORD PTR [rsp+216], ymm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	add rsp, 1592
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

vg_sha512_256_finalize:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 248
	.cfi_def_cfa_offset 264
	mov rcx, rsp
	add rcx, 8
	mov QWORD PTR [rcx+192], rbx
	mov QWORD PTR [rcx+200], rbp
	mov QWORD PTR [rcx+208], r12
	mov QWORD PTR [rcx+216], r13
	mov QWORD PTR [rcx+224], r14
	mov QWORD PTR [rcx+232], r15
	mov rbx, rdi
	mov r15, rcx
	mov rbp, rdx
	mov r12, rsi
	mov r13, rsi
	and r13, 127
	mov r9d, 128
	xor r14d, r14d
	cmp r13, 112
	jae 20f
	jmp 21f
20:
	mov r14d, 1
21:
22:
	mov rax, r13
	and rax, 15
	je 23f
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	mov eax, 128
	test r14, r14
	je 25f
	jmp 26f
25:
	mov eax, 112
26:
	xor r9d, r9d
	sub rax, r13
	cmp rax, 8
	jb 27f
28:
	mov r10d, 120
	cmp r13, r10
	cmovb r10, r13
	mov QWORD PTR [rbx+r10*1+64], r9
	add r13, 8
	sub rax, 8
	cmp rax, 8
	jae 28b
27:
	test rax, rax
	je 29f
210:
	mov r10d, 127
	cmp r13, r10
	cmovb r10, r13
	mov BYTE PTR [rbx+r10*1+64], r9b
	add r13, 1
	sub rax, 1
	jne 210b
29:
	test r14, r14
	je 211f
	jmp 212f
211:
	mov rax, r12
	shr rax, 61
	bswap rax
	mov QWORD PTR [rbx+176], rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	mov QWORD PTR [rbx+184], rax
212:
	jmp 24f
23:
	movq xmm0, r9
	cmp r13, 112
	jae 213f
214:
	mov r10d, 112
	cmp r13, r10
	cmovb r10, r13
	movdqu XMMWORD PTR [rbx+r10*1+64], xmm0
	pxor xmm0, xmm0
	add r13, 16
	cmp r13, 112
	jb 214b
213:
	test r14, r14
	je 215f
	jmp 216f
215:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	por xmm0, xmm7
216:
	movdqu XMMWORD PTR [rbx+176], xmm0
24:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	xor r13d, r13d
	xor r9d, r9d
	sub r14, 1
	je 22b
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 248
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
	sub rsp, 248
	.cfi_def_cfa_offset 272
	movdqu XMMWORD PTR [rsp+136], xmm0
	movdqu XMMWORD PTR [rsp+120], xmm0
	movdqu XMMWORD PTR [rsp+104], xmm0
	movdqu XMMWORD PTR [rsp+88], xmm0
	movdqu XMMWORD PTR [rsp+72], xmm0
	movdqu XMMWORD PTR [rsp+56], xmm0
	movdqu XMMWORD PTR [rsp+40], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 248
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

vg_sha512_256_digest:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 456
	.cfi_def_cfa_offset 472
	mov rcx, rsp
	add rcx, 8
	add rcx, 192
	mov QWORD PTR [rcx+192], rbx
	mov QWORD PTR [rcx+200], rbp
	mov QWORD PTR [rcx+208], r12
	mov QWORD PTR [rcx+216], r13
	mov QWORD PTR [rcx+224], r14
	mov QWORD PTR [rcx+232], r15
	mov r15, rcx
	mov rbx, rcx
	sub rbx, 192
	mov r13, rdi
	mov r12, rsi
	mov rbp, rdx
	mov rdi, rbx
	movabs rax, 2463787394917988140
	mov QWORD PTR [rdi], rax
	movabs rax, -6965556091613846334
	mov QWORD PTR [rdi+8], rax
	movabs rax, 2563595384472711505
	mov QWORD PTR [rdi+16], rax
	movabs rax, -7622211418569250115
	mov QWORD PTR [rdi+24], rax
	movabs rax, -7626776825740460061
	mov QWORD PTR [rdi+32], rax
	movabs rax, -4729309413028513390
	mov QWORD PTR [rdi+40], rax
	movabs rax, 3098927326965381290
	mov QWORD PTR [rdi+48], rax
	movabs rax, 1060366662362279074
	mov QWORD PTR [rdi+56], rax
	mov r14, r12
	shr r14, 7
	test r14, r14
	je 20f
	mov rsi, r13
	mov rdi, rbx
	mov rdx, r14
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rax, r14
	shl rax, 7
	add r13, rax
20:
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov r10, r12
	and r10, 127
	xor r11d, r11d
	mov r9, r10
	shr r9, 4
	je 21f
22:
	movdqu xmm1, XMMWORD PTR [r13]
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	add r13, 16
	add r11, 16
	sub r9, 1
	jne 22b
21:
	mov rax, r10
	and rax, 15
	je 23f
	cmp r12, 8
	jb 25f
	cmp rax, 8
	jb 27f
	mov r8, QWORD PTR [r13]
	mov r9, QWORD PTR [r13+rax*1-8]
	mov ecx, 15
	sub rcx, rax
	shl rcx, 3
	shr r9, cl
	shr r9, 8
	mov rcx, rax
	sub rcx, 8
	shl rcx, 3
	mov edx, 128
	shl rdx, cl
	or r9, rdx
	movq xmm1, r8
	movq xmm2, r9
	punpcklqdq xmm1, xmm2
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
	jmp 28f
27:
	mov r8, QWORD PTR [r13+rax*1-8]
	mov ecx, 8
	sub rcx, rax
	shl rcx, 3
	shr r8, cl
	mov rcx, rax
	shl rcx, 3
	mov r9d, 128
	shl r9, cl
	or r8, r9
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
28:
	jmp 26f
25:
	test rax, rax
	je 29f
210:
	movzx r8d, BYTE PTR [r13]
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
	add r13, 1
	add r11, 1
	sub rax, 1
	jne 210b
29:
	mov r8d, 128
	mov ecx, 127
	cmp r11, rcx
	cmovb rcx, r11
	mov BYTE PTR [rbx+rcx*1+64], r8b
26:
	jmp 24f
23:
	mov r8d, 128
	movq xmm1, r8
	mov ecx, 112
	cmp r11, rcx
	cmovb rcx, r11
	movdqu XMMWORD PTR [rbx+rcx*1+64], xmm1
24:
	cmp r10, 112
	jae 211f
	jmp 212f
211:
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
212:
	mov rax, r12
	shr rax, 61
	bswap rax
	movq xmm7, rax
	mov rax, r12
	add rax, rax
	add rax, rax
	add rax, rax
	bswap rax
	movq xmm8, rax
	punpcklqdq xmm7, xmm8
	movdqu xmm0, XMMWORD PTR [rbx+176]
	por xmm0, xmm7
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rsi, rbx
	add rsi, 64
	mov rdi, rbx
	mov edx, 1
	mov rcx, r15
	call {vg_sha512_compress}
	mov rbx, rdi
	mov r15, rcx
	mov rax, QWORD PTR [rbx]
	bswap rax
	mov QWORD PTR [rbp], rax
	mov rax, QWORD PTR [rbx+8]
	bswap rax
	mov QWORD PTR [rbp+8], rax
	mov rax, QWORD PTR [rbx+16]
	bswap rax
	mov QWORD PTR [rbp+16], rax
	mov rax, QWORD PTR [rbx+24]
	bswap rax
	mov QWORD PTR [rbp+24], rax
	pxor xmm0, xmm0
	movdqu XMMWORD PTR [rbx], xmm0
	movdqu XMMWORD PTR [rbx+16], xmm0
	movdqu XMMWORD PTR [rbx+32], xmm0
	movdqu XMMWORD PTR [rbx+48], xmm0
	movdqu XMMWORD PTR [rbx+64], xmm0
	movdqu XMMWORD PTR [rbx+80], xmm0
	movdqu XMMWORD PTR [rbx+96], xmm0
	movdqu XMMWORD PTR [rbx+112], xmm0
	movdqu XMMWORD PTR [rbx+128], xmm0
	movdqu XMMWORD PTR [rbx+144], xmm0
	movdqu XMMWORD PTR [rbx+160], xmm0
	movdqu XMMWORD PTR [rbx+176], xmm0
	mov rbx, QWORD PTR [r15+192]
	mov rbp, QWORD PTR [r15+200]
	mov r12, QWORD PTR [r15+208]
	mov r13, QWORD PTR [r15+216]
	mov r14, QWORD PTR [r15+224]
	mov r15, QWORD PTR [r15+232]
	add rsp, 456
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
	sub rsp, 456
	.cfi_def_cfa_offset 480
	movdqu XMMWORD PTR [rsp+328], xmm0
	movdqu XMMWORD PTR [rsp+312], xmm0
	movdqu XMMWORD PTR [rsp+296], xmm0
	movdqu XMMWORD PTR [rsp+280], xmm0
	movdqu XMMWORD PTR [rsp+264], xmm0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	add rsp, 456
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
