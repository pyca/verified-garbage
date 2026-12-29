// The functions of `src/x448.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_x448_exchange_adx:
	push rbp
	mov rbp, rsp
	push rbx
	push rdi
	call {vg_x448_adx}
	pop rdx
	mov rcx, 0
	movzx eax, BYTE PTR [rdx]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+1]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+2]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+3]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+4]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+5]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+6]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+7]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+8]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+9]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+10]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+11]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+12]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+13]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+14]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+15]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+16]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+17]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+18]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+19]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+20]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+21]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+22]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+23]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+24]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+25]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+26]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+27]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+28]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+29]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+30]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+31]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+32]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+33]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+34]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+35]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+36]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+37]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+38]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+39]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+40]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+41]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+42]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+43]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+44]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+45]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+46]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+47]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+48]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+49]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+50]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+51]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+52]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+53]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+54]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+55]
	or rcx, rax
	sub rcx, 1
	shr rcx, 63
	xor rcx, 1
	mov rax, rcx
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
	sub rsp, 24
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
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
	ret
	.p2align 6

vg_x448_base_adx:
	push rbp
	mov rbp, rsp
	push rbx
	mov rcx, rdx
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r15, rdi
	mov rdi, rcx
	mov r8d, 5
	mov r9d, 0
	mov r10d, 0
	mov r11d, 0
	mov r12d, 0
	mov r13d, 0
	mov r14d, 0
	call {vg_x448_ladder_init}
	xor ebx, ebx
20:
	call {vg_x448_scalar_bits}
	jne 20b
	xor eax, eax
	mov BYTE PTR [rdi+2048], al
	mov BYTE PTR [rdi+2049], al
	mov eax, 1
	mov BYTE PTR [rdi+2495], al
	mov rsi, r15
	call {vg_x448_ladder_adx}
	call {vg_x448_last_swap}
	mov r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+216]
	mov r12, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov ebx, 1
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 1024
	mov edx, 1024
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 4
	mov eax, 1088
	mov edx, 1088
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 8
	mov eax, 1152
	mov edx, 1152
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 16
	mov eax, 1216
	mov edx, 1216
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 32
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 64
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 64
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 16
	mov eax, 1216
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 8
	mov eax, 1152
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 4
	mov eax, 1088
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 1024
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 1
	mov eax, 192
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 223
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	mov ebx, 2
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul_adx}
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 128
	mov rbx, rdi
	add rbx, 1408
	call {vg_gf448_r64_mul_adx}
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	movq rbx, xmm6
	movq rsi, xmm7
	call {vg_x448_encode}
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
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

vg_x448_exchange:
	push rbp
	mov rbp, rsp
	push rbx
	push rdi
	call {vg_x448}
	pop rdx
	mov rcx, 0
	movzx eax, BYTE PTR [rdx]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+1]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+2]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+3]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+4]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+5]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+6]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+7]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+8]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+9]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+10]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+11]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+12]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+13]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+14]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+15]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+16]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+17]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+18]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+19]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+20]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+21]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+22]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+23]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+24]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+25]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+26]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+27]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+28]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+29]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+30]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+31]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+32]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+33]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+34]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+35]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+36]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+37]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+38]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+39]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+40]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+41]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+42]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+43]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+44]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+45]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+46]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+47]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+48]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+49]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+50]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+51]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+52]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+53]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+54]
	or rcx, rax
	movzx eax, BYTE PTR [rdx+55]
	or rcx, rax
	sub rcx, 1
	shr rcx, 63
	xor rcx, 1
	mov rax, rcx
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
	sub rsp, 24
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	mov QWORD PTR [rsp], r11
	add rsp, 24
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
	ret
	.p2align 6

vg_x448_base:
	push rbp
	mov rbp, rsp
	push rbx
	mov rcx, rdx
	mov QWORD PTR [rcx], rbx
	mov QWORD PTR [rcx+16], r12
	mov QWORD PTR [rcx+24], r13
	mov QWORD PTR [rcx+32], r14
	mov QWORD PTR [rcx+40], r15
	mov r15, rdi
	mov rdi, rcx
	mov r8d, 5
	mov r9d, 0
	mov r10d, 0
	mov r11d, 0
	mov r12d, 0
	mov r13d, 0
	mov r14d, 0
	call {vg_x448_ladder_init}
	xor ebx, ebx
20:
	call {vg_x448_scalar_bits}
	jne 20b
	xor eax, eax
	mov BYTE PTR [rdi+2048], al
	mov BYTE PTR [rdi+2049], al
	mov eax, 1
	mov BYTE PTR [rdi+2495], al
	mov rsi, r15
	call {vg_x448_ladder}
	call {vg_x448_last_swap}
	mov r8, QWORD PTR [rdi+192]
	mov r9, QWORD PTR [rdi+200]
	mov r10, QWORD PTR [rdi+208]
	mov r11, QWORD PTR [rdi+216]
	mov r12, QWORD PTR [rdi+224]
	mov r13, QWORD PTR [rdi+232]
	mov r14, QWORD PTR [rdi+240]
	mov QWORD PTR [rdi+1408], r8
	mov QWORD PTR [rdi+1416], r9
	mov QWORD PTR [rdi+1424], r10
	mov QWORD PTR [rdi+1432], r11
	mov QWORD PTR [rdi+1440], r12
	mov QWORD PTR [rdi+1448], r13
	mov QWORD PTR [rdi+1456], r14
	mov ebx, 1
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 1024
	mov edx, 1024
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 4
	mov eax, 1088
	mov edx, 1088
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 8
	mov eax, 1152
	mov edx, 1152
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 16
	mov eax, 1216
	mov edx, 1216
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 32
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 64
	mov eax, 1280
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 64
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 16
	mov eax, 1216
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 8
	mov eax, 1152
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 4
	mov eax, 1088
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 1024
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 1
	mov eax, 192
	mov edx, 1280
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 223
	mov eax, 1280
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	mov ebx, 2
	mov eax, 192
	mov edx, 960
	call {vg_gf448_r64_sqn_mul}
	movq xmm6, rbx
	movq xmm7, rsi
	mov rsi, rdi
	add rsi, 128
	mov rcx, rdi
	add rcx, 1408
	call {vg_gf448_r64_mul}
	mov QWORD PTR [rdi+128], r8
	mov QWORD PTR [rdi+136], r9
	mov QWORD PTR [rdi+144], r10
	mov QWORD PTR [rdi+152], r11
	mov QWORD PTR [rdi+160], r12
	mov QWORD PTR [rdi+168], r13
	mov QWORD PTR [rdi+176], r14
	movq rbx, xmm6
	movq rsi, xmm7
	call {vg_x448_encode}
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
	sub rsp, 8
	test byte ptr [rsp], 0
	mov QWORD PTR [rsp], r11
	add rsp, 8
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
