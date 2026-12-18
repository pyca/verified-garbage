// The functions of `src/chacha20poly1305.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_chacha20_poly1305_seal_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body_ifma}
	add rsp, 8
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1760
	.cfi_def_cfa_offset 1808
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1808
	mov ecx, 1664
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1760
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	mov rax, r9
	sub rax, 449
	cmp rax, 191
	jb 20f
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body_ifma}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
21:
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1776
	.cfi_def_cfa_offset 1824
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1824
	mov ecx, 1664
22:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 22b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1776
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
20:
	.cfi_def_cfa_offset 40
	.cfi_offset 6, -16
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body_avx512vl}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_to_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	mov rax, r9
	sub rax, 449
	cmp rax, 191
	jb 20f
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body_ifma}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
21:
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1792
	.cfi_def_cfa_offset 1856
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1856
	mov ecx, 1792
22:
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-128], ymm0
	add ecx, -128
	jne 22b
	add rsp, 1792
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
20:
	.cfi_def_cfa_offset 56
	.cfi_offset 6, -16
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body_avx512vl}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_gather_ifma:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	mov rax, QWORD PTR [rsp+16]
	cmp rax, 961
	jb 20f
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 22f
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	add rdi, rcx
	sub r9, 1
22:
	cmp r9, 0
	je 23f
24:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 128
	jb 25f
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	mov r10d, 0
	sub r10, rdi
	and r10, 63
	mov r8, rcx
	sub r8, 128
	cmp r8, r10
	jb 27f
28:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+r10*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+r10*1+64]
	vmovdqu32 ZMMWORD PTR [rdi+r10*1], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+r10*1+64], zmm1
	add r10, 128
	cmp r8, r10
	jae 28b
27:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rcx*1-128]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1-64]
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-128], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-64], zmm1
	jmp 26f
25:
	cmp rcx, 64
	jb 29f
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1-64]
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-64], zmm1
	jmp 210f
29:
	cmp rcx, 32
	jb 211f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 212f
211:
	cmp rcx, 16
	jb 213f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 214f
213:
	cmp rcx, 8
	jb 215f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 216f
215:
	cmp rcx, 4
	jb 217f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 218f
217:
	mov r10d, 0
	cmp r10, rcx
	je 219f
220:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 220b
219:
218:
216:
214:
212:
210:
26:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 24b
23:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+8]
	mov r9, QWORD PTR [rsp]
	mov rax, QWORD PTR [rsp+72]
	mov r10, QWORD PTR [rsp+64]
	mov r11, QWORD PTR [rsp+56]
	cmp r9, 0
	je 221f
	mov r9, QWORD PTR [r8+8]
	mov r8, QWORD PTR [r8]
221:
	push rax
	.cfi_def_cfa_offset 112
	push r10
	.cfi_def_cfa_offset 120
	push r11
	.cfi_def_cfa_offset 128
	call {vg_chacha20_poly1305_seal_split_ifma}
	pop rax
	.cfi_def_cfa_offset 120
	pop rax
	.cfi_def_cfa_offset 112
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
	jmp 21f
20:
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 222f
223:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 128
	jb 224f
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	mov r10d, 0
	sub r10, rdi
	and r10, 63
	mov r8, rcx
	sub r8, 128
	cmp r8, r10
	jb 226f
227:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+r10*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+r10*1+64]
	vmovdqu32 ZMMWORD PTR [rdi+r10*1], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+r10*1+64], zmm1
	add r10, 128
	cmp r8, r10
	jae 227b
226:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi+rcx*1-128]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1-64]
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-128], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-64], zmm1
	jmp 225f
224:
	cmp rcx, 64
	jb 228f
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1-64]
	vmovdqu32 ZMMWORD PTR [rdi], zmm0
	vmovdqu32 ZMMWORD PTR [rdi+rcx*1-64], zmm1
	jmp 229f
228:
	cmp rcx, 32
	jb 230f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 231f
230:
	cmp rcx, 16
	jb 232f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 233f
232:
	cmp rcx, 8
	jb 234f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 235f
234:
	cmp rcx, 4
	jb 236f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 237f
236:
	mov r10d, 0
	cmp r10, rcx
	je 238f
239:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 239b
238:
237:
235:
233:
231:
229:
225:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 223b
222:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+56]
	mov r9, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsp+72]
	push rax
	.cfi_def_cfa_offset 112
	call {vg_chacha20_poly1305_seal_ifma_core}
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
21:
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1872
	.cfi_def_cfa_offset 1936
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1936
	mov ecx, 1792
240:
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	add ecx, -128
	jne 240b
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1872
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_avx512vl:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	mov eax, 0
	mov rax, r9
	mov r10, r9
	sub r10, 961
	cmp r10, 64
	mov r10, 0
	cmovb rax, r10
	cmp rax, 768
	jb 20f
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+16]
	mov r11, QWORD PTR [rsp+8]
	mov QWORD PTR [rax], rbx
	mov QWORD PTR [rax+8], rbp
	mov QWORD PTR [rax+16], r13
	mov QWORD PTR [rax+24], r14
	mov QWORD PTR [rax+32], r15
	mov QWORD PTR [rax+40], r12
	mov r15, rax
	mov r12, r11
	mov rbx, rdx
	mov rbp, rcx
	mov r14, r8
	mov r13, r9
	movabs rax, 3684054920433006693
	mov QWORD PTR [r15+64], rax
	movabs rax, 7719281312240119090
	mov QWORD PTR [r15+72], rax
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r15+80], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r15+88], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r15+96], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r15+104], rax
	mov eax, DWORD PTR [rsi]
	shl rax, 32
	mov QWORD PTR [r15+112], rax
	mov rax, QWORD PTR [rsi+4]
	mov QWORD PTR [r15+120], rax
	movabs rax, 3684054920433006693
	mov QWORD PTR [r15+608], rax
	movabs rax, 7719281312240119090
	mov QWORD PTR [r15+616], rax
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [r15+624], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [r15+632], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [r15+640], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [r15+648], rax
	mov eax, DWORD PTR [rsi]
	shl rax, 32
	mov QWORD PTR [r15+656], rax
	mov rax, QWORD PTR [rsi+4]
	mov QWORD PTR [r15+664], rax
	mov edx, 0
	cmp r13, 961
	jb 22f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 24f
	mov edx, 0
24:
	jmp 23f
22:
	mov rdx, r13
23:
	add rdx, 64
	vpxord zmm0, zmm0, zmm0
	mov ecx, 0
25:
	vmovdqu32 ZMMWORD PTR [r15+rcx*1+672], zmm0
	add rcx, 64
	cmp rcx, rdx
	jb 25b
	vzeroupper
	mov rdi, r15
	add rdi, 608
	mov rsi, r15
	add rsi, 672
	mov rcx, r15
	add rcx, 128
	mov r8, rsi
	call {vg_chacha20_xor_avx512vl}
	mov r15, rsi
	sub r15, 128
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 672
	call {vg_poly1305_init_core}
	mov r15, rdi
	sub r15, 448
	mov rdi, r15
	add rdi, 448
	mov rsi, rbx
	mov rdx, rbp
	shr rdx, 4
	je 26f
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
26:
	mov rdx, rbp
	and rdx, 15
	jne 27f
	je 29f
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	add rax, 1
	add rax, 1
29:
28:
	mov QWORD PTR [r15+592], rbp
	mov QWORD PTR [r15+600], r13
	cmp r13, 961
	jb 216f
	mov edx, 0
	cmp r13, 961
	jb 218f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 220f
	mov edx, 0
220:
	jmp 219f
218:
	mov rdx, r13
219:
	test rdx, rdx
	je 221f
	mov rsi, r15
	add rsi, 736
	mov ecx, 0
	mov rax, rdx
	shr rax, 6
	je 222f
223:
	vmovdqu32 zmm0, ZMMWORD PTR [r14+rcx*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1]
	vpxord zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [r14+rcx*1], zmm0
	add rcx, 64
	sub rax, 1
	jne 223b
222:
	mov rdi, r14
	add rdi, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 224f
225:
	mov r8, QWORD PTR [rdi+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 225b
224:
	cmp rcx, rdx
	je 226f
227:
	movzx eax, BYTE PTR [rdi+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 227b
226:
221:
	mov edx, 0
	cmp r13, 961
	jb 228f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 230f
	mov edx, 0
230:
	jmp 229f
228:
	mov rdx, r13
229:
	mov rax, rdx
	shr rax, 6
	add rax, 1
	mov DWORD PTR [r15+112], eax
	mov rsi, r14
	add rsi, rdx
	mov rax, r13
	sub rax, rdx
	mov rdx, rax
	mov rdi, r15
	add rdi, 64
	mov rcx, r15
	add rcx, 128
	mov r8, rsi
	call {vg_chacha20_xor_avx512vl}
	jmp 217f
216:
	mov rsi, r15
	add rsi, 736
	mov rdx, r13
	mov ecx, 0
	mov rax, rdx
	shr rax, 6
	je 231f
232:
	vmovdqu32 zmm0, ZMMWORD PTR [r14+rcx*1]
	vmovdqu32 zmm1, ZMMWORD PTR [rsi+rcx*1]
	vpxord zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [r14+rcx*1], zmm0
	add rcx, 64
	sub rax, 1
	jne 232b
231:
	mov rdi, r14
	add rdi, rcx
	add rsi, rcx
	sub rdx, rcx
	mov ecx, 0
	mov rax, rdx
	shr rax, 3
	je 233f
234:
	mov r8, QWORD PTR [rdi+rcx*1]
	xor r8, QWORD PTR [rsi+rcx*1]
	mov QWORD PTR [rdi+rcx*1], r8
	add rcx, 8
	sub rax, 1
	jne 234b
233:
	cmp rcx, rdx
	je 235f
236:
	movzx eax, BYTE PTR [rdi+rcx*1]
	movzx r8d, BYTE PTR [rsi+rcx*1]
	xor rax, r8
	mov BYTE PTR [rdi+rcx*1], al
	add rcx, 1
	cmp rcx, rdx
	jne 236b
235:
	mov rsi, r15
	add rsi, 128
217:
	mov r15, rsi
	sub r15, 128
	mov edx, 0
	cmp r13, 961
	jb 237f
	mov rdx, r13
	and rdx, 1023
	add rdx, 63
	and rdx, -64
	cmp rdx, 961
	jb 239f
	mov edx, 0
239:
	jmp 238f
237:
	mov rdx, r13
238:
	add rdx, 64
	vpxord zmm0, zmm0, zmm0
	mov ecx, 0
240:
	vmovdqu32 ZMMWORD PTR [r15+rcx*1+672], zmm0
	add rcx, 64
	cmp rcx, rdx
	jb 240b
	vzeroupper
	mov rdi, r15
	add rdi, 448
	mov rsi, r14
	mov rdx, r13
	shr rdx, 4
	je 241f
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
241:
	mov rdx, r13
	and rdx, 15
	jne 242f
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 592
	mov edx, 1
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
243:
	mov rdi, r15
	add rdi, 448
	mov esi, 0
	mov rdx, r12
	call {vg_poly1305_finalize_scratch}
	mov r15, rdi
	sub r15, 448
	mov rbx, QWORD PTR [r15]
	mov rbp, QWORD PTR [r15+8]
	mov r13, QWORD PTR [r15+16]
	mov r14, QWORD PTR [r15+24]
	mov r12, QWORD PTR [r15+40]
	mov r15, QWORD PTR [r15+32]
	add rsp, 1728
	.cfi_def_cfa_offset 40
21:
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1760
	.cfi_def_cfa_offset 1808
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1808
	mov ecx, 1664
249:
	vmovdqu YMMWORD PTR [rsp+rcx*1+64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	add ecx, -128
	jne 249b
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1760
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
27:
	.cfi_def_cfa_offset 1768
	.cfi_offset 6, -16
	jne 210f
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov rax, 0
	mov eax, 0
	add rax, 1
210:
	mov rsi, rbp
	sub rsi, rdx
	add rsi, rbx
	xor r9d, r9d
	cmp rdx, 8
	jb 211f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 213f
214:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 214b
213:
	jmp 212f
211:
215:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 215b
	mov rax, r9
	xor r9d, r9d
212:
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+8], r9
	mov edx, 1
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
	jmp 28b
242:
	.cfi_def_cfa_offset 1768
	.cfi_offset 6, -16
	mov rsi, r13
	sub rsi, rdx
	add rsi, r14
	xor r9d, r9d
	cmp rdx, 8
	jb 244f
	mov rax, QWORD PTR [rsi]
	add rsi, 8
	sub rdx, 8
	je 246f
247:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 247b
246:
	jmp 245f
244:
248:
	shl r9, 8
	movzx ecx, BYTE PTR [rsi+rdx*1-1]
	or r9, rcx
	sub rdx, 1
	jne 248b
	mov rax, r9
	xor r9d, r9d
245:
	mov rdi, r15
	add rdi, 448
	mov rsi, r15
	add rsi, 576
	mov QWORD PTR [rsi], rax
	mov QWORD PTR [rsi+8], r9
	mov edx, 2
	call {vg_poly1305_blocks_avx512}
	mov r15, rdi
	sub r15, 448
	jmp 243b
20:
	.cfi_def_cfa_offset 40
	.cfi_offset 6, -16
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body_avx512vl}
	add rsp, 8
	.cfi_def_cfa_offset 40
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_avx512vl:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	mov eax, 0
	mov rax, r9
	mov r10, r9
	sub r10, 961
	cmp r10, 64
	mov r10, 0
	cmovb rax, r10
	cmp rax, 768
	jb 20f
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body_avx512vl_large}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
21:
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1776
	.cfi_def_cfa_offset 1824
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1824
	mov ecx, 1664
22:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 22b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1776
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
20:
	.cfi_def_cfa_offset 40
	.cfi_offset 6, -16
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body_avx512vl}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_to_avx512vl:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	mov eax, 0
	mov rax, r9
	mov r10, r9
	sub r10, 961
	cmp r10, 64
	mov r10, 0
	cmovb rax, r10
	cmp rax, 768
	jb 20f
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body_avx512vl_large}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
21:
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1792
	.cfi_def_cfa_offset 1856
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1856
	mov ecx, 1792
22:
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-128], ymm0
	add ecx, -128
	jne 22b
	add rsp, 1792
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
20:
	.cfi_def_cfa_offset 56
	.cfi_offset 6, -16
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body_avx512vl}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_gather_avx512vl:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	mov rax, QWORD PTR [rsp+16]
	cmp rax, 1025
	jb 20f
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 22f
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	add rdi, rcx
	sub r9, 1
22:
	cmp r9, 0
	je 23f
24:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 64
	jb 25f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov r10d, 0
	sub r10, rdi
	and r10, 31
	mov r8, rcx
	sub r8, 64
	cmp r8, r10
	jb 27f
28:
	vmovdqu ymm0, YMMWORD PTR [rsi+r10*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+r10*1+32]
	vmovdqu YMMWORD PTR [rdi+r10*1], ymm0
	vmovdqu YMMWORD PTR [rdi+r10*1+32], ymm1
	add r10, 64
	cmp r8, r10
	jae 28b
27:
	vmovdqu ymm0, YMMWORD PTR [rsi+rcx*1-64]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 26f
25:
	cmp rcx, 32
	jb 29f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 210f
29:
	cmp rcx, 16
	jb 211f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 212f
211:
	cmp rcx, 8
	jb 213f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 214f
213:
	cmp rcx, 4
	jb 215f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 216f
215:
	mov r10d, 0
	cmp r10, rcx
	je 217f
218:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 218b
217:
216:
214:
212:
210:
26:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 24b
23:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+8]
	mov r9, QWORD PTR [rsp]
	mov rax, QWORD PTR [rsp+72]
	mov r10, QWORD PTR [rsp+64]
	mov r11, QWORD PTR [rsp+56]
	cmp r9, 0
	je 219f
	mov r9, QWORD PTR [r8+8]
	mov r8, QWORD PTR [r8]
219:
	push rax
	.cfi_def_cfa_offset 112
	push r10
	.cfi_def_cfa_offset 120
	push r11
	.cfi_def_cfa_offset 128
	call {vg_chacha20_poly1305_seal_split_avx512vl}
	pop rax
	.cfi_def_cfa_offset 120
	pop rax
	.cfi_def_cfa_offset 112
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
	jmp 21f
20:
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 220f
221:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 64
	jb 222f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov r10d, 0
	sub r10, rdi
	and r10, 31
	mov r8, rcx
	sub r8, 64
	cmp r8, r10
	jb 224f
225:
	vmovdqu ymm0, YMMWORD PTR [rsi+r10*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+r10*1+32]
	vmovdqu YMMWORD PTR [rdi+r10*1], ymm0
	vmovdqu YMMWORD PTR [rdi+r10*1+32], ymm1
	add r10, 64
	cmp r8, r10
	jae 225b
224:
	vmovdqu ymm0, YMMWORD PTR [rsi+rcx*1-64]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 223f
222:
	cmp rcx, 32
	jb 226f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 227f
226:
	cmp rcx, 16
	jb 228f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 229f
228:
	cmp rcx, 8
	jb 230f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 231f
230:
	cmp rcx, 4
	jb 232f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 233f
232:
	mov r10d, 0
	cmp r10, rcx
	je 234f
235:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 235b
234:
233:
231:
229:
227:
223:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 221b
220:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+56]
	mov r9, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsp+72]
	push rax
	.cfi_def_cfa_offset 112
	call {vg_chacha20_poly1305_seal_avx512vl_core}
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
21:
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1872
	.cfi_def_cfa_offset 1936
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1936
	mov ecx, 1792
236:
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	add ecx, -128
	jne 236b
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1872
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	mov eax, 0
	mov rax, r9
	mov r10, r9
	sub r10, 961
	cmp r10, 64
	mov r10, 0
	cmovb rax, r10
	cmp rax, 640
	jb 20f
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body_avx512}
	add rsp, 8
	.cfi_def_cfa_offset 40
21:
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1760
	.cfi_def_cfa_offset 1808
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1808
	mov ecx, 1664
22:
	vmovdqu YMMWORD PTR [rsp+rcx*1+64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	add ecx, -128
	jne 22b
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1760
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
20:
	.cfi_def_cfa_offset 40
	.cfi_offset 6, -16
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body_avx2}
	add rsp, 8
	.cfi_def_cfa_offset 40
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	mov eax, 0
	mov rax, r9
	mov r10, r9
	sub r10, 961
	cmp r10, 64
	mov r10, 0
	cmovb rax, r10
	cmp rax, 640
	jb 20f
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body_avx512}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
21:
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1776
	.cfi_def_cfa_offset 1824
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1824
	mov ecx, 1664
22:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 22b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1776
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
20:
	.cfi_def_cfa_offset 40
	.cfi_offset 6, -16
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body_avx2}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_to_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	mov eax, 0
	mov rax, r9
	mov r10, r9
	sub r10, 961
	cmp r10, 64
	mov r10, 0
	cmovb rax, r10
	cmp rax, 640
	jb 20f
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body_avx512}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
21:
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1792
	.cfi_def_cfa_offset 1856
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1856
	mov ecx, 1792
22:
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-128], ymm0
	add ecx, -128
	jne 22b
	add rsp, 1792
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
20:
	.cfi_def_cfa_offset 56
	.cfi_offset 6, -16
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body_avx2}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
	jmp 21b
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_gather_avx512:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	mov rax, QWORD PTR [rsp+16]
	cmp rax, 1025
	jb 20f
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 22f
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	add rdi, rcx
	sub r9, 1
22:
	cmp r9, 0
	je 23f
24:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 64
	jb 25f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov r10d, 0
	sub r10, rdi
	and r10, 31
	mov r8, rcx
	sub r8, 64
	cmp r8, r10
	jb 27f
28:
	vmovdqu ymm0, YMMWORD PTR [rsi+r10*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+r10*1+32]
	vmovdqu YMMWORD PTR [rdi+r10*1], ymm0
	vmovdqu YMMWORD PTR [rdi+r10*1+32], ymm1
	add r10, 64
	cmp r8, r10
	jae 28b
27:
	vmovdqu ymm0, YMMWORD PTR [rsi+rcx*1-64]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 26f
25:
	cmp rcx, 32
	jb 29f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 210f
29:
	cmp rcx, 16
	jb 211f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 212f
211:
	cmp rcx, 8
	jb 213f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 214f
213:
	cmp rcx, 4
	jb 215f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 216f
215:
	mov r10d, 0
	cmp r10, rcx
	je 217f
218:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 218b
217:
216:
214:
212:
210:
26:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 24b
23:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+8]
	mov r9, QWORD PTR [rsp]
	mov rax, QWORD PTR [rsp+72]
	mov r10, QWORD PTR [rsp+64]
	mov r11, QWORD PTR [rsp+56]
	cmp r9, 0
	je 219f
	mov r9, QWORD PTR [r8+8]
	mov r8, QWORD PTR [r8]
219:
	push rax
	.cfi_def_cfa_offset 112
	push r10
	.cfi_def_cfa_offset 120
	push r11
	.cfi_def_cfa_offset 128
	call {vg_chacha20_poly1305_seal_split_avx512}
	pop rax
	.cfi_def_cfa_offset 120
	pop rax
	.cfi_def_cfa_offset 112
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
	jmp 21f
20:
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 220f
221:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 64
	jb 222f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov r10d, 0
	sub r10, rdi
	and r10, 31
	mov r8, rcx
	sub r8, 64
	cmp r8, r10
	jb 224f
225:
	vmovdqu ymm0, YMMWORD PTR [rsi+r10*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+r10*1+32]
	vmovdqu YMMWORD PTR [rdi+r10*1], ymm0
	vmovdqu YMMWORD PTR [rdi+r10*1+32], ymm1
	add r10, 64
	cmp r8, r10
	jae 225b
224:
	vmovdqu ymm0, YMMWORD PTR [rsi+rcx*1-64]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 223f
222:
	cmp rcx, 32
	jb 226f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 227f
226:
	cmp rcx, 16
	jb 228f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 229f
228:
	cmp rcx, 8
	jb 230f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 231f
230:
	cmp rcx, 4
	jb 232f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 233f
232:
	mov r10d, 0
	cmp r10, rcx
	je 234f
235:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 235b
234:
233:
231:
229:
227:
223:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 221b
220:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+56]
	mov r9, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsp+72]
	push rax
	.cfi_def_cfa_offset 112
	call {vg_chacha20_poly1305_seal_avx512_core}
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
21:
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1872
	.cfi_def_cfa_offset 1936
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1936
	mov ecx, 1792
236:
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	add ecx, -128
	jne 236b
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1872
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body_avx2}
	add rsp, 8
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1760
	.cfi_def_cfa_offset 1808
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1808
	mov ecx, 1664
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+64], ymm0
	vmovdqu YMMWORD PTR [rsp+32], ymm0
	vmovdqu YMMWORD PTR [rsp], ymm0
	add rsp, 1760
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body_avx2}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1776
	.cfi_def_cfa_offset 1824
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1824
	mov ecx, 1664
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1+80], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	add ecx, -128
	jne 20b
	vmovdqu YMMWORD PTR [rsp+80], ymm0
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1776
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_to_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body_avx2}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1792
	.cfi_def_cfa_offset 1856
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1856
	mov ecx, 1792
20:
	vmovdqu YMMWORD PTR [rsp+rcx*1-32], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-96], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-128], ymm0
	add ecx, -128
	jne 20b
	add rsp, 1792
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_gather_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 20f
21:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 64
	jb 22f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	mov r10d, 0
	sub r10, rdi
	and r10, 31
	mov r8, rcx
	sub r8, 64
	cmp r8, r10
	jb 24f
25:
	vmovdqu ymm0, YMMWORD PTR [rsi+r10*1]
	vmovdqu ymm1, YMMWORD PTR [rsi+r10*1+32]
	vmovdqu YMMWORD PTR [rdi+r10*1], ymm0
	vmovdqu YMMWORD PTR [rdi+r10*1+32], ymm1
	add r10, 64
	cmp r8, r10
	jae 25b
24:
	vmovdqu ymm0, YMMWORD PTR [rsi+rcx*1-64]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi+rcx*1-64], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 23f
22:
	cmp rcx, 32
	jb 26f
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rsi+rcx*1-32]
	vmovdqu YMMWORD PTR [rdi], ymm0
	vmovdqu YMMWORD PTR [rdi+rcx*1-32], ymm1
	jmp 27f
26:
	cmp rcx, 16
	jb 28f
	vmovdqu xmm0, XMMWORD PTR [rsi]
	vmovdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	vmovdqu XMMWORD PTR [rdi], xmm0
	vmovdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 29f
28:
	cmp rcx, 8
	jb 210f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 211f
210:
	cmp rcx, 4
	jb 212f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 213f
212:
	mov r10d, 0
	cmp r10, rcx
	je 214f
215:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 215b
214:
213:
211:
29:
27:
23:
	vzeroupper
	add rdi, rcx
	sub r9, 1
	jne 21b
20:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+56]
	mov r9, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsp+72]
	push rax
	.cfi_def_cfa_offset 112
	call {vg_chacha20_poly1305_seal_avx2_core}
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1872
	.cfi_def_cfa_offset 1936
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1936
	mov ecx, 1792
216:
	vmovdqu YMMWORD PTR [rsp+rcx*1+48], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1+16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-16], ymm0
	vmovdqu YMMWORD PTR [rsp+rcx*1-48], ymm0
	add ecx, -128
	jne 216b
	vmovdqu YMMWORD PTR [rsp+48], ymm0
	vmovdqu YMMWORD PTR [rsp+16], ymm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1872
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_ssse3:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body_ssse3}
	add rsp, 8
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1760
	.cfi_def_cfa_offset 1808
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1808
	mov ecx, 1728
20:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1760
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_ssse3:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body_ssse3}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1776
	.cfi_def_cfa_offset 1824
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1824
	mov ecx, 1728
20:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1776
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_to_ssse3:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body_ssse3}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1792
	.cfi_def_cfa_offset 1856
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1856
	mov ecx, 1792
20:
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-64], xmm0
	sub ecx, 64
	jne 20b
	add rsp, 1792
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_gather_ssse3:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 20f
21:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 32
	jb 22f
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	mov r10d, 0
	sub r10, rdi
	and r10, 15
	mov r8, rcx
	sub r8, 32
	cmp r8, r10
	jb 24f
25:
	movdqu xmm0, XMMWORD PTR [rsi+r10*1]
	movdqu xmm1, XMMWORD PTR [rsi+r10*1+16]
	movdqu XMMWORD PTR [rdi+r10*1], xmm0
	movdqu XMMWORD PTR [rdi+r10*1+16], xmm1
	add r10, 32
	cmp r8, r10
	jae 25b
24:
	movdqu xmm0, XMMWORD PTR [rsi+rcx*1-32]
	movdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	movdqu XMMWORD PTR [rdi+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 23f
22:
	cmp rcx, 16
	jb 26f
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 27f
26:
	cmp rcx, 8
	jb 28f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 29f
28:
	cmp rcx, 4
	jb 210f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 211f
210:
	mov r10d, 0
	cmp r10, rcx
	je 212f
213:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 213b
212:
211:
29:
27:
23:
	add rdi, rcx
	sub r9, 1
	jne 21b
20:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+56]
	mov r9, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsp+72]
	push rax
	.cfi_def_cfa_offset 112
	call {vg_chacha20_poly1305_seal_ssse3_core}
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1872
	.cfi_def_cfa_offset 1936
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1936
	mov ecx, 1856
214:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 214b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1872
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 8
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov rax, QWORD PTR [rsp+16]
	mov QWORD PTR [rsp], rax
	call {vg_chacha20_poly1305_seal_body}
	add rsp, 8
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1760
	.cfi_def_cfa_offset 1808
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1808
	mov ecx, 1728
20:
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1760
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 24
	.cfi_def_cfa_offset 40
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 40
	mov rax, QWORD PTR [rsp+40]
	mov QWORD PTR [rsp+8], rax
	xor eax, eax
	sub rsp, 1728
	.cfi_def_cfa_offset 1768
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1768
	mov rax, QWORD PTR [rsp+1736]
	mov QWORD PTR [rsp+8], rax
	mov rax, rsp
	add rax, 24
	mov QWORD PTR [rsp+16], rax
	mov r11, r8
	mov rax, QWORD PTR [rsp+16]
	mov r10, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1776
	push rax
	.cfi_def_cfa_offset 1784
	push r10
	.cfi_def_cfa_offset 1792
	call {vg_chacha20_poly1305_open_body}
	pop r10
	.cfi_def_cfa_offset 1784
	pop r10
	.cfi_def_cfa_offset 1776
	pop r10
	.cfi_def_cfa_offset 1768
	add rsp, 1728
	.cfi_def_cfa_offset 40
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
	.cfi_def_cfa_offset 48
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 48
	mov QWORD PTR [rsp], r11
	sub rsp, 1776
	.cfi_def_cfa_offset 1824
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1824
	mov ecx, 1728
20:
	movdqu XMMWORD PTR [rsp+rcx*1+32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1+16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	sub ecx, 64
	jne 20b
	movdqu XMMWORD PTR [rsp+32], xmm0
	movdqu XMMWORD PTR [rsp+16], xmm0
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1776
	.cfi_def_cfa_offset 48
	add rsp, 8
	.cfi_def_cfa_offset 40
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	add rsp, 24
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_open_to:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	sub rsp, 1744
	.cfi_def_cfa_offset 1800
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1800
	mov rax, QWORD PTR [rsp+1752]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+1760]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+1768]
	mov QWORD PTR [rsp+24], rax
	mov rax, rsp
	add rax, 40
	mov QWORD PTR [rsp+32], rax
	mov rax, QWORD PTR [rsp+32]
	mov r10, QWORD PTR [rsp+24]
	mov r11, r8
	mov r8, QWORD PTR [rsp+8]
	push r11
	.cfi_def_cfa_offset 1808
	push rax
	.cfi_def_cfa_offset 1816
	push r10
	.cfi_def_cfa_offset 1824
	call {vg_chacha20_poly1305_open_body}
	pop r10
	.cfi_def_cfa_offset 1816
	pop r10
	.cfi_def_cfa_offset 1808
	pop r10
	.cfi_def_cfa_offset 1800
	add rsp, 1744
	.cfi_def_cfa_offset 56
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1792
	.cfi_def_cfa_offset 1856
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1856
	mov ecx, 1792
20:
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-64], xmm0
	sub ecx, 64
	jne 20b
	add rsp, 1792
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6

vg_chacha20_poly1305_seal_gather:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	push rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	sub rsp, 40
	.cfi_def_cfa_offset 56
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 56
	mov rax, QWORD PTR [rsp+56]
	mov QWORD PTR [rsp+8], rax
	mov rax, QWORD PTR [rsp+64]
	mov QWORD PTR [rsp+16], rax
	mov rax, QWORD PTR [rsp+72]
	mov QWORD PTR [rsp+24], rax
	xor eax, eax
	push rdi
	.cfi_def_cfa_offset 64
	push rsi
	.cfi_def_cfa_offset 72
	push rdx
	.cfi_def_cfa_offset 80
	push rcx
	.cfi_def_cfa_offset 88
	push r8
	.cfi_def_cfa_offset 96
	push r9
	.cfi_def_cfa_offset 104
	mov r11, r8
	mov rdi, QWORD PTR [rsp+56]
	cmp r9, 0
	je 20f
21:
	mov rsi, QWORD PTR [r11]
	mov rcx, QWORD PTR [r11+8]
	add r11, 16
	cmp rcx, 32
	jb 22f
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu XMMWORD PTR [rdi], xmm0
	mov r10d, 0
	sub r10, rdi
	and r10, 15
	mov r8, rcx
	sub r8, 32
	cmp r8, r10
	jb 24f
25:
	movdqu xmm0, XMMWORD PTR [rsi+r10*1]
	movdqu xmm1, XMMWORD PTR [rsi+r10*1+16]
	movdqu XMMWORD PTR [rdi+r10*1], xmm0
	movdqu XMMWORD PTR [rdi+r10*1+16], xmm1
	add r10, 32
	cmp r8, r10
	jae 25b
24:
	movdqu xmm0, XMMWORD PTR [rsi+rcx*1-32]
	movdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	movdqu XMMWORD PTR [rdi+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 23f
22:
	cmp rcx, 16
	jb 26f
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqu xmm1, XMMWORD PTR [rsi+rcx*1-16]
	movdqu XMMWORD PTR [rdi], xmm0
	movdqu XMMWORD PTR [rdi+rcx*1-16], xmm1
	jmp 27f
26:
	cmp rcx, 8
	jb 28f
	mov rax, QWORD PTR [rsi]
	mov r8, QWORD PTR [rsi+rcx*1-8]
	mov QWORD PTR [rdi], rax
	mov QWORD PTR [rdi+rcx*1-8], r8
	jmp 29f
28:
	cmp rcx, 4
	jb 210f
	mov eax, DWORD PTR [rsi]
	mov r8d, DWORD PTR [rsi+rcx*1-4]
	mov DWORD PTR [rdi], eax
	mov DWORD PTR [rdi+rcx*1-4], r8d
	jmp 211f
210:
	mov r10d, 0
	cmp r10, rcx
	je 212f
213:
	movzx eax, BYTE PTR [rsi+r10*1]
	mov BYTE PTR [rdi+r10*1], al
	add r10, 1
	cmp r10, rcx
	jne 213b
212:
211:
29:
27:
23:
	add rdi, rcx
	sub r9, 1
	jne 21b
20:
	mov rdi, QWORD PTR [rsp+40]
	mov rsi, QWORD PTR [rsp+32]
	mov rdx, QWORD PTR [rsp+24]
	mov rcx, QWORD PTR [rsp+16]
	mov r8, QWORD PTR [rsp+56]
	mov r9, QWORD PTR [rsp+64]
	mov rax, QWORD PTR [rsp+72]
	push rax
	.cfi_def_cfa_offset 112
	call {vg_chacha20_poly1305_seal_core}
	pop rax
	.cfi_def_cfa_offset 104
	pop rax
	.cfi_def_cfa_offset 96
	pop rax
	.cfi_def_cfa_offset 88
	pop rax
	.cfi_def_cfa_offset 80
	pop rax
	.cfi_def_cfa_offset 72
	pop rax
	.cfi_def_cfa_offset 64
	pop rax
	.cfi_def_cfa_offset 56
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
	.cfi_def_cfa_offset 64
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 64
	mov QWORD PTR [rsp], r11
	sub rsp, 1872
	.cfi_def_cfa_offset 1936
	test byte ptr [rsp], 0
	.cfi_def_cfa_offset 1936
	mov ecx, 1856
214:
	movdqu XMMWORD PTR [rsp+rcx*1], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-16], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-32], xmm0
	movdqu XMMWORD PTR [rsp+rcx*1-48], xmm0
	sub ecx, 64
	jne 214b
	movdqu XMMWORD PTR [rsp], xmm0
	add rsp, 1872
	.cfi_def_cfa_offset 64
	add rsp, 8
	.cfi_def_cfa_offset 56
	xor eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	mov r11d, 0
	mov QWORD PTR [rsp+8], r11
	mov QWORD PTR [rsp+16], r11
	mov QWORD PTR [rsp+24], r11
	add rsp, 40
	.cfi_def_cfa_offset 16
	xor r11d, r11d
	pop rbp
	.cfi_def_cfa_offset 8
	.cfi_same_value 6
	ret
	.cfi_endproc
	.p2align 6
