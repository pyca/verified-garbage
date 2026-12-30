// The functions of `src/blowfish.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_blowfish_expand_key:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 40
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	lea r8, {VG_BLOWFISH_INIT}
	mov r10d, 0
20:
	mov r11d, 0
	xor r11, QWORD PTR [r8+r10*1]
	mov QWORD PTR [rdx+r10*1], r11
	add r10, 8
	cmp r10, 4168
	jne 20b
	mov r10d, 0
	mov r8d, 0
21:
	mov r11d, 0
	movzx eax, BYTE PTR [rdi+r10*1]
	shl r11d, 8
	or r11d, eax
	add r10, 1
	cmp r10, rsi
	je 22f
	jmp 23f
22:
	mov r10d, 0
23:
	movzx eax, BYTE PTR [rdi+r10*1]
	shl r11d, 8
	or r11d, eax
	add r10, 1
	cmp r10, rsi
	je 24f
	jmp 25f
24:
	mov r10d, 0
25:
	movzx eax, BYTE PTR [rdi+r10*1]
	shl r11d, 8
	or r11d, eax
	add r10, 1
	cmp r10, rsi
	je 26f
	jmp 27f
26:
	mov r10d, 0
27:
	movzx eax, BYTE PTR [rdi+r10*1]
	shl r11d, 8
	or r11d, eax
	add r10, 1
	cmp r10, rsi
	je 28f
	jmp 29f
28:
	mov r10d, 0
29:
	mov eax, DWORD PTR [rdx+r8*1+4096]
	xor eax, r11d
	mov DWORD PTR [rdx+r8*1+4096], eax
	add r8, 4
	cmp r8, 72
	jne 21b
	movabs r11, 281479271743489
	movq xmm13, r11
	movabs r11, 281479271743489
	movq xmm12, r11
	punpcklqdq xmm13, xmm12
	movabs r11, 4503668347895824
	movq xmm14, r11
	movabs r11, 4503668347895824
	movq xmm12, r11
	punpcklqdq xmm14, xmm12
	movabs r11, 71777214294589695
	movq xmm15, r11
	movabs r11, 71777214294589695
	movq xmm12, r11
	punpcklqdq xmm15, xmm12
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	mov edi, 0
	mov esi, 9
210:
	call {vg_blowfish_key_encrypt}
	movdqu XMMWORD PTR [rcx], xmm1
	movdqu XMMWORD PTR [rcx+16], xmm0
	mov r11d, DWORD PTR [rcx]
	movq xmm0, r11
	mov DWORD PTR [rdx+rdi*1+4096], r11d
	mov r11d, DWORD PTR [rcx+16]
	movq xmm1, r11
	mov DWORD PTR [rdx+rdi*1+4100], r11d
	add rdi, 8
	sub rsi, 1
	jne 210b
	mov edi, 0
	mov esi, 512
211:
	call {vg_blowfish_key_encrypt}
	movdqu XMMWORD PTR [rcx], xmm1
	movdqu XMMWORD PTR [rcx+16], xmm0
	mov r11d, DWORD PTR [rcx]
	movq xmm0, r11
	mov BYTE PTR [rdx+rdi*1], r11b
	shr r11d, 8
	mov BYTE PTR [rdx+rdi*1+256], r11b
	shr r11d, 8
	mov BYTE PTR [rdx+rdi*1+512], r11b
	shr r11d, 8
	mov BYTE PTR [rdx+rdi*1+768], r11b
	mov r11d, DWORD PTR [rcx+16]
	movq xmm1, r11
	mov BYTE PTR [rdx+rdi*1+1], r11b
	shr r11d, 8
	mov BYTE PTR [rdx+rdi*1+257], r11b
	shr r11d, 8
	mov BYTE PTR [rdx+rdi*1+513], r11b
	shr r11d, 8
	mov BYTE PTR [rdx+rdi*1+769], r11b
	add rdi, 2
	test rdi, 255
	je 212f
	jmp 213f
212:
	add rdi, 768
213:
	sub rsi, 1
	jne 211b
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	movdqu XMMWORD PTR [rsp+24], xmm0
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
	sub rsp, 40
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 40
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

vg_blowfish_ecb_encrypt:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 264
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	mov r11, 4
	movq xmm5, r11
	mov eax, 0
	call {vg_blowfish_ecb_crypt}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 264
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
	sub rsp, 264
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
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
	add rsp, 264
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

vg_blowfish_ecb_decrypt:
	push rbp
	mov rbp, rsp
	push rbx
	sub rsp, 264
	test byte ptr [rsp], 0
	mov rcx, rsp
	add rcx, 8
	mov r11, -4
	movq xmm5, r11
	mov eax, 68
	call {vg_blowfish_ecb_crypt}
	pxor xmm0, xmm0
	mov r11d, 0
	movdqu XMMWORD PTR [rsp+8], xmm0
	add rsp, 264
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
	sub rsp, 264
	test byte ptr [rsp], 0
	movdqu XMMWORD PTR [rsp+248], xmm0
	movdqu XMMWORD PTR [rsp+232], xmm0
	movdqu XMMWORD PTR [rsp+216], xmm0
	movdqu XMMWORD PTR [rsp+200], xmm0
	movdqu XMMWORD PTR [rsp+184], xmm0
	movdqu XMMWORD PTR [rsp+168], xmm0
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
	add rsp, 264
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
