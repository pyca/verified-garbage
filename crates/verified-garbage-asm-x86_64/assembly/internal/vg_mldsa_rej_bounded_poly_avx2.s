// The functions of `src/internal/vg_mldsa_rej_bounded_poly_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_bounded_poly_avx2:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
	cmp esi, 2
	je 20f
	cmp r8d, 0
	mov QWORD PTR [rcx+2024], rbx
	mov QWORD PTR [rcx+2032], rbp
	mov QWORD PTR [rcx+2040], r12
	mov rbx, rcx
	mov rbp, rdx
	mov rcx, rdi
	mov r8d, 66
	je 22f
	mov r12d, 136
	jmp 23f
22:
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	mov esi, 136
	xor edx, edx
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 840
	mov r8d, 272
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov r12, rax
23:
	mov rsi, rbx
	add rsi, 840
	mov r9, rbx
	add r9, 1384
	mov ecx, 272
	xor edi, edi
	lea r11, {VG_MLDSA_BOUNDED_TBL}
	vmovdqu ymm8, YMMWORD PTR [r11]
	vmovdqu ymm9, YMMWORD PTR [r11+32]
	vmovdqu ymm10, YMMWORD PTR [r11+64]
	lea r11, {VG_MLKEM_SAMPLE_TBL}
24:
	vbroadcasti128 ymm0, XMMWORD PTR [rsi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [r9+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [r9+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 8
	sub rcx, 8
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 24b
	vzeroupper
	cmp rdi, 256
	jb 25f
	jmp 26f
25:
	mov QWORD PTR [rbx+2016], rdi
	mov rdi, rbx
	mov esi, 136
	mov rdx, r12
	mov rcx, rbx
	add rcx, 1112
	mov r8d, 272
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov rsi, rbx
	add rsi, 1112
	mov r9, rbx
	add r9, 1384
	mov ecx, 272
	mov rdi, QWORD PTR [rbx+2016]
27:
	movzx eax, BYTE PTR [rsi]
	mov edx, eax
	and edx, 15
	shr eax, 4
	mov WORD PTR [r9+rdi*2], dx
	cmp edx, 9
	adc rdi, 0
	mov WORD PTR [r9+rdi*2], ax
	cmp eax, 9
	adc rdi, 0
	add rsi, 1
	sub rcx, 1
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 27b
26:
	mov eax, 262148
	movq xmm4, rax
	pshufd xmm4, xmm4, 0
	mov eax, -536748031
	movq xmm5, rax
	pshufd xmm5, xmm5, 0
	mov eax, 8323199
	movq xmm6, rax
	pshufd xmm6, xmm6, 0
	mov rsi, rbx
	add rsi, 1384
	mov rdx, rbp
	mov ecx, 32
28:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqa xmm1, xmm4
	psubw xmm1, xmm0
	movdqa xmm2, xmm1
	psraw xmm2, 15
	movdqa xmm3, xmm2
	pand xmm3, xmm5
	paddw xmm1, xmm3
	pand xmm2, xmm6
	movdqa xmm0, xmm1
	punpcklwd xmm0, xmm2
	punpckhwd xmm1, xmm2
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu XMMWORD PTR [rdx+16], xmm1
	add rsi, 16
	add rdx, 32
	sub rcx, 1
	jne 28b
	mov rax, rdi
	shr rax, 8
	mov rbp, QWORD PTR [rbx+2032]
	mov r12, QWORD PTR [rbx+2040]
	mov rbx, QWORD PTR [rbx+2024]
	jmp 21f
20:
	cmp r8d, 0
	mov QWORD PTR [rcx+2024], rbx
	mov QWORD PTR [rcx+2032], rbp
	mov QWORD PTR [rcx+2040], r12
	mov rbx, rcx
	mov rbp, rdx
	mov rcx, rdi
	mov r8d, 66
	je 29f
	mov r12d, 136
	jmp 210f
29:
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	mov esi, 136
	xor edx, edx
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch}
	mov rdi, rbx
	mov esi, 136
	mov rdx, rax
	mov ecx, 31
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch}
	mov rdi, rbx
	mov esi, 136
	xor edx, edx
	mov rcx, rbx
	add rcx, 840
	mov r8d, 272
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov r12, rax
210:
	mov rsi, rbx
	add rsi, 840
	mov r9, rbx
	add r9, 1384
	mov ecx, 272
	xor edi, edi
	lea r11, {VG_MLDSA_BOUNDED_TBL}
	vmovdqu ymm8, YMMWORD PTR [r11]
	vmovdqu ymm9, YMMWORD PTR [r11+32]
	vmovdqu ymm10, YMMWORD PTR [r11+32]
	lea r11, {VG_MLKEM_SAMPLE_TBL}
211:
	vbroadcasti128 ymm0, XMMWORD PTR [rsi]
	vpshufb ymm0, ymm0, ymm8
	vpsrlw ymm1, ymm0, 4
	vpblendw ymm0, ymm0, ymm1, 170
	vpand ymm0, ymm0, ymm9
	vpcmpgtw ymm1, ymm10, ymm0
	vpacksswb ymm1, ymm1, ymm1
	vpmovmskb eax, ymm1
	mov edx, eax
	and edx, 255
	shr eax, 24
	add edx, edx
	add eax, eax
	vmovdqu ymm2, YMMWORD PTR [r11+rdx*8]
	vmovdqu ymm3, YMMWORD PTR [r11+rax*8]
	vinserti128 ymm2, ymm2, xmm3, 1
	vpshufb ymm0, ymm0, ymm2
	vmovdqu XMMWORD PTR [r9+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rdx*4+4192]
	vextracti128 xmm0, ymm0, 1
	vmovdqu XMMWORD PTR [r9+rdi*2], xmm0
	add rdi, QWORD PTR [r11+rax*4+4192]
	add rsi, 8
	sub rcx, 8
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 211b
	vzeroupper
	cmp rdi, 256
	jb 212f
	jmp 213f
212:
	mov QWORD PTR [rbx+2016], rdi
	mov rdi, rbx
	mov esi, 136
	mov rdx, r12
	mov rcx, rbx
	add rcx, 1112
	mov r8d, 272
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch}
	mov rsi, rbx
	add rsi, 1112
	mov r9, rbx
	add r9, 1384
	mov ecx, 272
	mov rdi, QWORD PTR [rbx+2016]
214:
	movzx eax, BYTE PTR [rsi]
	mov edx, eax
	and edx, 15
	shr eax, 4
	mov WORD PTR [r9+rdi*2], dx
	cmp edx, 15
	adc rdi, 0
	mov WORD PTR [r9+rdi*2], ax
	cmp eax, 15
	adc rdi, 0
	add rsi, 1
	sub rcx, 1
	cmp rdi, 256
	sbb rax, rax
	and rax, rcx
	jne 214b
213:
	mov eax, 131074
	movq xmm4, rax
	pshufd xmm4, xmm4, 0
	mov eax, -536748031
	movq xmm5, rax
	pshufd xmm5, xmm5, 0
	mov eax, 8323199
	movq xmm6, rax
	pshufd xmm6, xmm6, 0
	mov eax, 589833
	movq xmm7, rax
	pshufd xmm7, xmm7, 0
	mov eax, 655370
	movq xmm8, rax
	pshufd xmm8, xmm8, 0
	mov eax, 262148
	movq xmm9, rax
	pshufd xmm9, xmm9, 0
	mov eax, 327685
	movq xmm10, rax
	pshufd xmm10, xmm10, 0
	mov rsi, rbx
	add rsi, 1384
	mov rdx, rbp
	mov ecx, 32
215:
	movdqu xmm0, XMMWORD PTR [rsi]
	movdqa xmm1, xmm0
	pcmpgtw xmm1, xmm7
	pand xmm1, xmm8
	psubw xmm0, xmm1
	movdqa xmm1, xmm0
	pcmpgtw xmm1, xmm9
	pand xmm1, xmm10
	psubw xmm0, xmm1
	movdqa xmm1, xmm4
	psubw xmm1, xmm0
	movdqa xmm2, xmm1
	psraw xmm2, 15
	movdqa xmm3, xmm2
	pand xmm3, xmm5
	paddw xmm1, xmm3
	pand xmm2, xmm6
	movdqa xmm0, xmm1
	punpcklwd xmm0, xmm2
	punpckhwd xmm1, xmm2
	movdqu XMMWORD PTR [rdx], xmm0
	movdqu XMMWORD PTR [rdx+16], xmm1
	add rsi, 16
	add rdx, 32
	sub rcx, 1
	jne 215b
	mov rax, rdi
	shr rax, 8
	mov rbp, QWORD PTR [rbx+2032]
	mov r12, QWORD PTR [rbx+2040]
	mov rbx, QWORD PTR [rbx+2024]
21:
	ret
	.cfi_endproc
	.p2align 6
