// The functions of `src/internal/vg_mldsa_rej_ntt_parse_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_parse_avx512:
	.cfi_startproc
	.cfi_undefined 6
	mov r9, rbp
	mov rbp, rsi
	mov rsi, rdi
	mov edi, 0
	mov r10d, 16
	lea r11, {VG_MLDSA_PARSE16_TBL}
	vmovdqu32 zmm5, ZMMWORD PTR [r11]
	vmovdqu32 zmm6, ZMMWORD PTR [r11+64]
	vshufi32x4 zmm2, zmm6, zmm6, 0
	vshufi32x4 zmm3, zmm6, zmm6, 85
	vshufi32x4 zmm4, zmm6, zmm6, 170
	vshufi32x4 zmm6, zmm6, zmm6, 255
20:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm5, zmm0
	vpshufb zmm0, zmm0, zmm2
	vpandq zmm0, zmm0, zmm3
	vpsubd zmm1, zmm0, zmm4
	vpcmpuw k1, zmm1, zmm6, 1
	kmovd eax, k1
	cmp eax, 0
	je 21f
	mov ecx, 16
23:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	and r8d, 127
	ror r8d, 16
	ror edx, 24
	add r8d, edx
	add r8d, eax
	cmp rdi, 256
	jb 24f
	jmp 25f
24:
	cmp r8d, 8380417
	jb 26f
	jmp 27f
26:
	mov DWORD PTR [rbp+rdi*4], r8d
	add rdi, 1
27:
25:
	add rsi, 3
	sub rcx, 1
	jne 23b
	jmp 22f
21:
	vmovdqu32 ZMMWORD PTR [rbp+rdi*4], zmm0
	add rdi, 16
	add rsi, 48
22:
	sub r10, 1
	jne 20b
	cmp rdi, 256
	je 28f
	mov ecx, 24
29:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	and r8d, 127
	ror r8d, 16
	ror edx, 24
	add r8d, edx
	add r8d, eax
	cmp rdi, 256
	jb 210f
	jmp 211f
210:
	cmp r8d, 8380417
	jb 212f
	jmp 213f
212:
	mov DWORD PTR [rbp+rdi*4], r8d
	add rdi, 1
213:
211:
	add rsi, 3
	sub rcx, 1
	jne 29b
28:
	mov rax, rdi
	shr rax, 8
	mov rbp, r9
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
