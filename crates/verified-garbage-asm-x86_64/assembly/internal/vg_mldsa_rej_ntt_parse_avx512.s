// The functions of `src/internal/vg_mldsa_rej_ntt_parse_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_parse_avx512:
	.cfi_startproc
	.cfi_undefined r15
	mov r9, r15
	mov r15, rsi
	mov rsi, rdi
	mov edi, 0
	mov r10d, 0
	mov r8d, 1
	lea r11, {VG_MLDSA_PARSE16_TBL}
	vmovdqu32 zmm5, ZMMWORD PTR [r11]
	vmovdqu32 zmm6, ZMMWORD PTR [r11+64]
	vshufi32x4 zmm2, zmm6, zmm6, 0
	vshufi32x4 zmm3, zmm6, zmm6, 85
	vshufi32x4 zmm4, zmm6, zmm6, 170
	vshufi32x4 zmm6, zmm6, zmm6, 255
20:
21:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vpermw zmm0, zmm5, zmm0
	vpshufb zmm0, zmm0, zmm2
	vpandq zmm0, zmm0, zmm3
	vpsubd zmm1, zmm0, zmm4
	vpcmpuw k1, zmm1, zmm6, 1
	kmovd eax, k1
	vmovdqu32 ZMMWORD PTR [r15+rdi*4], zmm0
	add rdi, 16
	add rsi, 48
	mov rcx, rax
	cmp rdi, 241
	cmovae rcx, r8
	test rcx, rcx
	je 21b
	test rax, rax
	je 22f
	bsf rax, rax
	shr rax, 1
	add rdi, rax
	sub rdi, 16
	lea rax, QWORD PTR [rax+rax*2+3]
	add rsi, rax
	sub rsi, 48
	add r10, 1
22:
	cmp r10, 18
	ja 23f
	cmp rdi, 240
23:
	jbe 20b
	cmp rdi, 256
	je 24f
	mov ecx, 280
	sub rcx, r10
	sub rcx, rdi
25:
	movzx eax, BYTE PTR [rsi]
	movzx edx, BYTE PTR [rsi+1]
	movzx r8d, BYTE PTR [rsi+2]
	and r8d, 127
	ror r8d, 16
	ror edx, 24
	add r8d, edx
	add r8d, eax
	cmp rdi, 256
	jb 26f
	jmp 27f
26:
	cmp r8d, 8380417
	jb 28f
	jmp 29f
28:
	mov DWORD PTR [r15+rdi*4], r8d
	add rdi, 1
29:
27:
	add rsi, 3
	sub rcx, 1
	je 210f
	cmp rdi, 256
210:
	jne 25b
24:
	mov rax, rdi
	shr rax, 8
	mov r15, r9
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
