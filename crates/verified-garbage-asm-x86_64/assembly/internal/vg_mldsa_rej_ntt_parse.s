// The functions of `src/internal/vg_mldsa_rej_ntt_parse.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_parse:
	.cfi_startproc
	.cfi_undefined r15
	mov r9, r15
	mov r15, rsi
	mov rsi, rdi
	mov edi, 0
	mov r10d, 0
	mov r8d, 1
	lea r11, {VG_MLDSA_PARSE_TBL}
	vmovdqu ymm2, YMMWORD PTR [r11]
	vmovdqu ymm3, YMMWORD PTR [r11+32]
	vmovdqu ymm4, YMMWORD PTR [r11+64]
20:
21:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm3
	vpsubd ymm1, ymm0, ymm4
	vpmovmskb eax, ymm1
	and eax, -2004318072
	xor eax, -2004318072
	vmovdqu YMMWORD PTR [r15+rdi*4], ymm0
	add rdi, 8
	add rsi, 24
	mov rcx, rax
	cmp rdi, 249
	cmovae rcx, r8
	test rcx, rcx
	je 21b
	test rax, rax
	je 22f
	bsf rax, rax
	shr rax, 2
	add rdi, rax
	sub rdi, 8
	lea rax, QWORD PTR [rax+rax*2+3]
	add rsi, rax
	sub rsi, 24
	add r10, 1
22:
	cmp r10, 21
	ja 23f
	cmp rdi, 248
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
