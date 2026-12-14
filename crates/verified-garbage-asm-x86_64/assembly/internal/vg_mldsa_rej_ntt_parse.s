// The functions of `src/internal/vg_mldsa_rej_ntt_parse.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_rej_ntt_parse:
	.cfi_startproc
	.cfi_undefined 6
	mov r9, rbp
	mov rbp, rsi
	mov rsi, rdi
	mov edi, 0
	mov r10d, 32
	lea r11, {VG_MLDSA_PARSE_TBL}
	vmovdqu ymm2, YMMWORD PTR [r11]
	vmovdqu ymm3, YMMWORD PTR [r11+32]
	vmovdqu ymm4, YMMWORD PTR [r11+64]
20:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vpermq ymm0, ymm0, 148
	vpshufb ymm0, ymm0, ymm2
	vpand ymm0, ymm0, ymm3
	vpsubd ymm1, ymm0, ymm4
	vpmovmskb eax, ymm1
	and eax, -2004318072
	cmp eax, -2004318072
	je 21f
	mov ecx, 8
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
	vmovdqu YMMWORD PTR [rbp+rdi*4], ymm0
	add rdi, 8
	add rsi, 24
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
