// The functions of `src/internal/vg_mldsa_windows_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_windows_avx512:
	.cfi_startproc
	lea rax, {VG_MLDSA_WINDOWS_AVX512}
	vmovdqu ymm4, YMMWORD PTR [rax]
	vmovdqu ymm5, YMMWORD PTR [rax+32]
	vpxor xmm6, xmm6, xmm6
	mov r11, rdx
	add r11, 1792
	mov r10d, 16
20:
	vmovdqu xmm0, XMMWORD PTR [rdi]
	vmovdqu xmm1, XMMWORD PTR [rdi+16]
	vmovdqu xmm2, XMMWORD PTR [rdi+32]
	vmovdqu xmm3, XMMWORD PTR [rdi+48]
	vpackssdw xmm0, xmm0, xmm1
	vpackssdw xmm2, xmm2, xmm3
	vpacksswb xmm0, xmm0, xmm2
	vpshufb xmm0, xmm4, xmm0
	vpslldq xmm1, xmm0, 1
	vpaddb xmm0, xmm0, xmm1
	vpslldq xmm1, xmm0, 2
	vpaddb xmm0, xmm0, xmm1
	vpslldq xmm1, xmm0, 4
	vpaddb xmm0, xmm0, xmm1
	vpslldq xmm1, xmm0, 8
	vpaddb xmm0, xmm0, xmm1
	vpaddb xmm0, xmm0, xmm6
	vpshufb xmm6, xmm0, xmm5
	vmovdqu XMMWORD PTR [r11], xmm0
	add rdi, 64
	add r11, 16
	sub r10, 1
	jne 20b
	vmovq rax, xmm6
	mov r10, rcx
	sub r10, rax
	and r10, 255
	shr r10, 1
	mov eax, 16843009
	imul r10, rax
	vmovq xmm6, r10
	vpbroadcastq zmm6, xmm6
	vpshufd zmm6, zmm6, 0
	vmovq xmm4, r8
	vpbroadcastq zmm4, xmm4
	vpshufd zmm4, zmm4, 0
	vmovq xmm5, r9
	vpbroadcastq zmm5, xmm5
	vpshufd zmm5, zmm5, 0
	imul rcx, r8
	sub rcx, r9
	sub rcx, r9
	vmovq xmm7, rcx
	vpbroadcastq zmm7, xmm7
	vpshufd zmm7, zmm7, 0
	lea rax, {VG_MLDSA_ADD_WINDOWS_AVX512}
	vmovdqu32 zmm8, ZMMWORD PTR [rax+576]
	vmovdqu32 zmm9, ZMMWORD PTR [rax]
	vmovdqu32 zmm10, ZMMWORD PTR [rax+64]
	vmovdqu32 zmm11, ZMMWORD PTR [rax+128]
	vmovdqu32 zmm12, ZMMWORD PTR [rax+192]
	sub r11, 256
	mov r10d, 4
21:
	vmovdqu32 zmm0, ZMMWORD PTR [r11]
	vpaddb zmm0, zmm0, zmm6
	vpermt2d zmm0, zmm8, zmm0
	vpshufb zmm1, zmm0, zmm9
	vpmulld zmm1, zmm1, zmm4
	vpsubd zmm1, zmm1, zmm5
	vmovdqu32 ZMMWORD PTR [rdx], zmm1
	vpsubd zmm1, zmm7, zmm1
	vmovdqu32 ZMMWORD PTR [rdx+1024], zmm1
	vpshufb zmm1, zmm0, zmm10
	vpmulld zmm1, zmm1, zmm4
	vpsubd zmm1, zmm1, zmm5
	vmovdqu32 ZMMWORD PTR [rdx+64], zmm1
	vpsubd zmm1, zmm7, zmm1
	vmovdqu32 ZMMWORD PTR [rdx+1088], zmm1
	vpshufb zmm1, zmm0, zmm11
	vpmulld zmm1, zmm1, zmm4
	vpsubd zmm1, zmm1, zmm5
	vmovdqu32 ZMMWORD PTR [rdx+128], zmm1
	vpsubd zmm1, zmm7, zmm1
	vmovdqu32 ZMMWORD PTR [rdx+1152], zmm1
	vpshufb zmm1, zmm0, zmm12
	vpmulld zmm1, zmm1, zmm4
	vpsubd zmm1, zmm1, zmm5
	vmovdqu32 ZMMWORD PTR [rdx+192], zmm1
	vpsubd zmm1, zmm7, zmm1
	vmovdqu32 ZMMWORD PTR [rdx+1216], zmm1
	add r11, 64
	add rdx, 256
	sub r10, 1
	jne 21b
	sub rdi, 1024
	vzeroupper
	movabs r8, 72340172838076673
	movq xmm3, r8
	movabs r8, 72624976668147840
	mov r9d, 256
	mov ecx, 4
22:
	mov r10d, 8
23:
	movdqu xmm0, XMMWORD PTR [rdi]
	movdqu xmm1, XMMWORD PTR [rdi+16]
	packssdw xmm0, xmm1
	packsswb xmm0, xmm0
	pand xmm0, xmm3
	movq rdx, xmm0
	imul rdx, r8
	shr rdx, 56
	shr rax, 8
	shl rdx, 56
	or rax, rdx
	add rdi, 32
	sub r10, 1
	jne 23b
	sub rdi, 256
	test rax, rax
	je 24f
25:
	bsf r11, rax
	mov edx, DWORD PTR [rdi+r11*4]
	shr rdx, 14
	and rdx, 256
	add rdx, r9
	sub rdx, r11
	mov DWORD PTR [rsi], edx
	add rsi, 4
	lea rdx, QWORD PTR [rax-1]
	and rax, rdx
	jne 25b
24:
	add rdi, 256
	sub r9, 64
	sub rcx, 1
	jne 22b
	ret
	.cfi_endproc
	.p2align 6
