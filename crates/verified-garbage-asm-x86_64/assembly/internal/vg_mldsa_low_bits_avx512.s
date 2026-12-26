// The functions of `src/internal/vg_mldsa_low_bits_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_low_bits_avx512:
	.cfi_startproc
	mov esi, esi
	cmp esi, 261888
	mov r10, rdx
	je 20f
	mov eax, 95231
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpbroadcastq zmm15, xmm15
	mov eax, 22551
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	vpbroadcastq zmm14, xmm14
	mov eax, 44
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	vpbroadcastq zmm13, xmm13
	mov eax, 8380417
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	vpbroadcastq zmm12, xmm12
	mov eax, 93
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	vpbroadcastq zmm11, xmm11
	mov ecx, 16
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vpaddd zmm1, zmm0, zmm15
	vpsrld zmm1, zmm1, 9
	vpmaddwd zmm1, zmm1, zmm14
	vpsrld zmm1, zmm1, 23
	vpsubd zmm2, zmm1, zmm13
	vpsrad zmm2, zmm2, 31
	vpandq zmm1, zmm1, zmm2
	vpmullw zmm1, zmm1, zmm11
	vpslld zmm1, zmm1, 11
	vpsubd zmm0, zmm0, zmm1
	vpaddd zmm1, zmm0, zmm12
	vpminud zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [r10], zmm0
	add rdi, 64
	add r10, 64
	sub rcx, 1
	jne 22b
	jmp 21f
20:
	mov eax, 261887
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vpbroadcastq zmm15, xmm15
	mov eax, 16401
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	vpbroadcastq zmm14, xmm14
	mov eax, 15
	vmovq xmm13, rax
	vpbroadcastd ymm13, xmm13
	vpbroadcastq zmm13, xmm13
	mov eax, 8380417
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	vpbroadcastq zmm12, xmm12
	mov eax, 93
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	vpbroadcastq zmm11, xmm11
	mov ecx, 16
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vpaddd zmm1, zmm0, zmm15
	vpsrld zmm1, zmm1, 9
	vpmaddwd zmm1, zmm1, zmm14
	vpsrld zmm1, zmm1, 24
	vpandq zmm1, zmm1, zmm13
	vpslld zmm2, zmm1, 9
	vpslld zmm1, zmm1, 19
	vpsubd zmm1, zmm1, zmm2
	vpsubd zmm0, zmm0, zmm1
	vpaddd zmm1, zmm0, zmm12
	vpminud zmm0, zmm0, zmm1
	vmovdqu32 ZMMWORD PTR [r10], zmm0
	add rdi, 64
	add r10, 64
	sub rcx, 1
	jne 23b
21:
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
