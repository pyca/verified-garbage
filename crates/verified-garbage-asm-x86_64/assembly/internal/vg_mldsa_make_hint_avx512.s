// The functions of `src/internal/vg_mldsa_make_hint_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_make_hint_avx512:
	mov edx, edx
	cmp edx, 261888
	mov r10, rcx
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
	mov eax, 63
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	vpbroadcastq zmm11, xmm11
	mov eax, 0
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	vpbroadcastq zmm10, xmm10
	mov ecx, 16
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rdi]
	vpaddd zmm1, zmm1, zmm0
	vpsubd zmm2, zmm1, zmm12
	vpminud zmm1, zmm1, zmm2
	vpaddd zmm3, zmm0, zmm15
	vpsrld zmm3, zmm3, 9
	vpmaddwd zmm3, zmm3, zmm14
	vpsrld zmm3, zmm3, 23
	vpsubd zmm2, zmm3, zmm13
	vpsrad zmm2, zmm2, 31
	vpandq zmm3, zmm3, zmm2
	vpaddd zmm0, zmm1, zmm15
	vpsrld zmm0, zmm0, 9
	vpmaddwd zmm0, zmm0, zmm14
	vpsrld zmm0, zmm0, 23
	vpsubd zmm2, zmm0, zmm13
	vpsrad zmm2, zmm2, 31
	vpandq zmm0, zmm0, zmm2
	vpxord zmm0, zmm0, zmm3
	vpaddd zmm0, zmm0, zmm11
	vpsrld zmm0, zmm0, 6
	vpaddd zmm10, zmm10, zmm0
	vmovdqu32 ZMMWORD PTR [r10], zmm0
	add rdi, 64
	add rsi, 64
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
	mov eax, 63
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	vpbroadcastq zmm11, xmm11
	mov eax, 0
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	vpbroadcastq zmm10, xmm10
	mov ecx, 16
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm1, ZMMWORD PTR [rdi]
	vpaddd zmm1, zmm1, zmm0
	vpsubd zmm2, zmm1, zmm12
	vpminud zmm1, zmm1, zmm2
	vpaddd zmm3, zmm0, zmm15
	vpsrld zmm3, zmm3, 9
	vpmaddwd zmm3, zmm3, zmm14
	vpsrld zmm3, zmm3, 24
	vpandq zmm3, zmm3, zmm13
	vpaddd zmm0, zmm1, zmm15
	vpsrld zmm0, zmm0, 9
	vpmaddwd zmm0, zmm0, zmm14
	vpsrld zmm0, zmm0, 24
	vpandq zmm0, zmm0, zmm13
	vpxord zmm0, zmm0, zmm3
	vpaddd zmm0, zmm0, zmm11
	vpsrld zmm0, zmm0, 6
	vpaddd zmm10, zmm10, zmm0
	vmovdqu32 ZMMWORD PTR [r10], zmm0
	add rdi, 64
	add rsi, 64
	add r10, 64
	sub rcx, 1
	jne 23b
21:
	vshufi32x4 zmm0, zmm10, zmm10, 78
	vpaddd zmm10, zmm10, zmm0
	vshufi32x4 zmm0, zmm10, zmm10, 177
	vpaddd zmm10, zmm10, zmm0
	vpshufd zmm0, zmm10, 78
	vpaddd zmm10, zmm10, zmm0
	vpshufd zmm0, zmm10, 177
	vpaddd zmm10, zmm10, zmm0
	movq rax, xmm10
	mov eax, eax
	vzeroupper
	ret
	.p2align 6
