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
	mov eax, 127
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 8388608
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 44
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vshufi32x4 zmm8, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
	vshufi32x4 zmm15, zmm15, zmm15, 0
	mov eax, 63
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	vshufi32x4 zmm11, zmm11, zmm11, 0
	vpxord zmm12, zmm12, zmm12
	mov ecx, 16
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm5, ZMMWORD PTR [rdi]
	vmovdqa64 zmm4, zmm0
	vpaddd zmm0, zmm0, zmm8
	vpsrld zmm0, zmm0, 7
	vmovdqa64 zmm1, zmm0
	vpslld zmm2, zmm1, 1
	vpaddd zmm0, zmm0, zmm2
	vpslld zmm2, zmm1, 3
	vpaddd zmm0, zmm0, zmm2
	vpslld zmm2, zmm1, 10
	vpaddd zmm0, zmm0, zmm2
	vpslld zmm2, zmm1, 11
	vpaddd zmm0, zmm0, zmm2
	vpslld zmm2, zmm1, 13
	vpaddd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm9
	vpsrld zmm0, zmm0, 24
	vpsubd zmm1, zmm0, zmm10
	vpsrad zmm1, zmm1, 31
	vpandq zmm0, zmm0, zmm1
	vmovdqa64 zmm3, zmm0
	vpaddd zmm0, zmm4, zmm5
	vpsubd zmm0, zmm0, zmm15
	vpsrad zmm1, zmm0, 31
	vpandq zmm1, zmm1, zmm15
	vpaddd zmm0, zmm0, zmm1
	vpaddd zmm0, zmm0, zmm8
	vpsrld zmm0, zmm0, 7
	vmovdqa64 zmm1, zmm0
	vpslld zmm2, zmm1, 1
	vpaddd zmm0, zmm0, zmm2
	vpslld zmm2, zmm1, 3
	vpaddd zmm0, zmm0, zmm2
	vpslld zmm2, zmm1, 10
	vpaddd zmm0, zmm0, zmm2
	vpslld zmm2, zmm1, 11
	vpaddd zmm0, zmm0, zmm2
	vpslld zmm2, zmm1, 13
	vpaddd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm9
	vpsrld zmm0, zmm0, 24
	vpsubd zmm1, zmm0, zmm10
	vpsrad zmm1, zmm1, 31
	vpandq zmm0, zmm0, zmm1
	vpxord zmm0, zmm0, zmm3
	vpaddd zmm0, zmm0, zmm11
	vpsrld zmm0, zmm0, 6
	vpaddd zmm12, zmm12, zmm0
	vmovdqu32 ZMMWORD PTR [r10], zmm0
	add rdi, 64
	add rsi, 64
	add r10, 64
	sub rcx, 1
	jne 22b
	jmp 21f
20:
	mov eax, 127
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 2097152
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	mov eax, 16
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	vshufi32x4 zmm8, zmm8, zmm8, 0
	vshufi32x4 zmm9, zmm9, zmm9, 0
	vshufi32x4 zmm10, zmm10, zmm10, 0
	vshufi32x4 zmm15, zmm15, zmm15, 0
	mov eax, 63
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	vshufi32x4 zmm11, zmm11, zmm11, 0
	vpxord zmm12, zmm12, zmm12
	mov ecx, 16
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rsi]
	vmovdqu32 zmm5, ZMMWORD PTR [rdi]
	vmovdqa64 zmm4, zmm0
	vpaddd zmm0, zmm0, zmm8
	vpsrld zmm0, zmm0, 7
	vmovdqa64 zmm1, zmm0
	vpslld zmm2, zmm1, 10
	vpaddd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm9
	vpsrld zmm0, zmm0, 22
	vpsubd zmm1, zmm0, zmm10
	vpsrad zmm1, zmm1, 31
	vpandq zmm0, zmm0, zmm1
	vmovdqa64 zmm3, zmm0
	vpaddd zmm0, zmm4, zmm5
	vpsubd zmm0, zmm0, zmm15
	vpsrad zmm1, zmm0, 31
	vpandq zmm1, zmm1, zmm15
	vpaddd zmm0, zmm0, zmm1
	vpaddd zmm0, zmm0, zmm8
	vpsrld zmm0, zmm0, 7
	vmovdqa64 zmm1, zmm0
	vpslld zmm2, zmm1, 10
	vpaddd zmm0, zmm0, zmm2
	vpaddd zmm0, zmm0, zmm9
	vpsrld zmm0, zmm0, 22
	vpsubd zmm1, zmm0, zmm10
	vpsrad zmm1, zmm1, 31
	vpandq zmm0, zmm0, zmm1
	vpxord zmm0, zmm0, zmm3
	vpaddd zmm0, zmm0, zmm11
	vpsrld zmm0, zmm0, 6
	vpaddd zmm12, zmm12, zmm0
	vmovdqu32 ZMMWORD PTR [r10], zmm0
	add rdi, 64
	add rsi, 64
	add r10, 64
	sub rcx, 1
	jne 23b
21:
	vshufi32x4 zmm1, zmm12, zmm12, 78
	vpaddd zmm12, zmm12, zmm1
	vshufi32x4 zmm1, zmm12, zmm12, 177
	vpaddd zmm12, zmm12, zmm1
	vpshufd zmm1, zmm12, 78
	vpaddd zmm12, zmm12, zmm1
	vpshufd zmm1, zmm12, 177
	vpaddd zmm12, zmm12, zmm1
	movq rax, xmm12
	mov eax, eax
	vzeroupper
	ret
	.p2align 6
