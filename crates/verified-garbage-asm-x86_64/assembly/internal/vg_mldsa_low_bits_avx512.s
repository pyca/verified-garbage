// The functions of `src/internal/vg_mldsa_low_bits_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_low_bits_avx512:
	mov esi, esi
	cmp esi, 261888
	mov r10, rdx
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
	mov ecx, 16
22:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vmovdqa64 zmm3, zmm0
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
	vpslld zmm1, zmm0, 11
	vpslld zmm2, zmm0, 13
	vpaddd zmm1, zmm1, zmm2
	vpslld zmm2, zmm0, 14
	vpaddd zmm1, zmm1, zmm2
	vpslld zmm2, zmm0, 15
	vpaddd zmm1, zmm1, zmm2
	vpslld zmm2, zmm0, 17
	vpaddd zmm1, zmm1, zmm2
	vpsubd zmm3, zmm3, zmm1
	vpsrad zmm1, zmm3, 31
	vpandq zmm1, zmm1, zmm15
	vpaddd zmm3, zmm3, zmm1
	vmovdqu32 ZMMWORD PTR [r10], zmm3
	add rdi, 64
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
	mov ecx, 16
23:
	vmovdqu32 zmm0, ZMMWORD PTR [rdi]
	vmovdqa64 zmm3, zmm0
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
	vpslld zmm1, zmm0, 19
	vpslld zmm2, zmm0, 9
	vpsubd zmm1, zmm1, zmm2
	vpsubd zmm3, zmm3, zmm1
	vpsrad zmm1, zmm3, 31
	vpandq zmm1, zmm1, zmm15
	vpaddd zmm3, zmm3, zmm1
	vmovdqu32 ZMMWORD PTR [r10], zmm3
	add rdi, 64
	add r10, 64
	sub rcx, 1
	jne 23b
21:
	vzeroupper
	ret
	.p2align 6
