// The functions of `src/internal/vg_mldsa_row_pack_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_row_pack_avx2:
	.cfi_startproc
	mov r9, rcx
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, 4095
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov eax, 8191
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov eax, 67108865
	vmovq xmm11, rax
	vpbroadcastd ymm11, xmm11
	mov eax, 536870913
	vmovq xmm10, rax
	vpbroadcastd ymm10, xmm10
	mov eax, 12
	vmovq xmm9, rax
	vpbroadcastd ymm9, xmm9
	vpsrlq ymm9, ymm9, 32
	mov eax, 6
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	vpsrlq ymm8, ymm8, 32
	mov eax, 2
	vmovq xmm7, rax
	vpbroadcastd ymm7, xmm7
	vpsrlq ymm7, ymm7, 32
	vpblendd ymm7, ymm8, ymm7, 204
	vpxor ymm4, ymm4, ymm4
	mov ecx, 16
20:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vpaddd ymm0, ymm0, YMMWORD PTR [rsi]
	vmovdqu ymm1, YMMWORD PTR [rdi+32]
	vpaddd ymm1, ymm1, YMMWORD PTR [rsi+32]
	vpsubd ymm2, ymm0, ymm15
	vpminud ymm0, ymm0, ymm2
	vpsubd ymm2, ymm1, ymm15
	vpminud ymm1, ymm1, ymm2
	vpaddd ymm0, ymm0, ymm14
	vpaddd ymm1, ymm1, ymm14
	vpandn ymm5, ymm0, ymm12
	vpandn ymm2, ymm1, ymm12
	vpackssdw ymm5, ymm5, ymm2
	vpmaddwd ymm5, ymm5, ymm10
	vpsrld ymm0, ymm0, 13
	vpsrld ymm1, ymm1, 13
	vpackssdw ymm0, ymm0, ymm1
	vpmaddwd ymm0, ymm0, ymm11
	mov r8, rdx
	vpermq ymm0, ymm0, 216
	vpsllvd ymm0, ymm0, ymm9
	vpsrlvq ymm0, ymm0, ymm9
	vpblendd ymm1, ymm0, ymm4, 51
	vpsrldq ymm1, ymm1, 3
	vpblendd ymm0, ymm0, ymm4, 204
	vpor ymm0, ymm0, ymm1
	vmovdqu XMMWORD PTR [r8], xmm0
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm1, xmm1, 6
	vpsrldq xmm0, xmm0, 4
	vpor xmm0, xmm0, xmm1
	vmovdqu XMMWORD PTR [r8+4], xmm0
	mov r8, r9
	vpermq ymm0, ymm5, 216
	vpsllvd ymm0, ymm0, ymm8
	vpsrlvq ymm0, ymm0, ymm7
	vpblendd ymm1, ymm0, ymm4, 51
	vpsrldq ymm1, ymm1, 2
	vpblendd ymm0, ymm0, ymm4, 204
	vpor ymm0, ymm0, ymm1
	vmovdqu XMMWORD PTR [r8], xmm0
	vextracti128 xmm1, ymm0, 1
	vpslldq xmm1, xmm1, 3
	vpsrldq xmm0, xmm0, 10
	vpor xmm0, xmm0, xmm1
	vmovdqu XMMWORD PTR [r8+10], xmm0
	add rdi, 64
	add rsi, 64
	add rdx, 20
	add r9, 26
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
