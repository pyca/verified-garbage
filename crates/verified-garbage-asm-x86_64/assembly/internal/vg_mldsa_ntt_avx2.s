// The functions of `src/internal/vg_mldsa_ntt_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_ntt_avx2:
	lea r9, {VG_MLDSA_ZETAS_AVX2}
	vmovdqu ymm15, YMMWORD PTR [r9]
	mov rdx, rdi
	mov r8d, 96
	vmovdqu ymm7, YMMWORD PTR [r9+r8*1]
	vmovdqu ymm9, YMMWORD PTR [r9+r8*1+32]
	vmovdqu ymm11, YMMWORD PTR [r9+r8*1+64]
	vpshufd ymm8, ymm7, 245
	vpshufd ymm10, ymm9, 245
	vpshufd ymm12, ymm11, 245
	mov ecx, 8
20:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+256]
	vmovdqu ymm5, YMMWORD PTR [rdx+512]
	vmovdqu ymm6, YMMWORD PTR [rdx+768]
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpsubd ymm3, ymm0, ymm5
	vpaddd ymm0, ymm0, ymm5
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm2, ymm6, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm6, ymm6, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm6, ymm6, ymm2
	vpsubd ymm5, ymm1, ymm6
	vpaddd ymm1, ymm1, ymm6
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm10
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm6, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm12
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpsubd ymm1, ymm3, ymm5
	vpaddd ymm3, ymm3, ymm5
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+256], ymm6
	vmovdqu YMMWORD PTR [rdx+512], ymm3
	vmovdqu YMMWORD PTR [rdx+768], ymm1
	add rdx, 32
	sub rcx, 1
	jne 20b
	mov rdx, rdi
	mov eax, 4
21:
	add r8, 96
	vmovdqu ymm7, YMMWORD PTR [r9+r8*1]
	vmovdqu ymm9, YMMWORD PTR [r9+r8*1+32]
	vmovdqu ymm11, YMMWORD PTR [r9+r8*1+64]
	vpshufd ymm8, ymm7, 245
	vpshufd ymm10, ymm9, 245
	vpshufd ymm12, ymm11, 245
	mov ecx, 2
22:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+64]
	vmovdqu ymm5, YMMWORD PTR [rdx+128]
	vmovdqu ymm6, YMMWORD PTR [rdx+192]
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpsubd ymm3, ymm0, ymm5
	vpaddd ymm0, ymm0, ymm5
	vpshufd ymm4, ymm6, 245
	vpmuldq ymm2, ymm6, ymm7
	vpmuldq ymm4, ymm4, ymm7
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm6, ymm6, ymm8
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm6, ymm6, ymm2
	vpsubd ymm5, ymm1, ymm6
	vpaddd ymm1, ymm1, ymm6
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm9
	vpmuldq ymm4, ymm4, ymm9
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm10
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm6, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vpshufd ymm4, ymm5, 245
	vpmuldq ymm2, ymm5, ymm11
	vpmuldq ymm4, ymm4, ymm11
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm5, ymm5, ymm12
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm5, ymm5, ymm2
	vpsubd ymm1, ymm3, ymm5
	vpaddd ymm3, ymm3, ymm5
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+64], ymm6
	vmovdqu YMMWORD PTR [rdx+128], ymm3
	vmovdqu YMMWORD PTR [rdx+192], ymm1
	add rdx, 32
	sub rcx, 1
	jne 22b
	add rdx, 192
	sub rax, 1
	jne 21b
	mov rdx, rdi
	add r8, 96
	mov ecx, 16
23:
	vmovdqu ymm0, YMMWORD PTR [rdx]
	vmovdqu ymm1, YMMWORD PTR [rdx+32]
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	add r8, 32
	sub rcx, 1
	jne 23b
	mov rdx, rdi
	mov ecx, 16
24:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm1, ymm5, ymm6, 49
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	add r8, 32
	sub rcx, 1
	jne 24b
	mov rdx, rdi
	mov ecx, 16
25:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vpunpcklqdq ymm0, ymm5, ymm6
	vpunpckhqdq ymm1, ymm5, ymm6
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1]
	vpshufd ymm13, ymm12, 245
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm12
	vpmuldq ymm4, ymm4, ymm12
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm3
	add rdx, 64
	add r8, 32
	sub rcx, 1
	jne 25b
	mov rdx, rdi
	vmovdqu ymm11, YMMWORD PTR [r9+32]
	vmovdqu ymm10, YMMWORD PTR [r9+64]
	mov ecx, 16
26:
	vmovdqu ymm5, YMMWORD PTR [rdx]
	vmovdqu ymm6, YMMWORD PTR [rdx+32]
	vpslldq ymm2, ymm6, 4
	vpsrldq ymm4, ymm5, 4
	vpblendd ymm0, ymm5, ymm2, 170
	vpblendd ymm1, ymm4, ymm6, 170
	vmovdqu ymm13, YMMWORD PTR [r9+r8*1]
	vmovdqu ymm12, YMMWORD PTR [r9+r8*1+32]
	vpshufd ymm14, ymm12, 245
	vpshufd ymm4, ymm1, 245
	vpmuldq ymm2, ymm1, ymm12
	vpmuldq ymm4, ymm4, ymm14
	vpshufd ymm2, ymm2, 245
	vpblendd ymm2, ymm2, ymm4, 170
	vpmulld ymm1, ymm1, ymm13
	vpmulld ymm2, ymm2, ymm15
	vpsubd ymm1, ymm1, ymm2
	vpsubd ymm3, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm1
	vpaddd ymm0, ymm0, ymm11
	vpsrld ymm2, ymm0, 23
	vpand ymm0, ymm0, ymm10
	vpmaddwd ymm2, ymm2, ymm15
	vpsubd ymm0, ymm0, ymm2
	vpsubd ymm2, ymm0, ymm15
	vpminud ymm0, ymm0, ymm2
	vpaddd ymm3, ymm3, ymm11
	vpsrld ymm2, ymm3, 23
	vpand ymm3, ymm3, ymm10
	vpmaddwd ymm2, ymm2, ymm15
	vpsubd ymm3, ymm3, ymm2
	vpsubd ymm2, ymm3, ymm15
	vpminud ymm3, ymm3, ymm2
	vpunpckldq ymm5, ymm0, ymm3
	vpunpckhdq ymm6, ymm0, ymm3
	vperm2i128 ymm0, ymm5, ymm6, 32
	vperm2i128 ymm1, ymm5, ymm6, 49
	vmovdqu YMMWORD PTR [rdx], ymm0
	vmovdqu YMMWORD PTR [rdx+32], ymm1
	add rdx, 64
	add r8, 64
	sub rcx, 1
	jne 26b
	vzeroupper
	ret
	.p2align 6
