// The functions of `src/internal/vg_mldsa_add_windows_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_add_windows_avx2:
	.cfi_startproc
	vmovq xmm14, r9
	vpbroadcastd ymm14, xmm14
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, 16711935
	vmovq xmm12, rax
	vpbroadcastd ymm12, xmm12
	mov r9d, 2
20:
	vpxor ymm4, ymm4, ymm4
	vpxor ymm5, ymm5, ymm5
	vpxor ymm6, ymm6, ymm6
	vpxor ymm7, ymm7, ymm7
	vpxor ymm8, ymm8, ymm8
	vpxor ymm9, ymm9, ymm9
	vpxor ymm10, ymm10, ymm10
	vpxor ymm11, ymm11, ymm11
	mov r10, rcx
21:
	vpxor ymm0, ymm0, ymm0
	vpxor ymm1, ymm1, ymm1
	vpxor ymm2, ymm2, ymm2
	vpxor ymm3, ymm3, ymm3
	mov r11, r8
	cmp r10, r8
	jb 22f
	jmp 23f
22:
	mov r11, r10
23:
	sub r10, r11
24:
	mov eax, DWORD PTR [rsi]
	add rsi, 4
	add rax, rdx
	vpaddw ymm0, ymm0, YMMWORD PTR [rax]
	vpaddw ymm1, ymm1, YMMWORD PTR [rax+32]
	vpaddw ymm2, ymm2, YMMWORD PTR [rax+64]
	vpaddw ymm3, ymm3, YMMWORD PTR [rax+96]
	sub r11, 1
	jne 24b
	vpand ymm13, ymm0, ymm12
	vpaddw ymm4, ymm4, ymm13
	vpsrlw ymm0, ymm0, 8
	vpaddw ymm8, ymm8, ymm0
	vpand ymm13, ymm1, ymm12
	vpaddw ymm5, ymm5, ymm13
	vpsrlw ymm1, ymm1, 8
	vpaddw ymm9, ymm9, ymm1
	vpand ymm13, ymm2, ymm12
	vpaddw ymm6, ymm6, ymm13
	vpsrlw ymm2, ymm2, 8
	vpaddw ymm10, ymm10, ymm2
	vpand ymm13, ymm3, ymm12
	vpaddw ymm7, ymm7, ymm13
	vpsrlw ymm3, ymm3, 8
	vpaddw ymm11, ymm11, ymm3
	test r10, r10
	jne 21b
	vpunpcklwd ymm0, ymm4, ymm8
	vpunpckhwd ymm4, ymm4, ymm8
	vpxor ymm8, ymm8, ymm8
	vmovdqa ymm1, ymm0
	vpunpcklwd ymm0, ymm0, ymm8
	vpunpckhwd ymm1, ymm1, ymm8
	vpunpcklwd ymm2, ymm4, ymm8
	vpunpckhwd ymm4, ymm4, ymm8
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vperm2i128 ymm1, ymm2, ymm4, 32
	vperm2i128 ymm2, ymm2, ymm4, 49
	vpaddd ymm3, ymm3, YMMWORD PTR [rdi]
	vpsubd ymm3, ymm3, ymm14
	vpsrad ymm13, ymm3, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm3, ymm3, ymm13
	vpsubd ymm3, ymm3, ymm15
	vpsrad ymm13, ymm3, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm3, ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi], ymm3
	vpaddd ymm1, ymm1, YMMWORD PTR [rdi+32]
	vpsubd ymm1, ymm1, ymm14
	vpsrad ymm13, ymm1, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm1, ymm1, ymm13
	vpsubd ymm1, ymm1, ymm15
	vpsrad ymm13, ymm1, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm1, ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+32], ymm1
	vpaddd ymm0, ymm0, YMMWORD PTR [rdi+64]
	vpsubd ymm0, ymm0, ymm14
	vpsrad ymm13, ymm0, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm0, ymm0, ymm13
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm13, ymm0, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm0, ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+64], ymm0
	vpaddd ymm2, ymm2, YMMWORD PTR [rdi+96]
	vpsubd ymm2, ymm2, ymm14
	vpsrad ymm13, ymm2, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm2, ymm2, ymm13
	vpsubd ymm2, ymm2, ymm15
	vpsrad ymm13, ymm2, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm2, ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+96], ymm2
	vpunpcklwd ymm0, ymm5, ymm9
	vpunpckhwd ymm5, ymm5, ymm9
	vpxor ymm9, ymm9, ymm9
	vmovdqa ymm1, ymm0
	vpunpcklwd ymm0, ymm0, ymm9
	vpunpckhwd ymm1, ymm1, ymm9
	vpunpcklwd ymm2, ymm5, ymm9
	vpunpckhwd ymm5, ymm5, ymm9
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vperm2i128 ymm1, ymm2, ymm5, 32
	vperm2i128 ymm2, ymm2, ymm5, 49
	vpaddd ymm3, ymm3, YMMWORD PTR [rdi+128]
	vpsubd ymm3, ymm3, ymm14
	vpsrad ymm13, ymm3, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm3, ymm3, ymm13
	vpsubd ymm3, ymm3, ymm15
	vpsrad ymm13, ymm3, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm3, ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+128], ymm3
	vpaddd ymm1, ymm1, YMMWORD PTR [rdi+160]
	vpsubd ymm1, ymm1, ymm14
	vpsrad ymm13, ymm1, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm1, ymm1, ymm13
	vpsubd ymm1, ymm1, ymm15
	vpsrad ymm13, ymm1, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm1, ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+160], ymm1
	vpaddd ymm0, ymm0, YMMWORD PTR [rdi+192]
	vpsubd ymm0, ymm0, ymm14
	vpsrad ymm13, ymm0, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm0, ymm0, ymm13
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm13, ymm0, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm0, ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+192], ymm0
	vpaddd ymm2, ymm2, YMMWORD PTR [rdi+224]
	vpsubd ymm2, ymm2, ymm14
	vpsrad ymm13, ymm2, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm2, ymm2, ymm13
	vpsubd ymm2, ymm2, ymm15
	vpsrad ymm13, ymm2, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm2, ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+224], ymm2
	vpunpcklwd ymm0, ymm6, ymm10
	vpunpckhwd ymm6, ymm6, ymm10
	vpxor ymm10, ymm10, ymm10
	vmovdqa ymm1, ymm0
	vpunpcklwd ymm0, ymm0, ymm10
	vpunpckhwd ymm1, ymm1, ymm10
	vpunpcklwd ymm2, ymm6, ymm10
	vpunpckhwd ymm6, ymm6, ymm10
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vperm2i128 ymm1, ymm2, ymm6, 32
	vperm2i128 ymm2, ymm2, ymm6, 49
	vpaddd ymm3, ymm3, YMMWORD PTR [rdi+256]
	vpsubd ymm3, ymm3, ymm14
	vpsrad ymm13, ymm3, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm3, ymm3, ymm13
	vpsubd ymm3, ymm3, ymm15
	vpsrad ymm13, ymm3, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm3, ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+256], ymm3
	vpaddd ymm1, ymm1, YMMWORD PTR [rdi+288]
	vpsubd ymm1, ymm1, ymm14
	vpsrad ymm13, ymm1, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm1, ymm1, ymm13
	vpsubd ymm1, ymm1, ymm15
	vpsrad ymm13, ymm1, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm1, ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+288], ymm1
	vpaddd ymm0, ymm0, YMMWORD PTR [rdi+320]
	vpsubd ymm0, ymm0, ymm14
	vpsrad ymm13, ymm0, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm0, ymm0, ymm13
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm13, ymm0, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm0, ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+320], ymm0
	vpaddd ymm2, ymm2, YMMWORD PTR [rdi+352]
	vpsubd ymm2, ymm2, ymm14
	vpsrad ymm13, ymm2, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm2, ymm2, ymm13
	vpsubd ymm2, ymm2, ymm15
	vpsrad ymm13, ymm2, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm2, ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+352], ymm2
	vpunpcklwd ymm0, ymm7, ymm11
	vpunpckhwd ymm7, ymm7, ymm11
	vpxor ymm11, ymm11, ymm11
	vmovdqa ymm1, ymm0
	vpunpcklwd ymm0, ymm0, ymm11
	vpunpckhwd ymm1, ymm1, ymm11
	vpunpcklwd ymm2, ymm7, ymm11
	vpunpckhwd ymm7, ymm7, ymm11
	vperm2i128 ymm3, ymm0, ymm1, 32
	vperm2i128 ymm0, ymm0, ymm1, 49
	vperm2i128 ymm1, ymm2, ymm7, 32
	vperm2i128 ymm2, ymm2, ymm7, 49
	vpaddd ymm3, ymm3, YMMWORD PTR [rdi+384]
	vpsubd ymm3, ymm3, ymm14
	vpsrad ymm13, ymm3, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm3, ymm3, ymm13
	vpsubd ymm3, ymm3, ymm15
	vpsrad ymm13, ymm3, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm3, ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+384], ymm3
	vpaddd ymm1, ymm1, YMMWORD PTR [rdi+416]
	vpsubd ymm1, ymm1, ymm14
	vpsrad ymm13, ymm1, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm1, ymm1, ymm13
	vpsubd ymm1, ymm1, ymm15
	vpsrad ymm13, ymm1, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm1, ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+416], ymm1
	vpaddd ymm0, ymm0, YMMWORD PTR [rdi+448]
	vpsubd ymm0, ymm0, ymm14
	vpsrad ymm13, ymm0, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm0, ymm0, ymm13
	vpsubd ymm0, ymm0, ymm15
	vpsrad ymm13, ymm0, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm0, ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+448], ymm0
	vpaddd ymm2, ymm2, YMMWORD PTR [rdi+480]
	vpsubd ymm2, ymm2, ymm14
	vpsrad ymm13, ymm2, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm2, ymm2, ymm13
	vpsubd ymm2, ymm2, ymm15
	vpsrad ymm13, ymm2, 31
	vpand ymm13, ymm13, ymm15
	vpaddd ymm2, ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+480], ymm2
	mov rax, rcx
	shl rax, 2
	sub rsi, rax
	add rdx, 128
	add rdi, 512
	sub r9, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
