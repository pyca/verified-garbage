// The functions of `src/internal/vg_mldsa_dot7_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_dot7_avx2:
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov eax, -58728449
	vmovq xmm14, rax
	vpbroadcastd ymm14, xmm14
	mov r8, rdi
	mov r10, rsi
	mov ecx, 32
20:
	vpxor ymm5, ymm5, ymm5
	vpxor ymm6, ymm6, ymm6
	vmovdqu ymm0, YMMWORD PTR [r10]
	vmovdqu ymm1, YMMWORD PTR [rdx]
	vpsrlq ymm2, ymm0, 32
	vpsrlq ymm3, ymm1, 32
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+1024]
	vmovdqu ymm1, YMMWORD PTR [rdx+1024]
	vpsrlq ymm2, ymm0, 32
	vpsrlq ymm3, ymm1, 32
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+2048]
	vmovdqu ymm1, YMMWORD PTR [rdx+2048]
	vpsrlq ymm2, ymm0, 32
	vpsrlq ymm3, ymm1, 32
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+3072]
	vmovdqu ymm1, YMMWORD PTR [rdx+3072]
	vpsrlq ymm2, ymm0, 32
	vpsrlq ymm3, ymm1, 32
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+4096]
	vmovdqu ymm1, YMMWORD PTR [rdx+4096]
	vpsrlq ymm2, ymm0, 32
	vpsrlq ymm3, ymm1, 32
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+5120]
	vmovdqu ymm1, YMMWORD PTR [rdx+5120]
	vpsrlq ymm2, ymm0, 32
	vpsrlq ymm3, ymm1, 32
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vmovdqu ymm0, YMMWORD PTR [r10+6144]
	vmovdqu ymm1, YMMWORD PTR [rdx+6144]
	vpsrlq ymm2, ymm0, 32
	vpsrlq ymm3, ymm1, 32
	vpmuludq ymm2, ymm2, ymm3
	vpmuludq ymm0, ymm0, ymm1
	vpaddq ymm5, ymm5, ymm0
	vpaddq ymm6, ymm6, ymm2
	vpmuludq ymm2, ymm5, ymm14
	vpmuludq ymm2, ymm2, ymm15
	vpaddq ymm5, ymm5, ymm2
	vpsrlq ymm5, ymm5, 32
	vpmuludq ymm2, ymm6, ymm14
	vpmuludq ymm2, ymm2, ymm15
	vpaddq ymm6, ymm6, ymm2
	vpor ymm5, ymm5, ymm6
	vpsubd ymm5, ymm5, ymm15
	vpsrad ymm2, ymm5, 31
	vpand ymm2, ymm2, ymm15
	vpaddd ymm5, ymm5, ymm2
	vmovdqu YMMWORD PTR [r8], ymm5
	add r8, 32
	add r10, 32
	add rdx, 32
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
