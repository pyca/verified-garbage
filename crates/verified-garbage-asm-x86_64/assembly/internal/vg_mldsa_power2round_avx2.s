// The functions of `src/internal/vg_mldsa_power2round_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_power2round_avx2:
	mov eax, 4095
	vmovq xmm8, rax
	vpbroadcastd ymm8, xmm8
	mov eax, 8380417
	vmovq xmm15, rax
	vpbroadcastd ymm15, xmm15
	mov ecx, 32
20:
	vmovdqu ymm0, YMMWORD PTR [rdi]
	vmovdqa ymm1, ymm0
	vpaddd ymm0, ymm0, ymm8
	vpsrld ymm0, ymm0, 13
	vpslld ymm2, ymm0, 13
	vpsubd ymm1, ymm1, ymm2
	vpsrad ymm2, ymm1, 31
	vpand ymm2, ymm2, ymm15
	vpaddd ymm1, ymm1, ymm2
	vmovdqu YMMWORD PTR [rsi], ymm0
	vmovdqu YMMWORD PTR [rdx], ymm1
	add rdi, 32
	add rsi, 32
	add rdx, 32
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.p2align 6
