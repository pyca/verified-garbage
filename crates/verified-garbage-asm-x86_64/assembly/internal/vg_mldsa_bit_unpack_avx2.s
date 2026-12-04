// The functions of `src/internal/vg_mldsa_bit_unpack_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bit_unpack_avx2:
	mov ecx, ecx
	mov rsi, r8
	cmp ecx, 131072
	je 20f
	lea rax, {VG_MLDSA_UNPACK_TBL}
	vmovdqu ymm2, YMMWORD PTR [rax+64]
	vmovdqu ymm3, YMMWORD PTR [rax+96]
	mov eax, 1048575
	vmovq xmm4, rax
	vpbroadcastd ymm4, xmm4
	mov eax, 524288
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
22:
	vmovdqu xmm0, XMMWORD PTR [rdi]
	vmovdqu xmm1, XMMWORD PTR [rdi+4]
	vinserti128 ymm0, ymm0, xmm1, 1
	vpshufb ymm0, ymm0, ymm2
	vpsrlvd ymm0, ymm0, ymm3
	vpand ymm0, ymm0, ymm4
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 20
	add rsi, 32
	sub rcx, 1
	jne 22b
	jmp 21f
20:
	lea rax, {VG_MLDSA_UNPACK_TBL}
	vmovdqu ymm2, YMMWORD PTR [rax]
	vmovdqu ymm3, YMMWORD PTR [rax+32]
	mov eax, 262143
	vmovq xmm4, rax
	vpbroadcastd ymm4, xmm4
	mov eax, 131072
	vmovq xmm5, rax
	vpbroadcastd ymm5, xmm5
	mov eax, 8380417
	vmovq xmm6, rax
	vpbroadcastd ymm6, xmm6
	mov ecx, 32
23:
	vmovdqu xmm0, XMMWORD PTR [rdi]
	vmovdqu xmm1, XMMWORD PTR [rdi+2]
	vinserti128 ymm0, ymm0, xmm1, 1
	vpshufb ymm0, ymm0, ymm2
	vpsrlvd ymm0, ymm0, ymm3
	vpand ymm0, ymm0, ymm4
	vpsubd ymm0, ymm5, ymm0
	vpsrad ymm1, ymm0, 31
	vpand ymm1, ymm1, ymm6
	vpaddd ymm0, ymm0, ymm1
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 18
	add rsi, 32
	sub rcx, 1
	jne 23b
21:
	vzeroupper
	ret
	.p2align 6
