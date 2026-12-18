// The functions of `src/internal/vg_mldsa_unpack_t1_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_unpack_t1_avx2:
	.cfi_startproc
	lea rax, {VG_MLDSA_UNPACK_TBL}
	vmovdqu ymm2, YMMWORD PTR [rax+128]
	vmovdqu ymm3, YMMWORD PTR [rax+160]
	mov eax, 1023
	vmovq xmm4, rax
	vpbroadcastd ymm4, xmm4
	mov ecx, 32
20:
	mov rax, QWORD PTR [rdi]
	vmovq xmm0, rax
	mov rax, QWORD PTR [rdi+2]
	vmovq xmm1, rax
	vinserti128 ymm0, ymm0, xmm1, 1
	vpshufb ymm0, ymm0, ymm2
	vpsrlvd ymm0, ymm0, ymm3
	vpand ymm0, ymm0, ymm4
	vpslld ymm0, ymm0, 13
	vmovdqu YMMWORD PTR [rsi], ymm0
	add rdi, 10
	add rsi, 32
	sub rcx, 1
	jne 20b
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
