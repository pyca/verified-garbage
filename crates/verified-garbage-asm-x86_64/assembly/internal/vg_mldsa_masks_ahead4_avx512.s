// The functions of `src/internal/vg_mldsa_masks_ahead4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead4_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	vpbroadcastq ymm0, QWORD PTR [rdi]
	vpbroadcastq ymm1, QWORD PTR [rdi+8]
	vpbroadcastq ymm16, QWORD PTR [rdi+16]
	vpbroadcastq ymm17, QWORD PTR [rdi+24]
	vpbroadcastq ymm18, QWORD PTR [rdi+32]
	vpbroadcastq ymm19, QWORD PTR [rdi+40]
	vpbroadcastq ymm20, QWORD PTR [rdi+48]
	vpbroadcastq ymm2, QWORD PTR [rdi+56]
	mov rax, QWORD PTR [rdi+64]
	add rax, 2031616
	mov QWORD PTR [r8+8], rax
	add rax, 1
	mov QWORD PTR [r8+16], rax
	add rax, 1
	mov QWORD PTR [r8+24], rax
	add rax, 1
	mov QWORD PTR [r8], rax
	vmovdqu64 ymm3, YMMWORD PTR [r8]
	movabs rax, -9223372036854775808
	mov QWORD PTR [r8], rax
	vpbroadcastq ymm6, QWORD PTR [r8]
	vpxorq ymm21, ymm21, ymm21
	vpxorq ymm5, ymm5, ymm5
	vpxorq ymm22, ymm22, ymm22
	vpxorq ymm23, ymm23, ymm23
	vpxorq ymm24, ymm24, ymm24
	vpxorq ymm4, ymm4, ymm4
	vpxorq ymm25, ymm25, ymm25
	vpxorq ymm7, ymm7, ymm7
	vpxorq ymm26, ymm26, ymm26
	vpxorq ymm27, ymm27, ymm27
	vpxorq ymm28, ymm28, ymm28
	vpxorq ymm29, ymm29, ymm29
	vpxorq ymm30, ymm30, ymm30
	vpxorq ymm8, ymm8, ymm8
	vpxorq ymm9, ymm9, ymm9
	test r9, r9
	jne 20f
	mov r11, rsi
	mov rdi, rdx
	add rdi, 2720
	mov r9, rdx
	add r9, 680
	mov r10, rdx
	add r10, 1360
	mov rsi, rdx
	add rsi, 2040
	call {vg_mldsa_masks_permute4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	jmp 21f
20:
	mov r11, rsi
	mov rdi, rdx
	add rdi, 4080
	mov r9, rdx
	add r9, 680
	mov r10, rdx
	add r10, 1360
	mov rsi, rdx
	add rsi, 2040
	mov rax, r8
	add rax, 0
	call {vg_mldsa_masks_park_avx512}
	vpxorq ymm10, ymm10, ymm10
	mov eax, 1
	kmovw k1, eax
	vpblendmq zmm0 {k1}, zmm0, zmm10
	vpblendmq zmm1 {k1}, zmm1, zmm10
	vpblendmq zmm16 {k1}, zmm16, zmm10
	vpblendmq zmm17 {k1}, zmm17, zmm10
	vpblendmq zmm18 {k1}, zmm18, zmm10
	vpblendmq zmm19 {k1}, zmm19, zmm10
	vpblendmq zmm20 {k1}, zmm20, zmm10
	vpblendmq zmm2 {k1}, zmm2, zmm10
	vpblendmq zmm3 {k1}, zmm3, zmm10
	vpblendmq zmm6 {k1}, zmm6, zmm10
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	mov rax, r8
	add rax, 800
	call {vg_mldsa_masks_park_avx512}
	mov eax, 8
	kmovw k1, eax
	mov rax, r8
	add rax, 0
	add rsi, 544
	call {vg_mldsa_masks_pull_avx512}
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	mov rax, r8
	add rax, 0
	call {vg_mldsa_masks_park_avx512}
	mov eax, 4
	kmovw k1, eax
	mov rax, r8
	add rax, 824
	add r10, 408
	call {vg_mldsa_masks_pull_avx512}
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	mov eax, 2
	kmovw k1, eax
	mov rax, r8
	add rax, 16
	add r9, 408
	call {vg_mldsa_masks_pull_avx512}
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	vmovdqa64 zmm10, zmm0
	vmovq QWORD PTR [rcx], xmm10
	vmovdqa64 zmm10, zmm1
	vmovq QWORD PTR [rcx+8], xmm10
	vmovdqa64 zmm10, zmm16
	vmovq QWORD PTR [rcx+16], xmm10
	vmovdqa64 zmm10, zmm17
	vmovq QWORD PTR [rcx+24], xmm10
	vmovdqa64 zmm10, zmm18
	vmovq QWORD PTR [rcx+32], xmm10
	vmovdqa64 zmm10, zmm19
	vmovq QWORD PTR [rcx+40], xmm10
	vmovdqa64 zmm10, zmm20
	vmovq QWORD PTR [rcx+48], xmm10
	vmovdqa64 zmm10, zmm2
	vmovq QWORD PTR [rcx+56], xmm10
	vmovdqa64 zmm10, zmm3
	vmovq QWORD PTR [rcx+64], xmm10
	vmovdqa64 zmm10, zmm21
	vmovq QWORD PTR [rcx+72], xmm10
	vmovdqa64 zmm10, zmm5
	vmovq QWORD PTR [rcx+80], xmm10
	vmovdqa64 zmm10, zmm22
	vmovq QWORD PTR [rcx+88], xmm10
	vmovdqa64 zmm10, zmm23
	vmovq QWORD PTR [rcx+96], xmm10
	vmovdqa64 zmm10, zmm24
	vmovq QWORD PTR [rcx+104], xmm10
	vmovdqa64 zmm10, zmm4
	vmovq QWORD PTR [rcx+112], xmm10
	vmovdqa64 zmm10, zmm25
	vmovq QWORD PTR [rcx+120], xmm10
	vmovdqa64 zmm10, zmm6
	vmovq QWORD PTR [rcx+128], xmm10
	vmovdqa64 zmm10, zmm7
	vmovq QWORD PTR [rcx+136], xmm10
	vmovdqa64 zmm10, zmm26
	vmovq QWORD PTR [rcx+144], xmm10
	vmovdqa64 zmm10, zmm27
	vmovq QWORD PTR [rcx+152], xmm10
	vmovdqa64 zmm10, zmm28
	vmovq QWORD PTR [rcx+160], xmm10
	vmovdqa64 zmm10, zmm29
	vmovq QWORD PTR [rcx+168], xmm10
	vmovdqa64 zmm10, zmm30
	vmovq QWORD PTR [rcx+176], xmm10
	vmovdqa64 zmm10, zmm8
	vmovq QWORD PTR [rcx+184], xmm10
	vmovdqa64 zmm10, zmm9
	vmovq QWORD PTR [rcx+192], xmm10
21:
	vzeroupper
	ret
	.cfi_endproc
	.p2align 6
