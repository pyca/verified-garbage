// The functions of `src/internal/vg_mldsa_masks_ahead5_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_masks_ahead5_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	test r9, r9
	jne 20f
	mov r9d, 5
	call {vg_mldsa_masks_ahead8_avx512}
	jmp 21f
20:
	mov QWORD PTR [r8+2368], rbx
	mov QWORD PTR [r8+2376], r12
	mov QWORD PTR [r8+2384], r13
	mov QWORD PTR [r8+2392], r14
	mov rbx, r8
	mov r12, rcx
	mov r13, rsi
	mov r14, rdx
	mov r9d, 1
	call {vg_mldsa_masks_ahead8_avx512}
	mov r8, rbx
	mov rcx, r12
	mov rsi, r13
	mov rdx, r14
	mov rbx, QWORD PTR [r8+2368]
	mov r12, QWORD PTR [r8+2376]
	mov r13, QWORD PTR [r8+2384]
	mov r14, QWORD PTR [r8+2392]
	mov r11, rsi
	add r11, 136
	mov rdi, rdx
	add rdi, 4080
	mov r9, rdx
	add r9, 816
	mov r10, rdx
	add r10, 1496
	mov rsi, rdx
	add rsi, 2176
	vmovdqu64 ymm0, YMMWORD PTR [r8]
	vmovdqu64 ymm1, YMMWORD PTR [r8+32]
	vmovdqu64 ymm16, YMMWORD PTR [r8+64]
	vmovdqu64 ymm17, YMMWORD PTR [r8+96]
	vmovdqu64 ymm18, YMMWORD PTR [r8+128]
	vmovdqu64 ymm19, YMMWORD PTR [r8+160]
	vmovdqu64 ymm20, YMMWORD PTR [r8+192]
	vmovdqu64 ymm2, YMMWORD PTR [r8+224]
	vmovdqu64 ymm3, YMMWORD PTR [r8+256]
	vmovdqu64 ymm21, YMMWORD PTR [r8+288]
	vmovdqu64 ymm5, YMMWORD PTR [r8+320]
	vmovdqu64 ymm22, YMMWORD PTR [r8+352]
	vmovdqu64 ymm23, YMMWORD PTR [r8+384]
	vmovdqu64 ymm24, YMMWORD PTR [r8+416]
	vmovdqu64 ymm4, YMMWORD PTR [r8+448]
	vmovdqu64 ymm25, YMMWORD PTR [r8+480]
	vmovdqu64 ymm6, YMMWORD PTR [r8+512]
	vmovdqu64 ymm7, YMMWORD PTR [r8+544]
	vmovdqu64 ymm26, YMMWORD PTR [r8+576]
	vmovdqu64 ymm27, YMMWORD PTR [r8+608]
	vmovdqu64 ymm28, YMMWORD PTR [r8+640]
	vmovdqu64 ymm29, YMMWORD PTR [r8+672]
	vmovdqu64 ymm30, YMMWORD PTR [r8+704]
	vmovdqu64 ymm8, YMMWORD PTR [r8+736]
	vmovdqu64 ymm9, YMMWORD PTR [r8+768]
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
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
	add rax, 800
	add r10, 952
	call {vg_mldsa_masks_pull_avx512}
	mov eax, 8
	kmovw k1, eax
	mov rax, r8
	add rax, 808
	add rsi, 952
	call {vg_mldsa_masks_pull_avx512}
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	mov eax, 2
	kmovw k1, eax
	mov rax, r8
	add rax, 16
	add r9, 544
	call {vg_mldsa_masks_pull_avx512}
	call {vg_mldsa_masks_absorb4_avx512}
	call {vg_mldsa_masks_permute4_avx512}
	mov eax, 2
	kmovw k1, eax
	mov rax, r8
	add rax, 24
	add r9, 544
	call {vg_mldsa_masks_pull_avx512}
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
	mov eax, 31
	mov QWORD PTR [r8], rax
	movabs rax, -9223372036854775808
	mov QWORD PTR [r8+8], rax
	mov eax, 1
	kmovw k1, eax
	vpxorq ymm10, ymm10, ymm10
	vpblendmq zmm20 {k1}, zmm20, zmm10
	vpblendmq zmm2 {k1}, zmm2, zmm10
	vpblendmq zmm3 {k1}, zmm3, zmm10
	vpblendmq zmm21 {k1}, zmm21, zmm10
	vpblendmq zmm5 {k1}, zmm5, zmm10
	vpblendmq zmm22 {k1}, zmm22, zmm10
	vpblendmq zmm23 {k1}, zmm23, zmm10
	vpblendmq zmm24 {k1}, zmm24, zmm10
	vpblendmq zmm4 {k1}, zmm4, zmm10
	vpblendmq zmm25 {k1}, zmm25, zmm10
	vpblendmq zmm6 {k1}, zmm6, zmm10
	vpblendmq zmm7 {k1}, zmm7, zmm10
	vpblendmq zmm26 {k1}, zmm26, zmm10
	vpblendmq zmm27 {k1}, zmm27, zmm10
	vpblendmq zmm28 {k1}, zmm28, zmm10
	vpblendmq zmm29 {k1}, zmm29, zmm10
	vpblendmq zmm30 {k1}, zmm30, zmm10
	vpblendmq zmm8 {k1}, zmm8, zmm10
	vpblendmq zmm9 {k1}, zmm9, zmm10
	vpaddq ymm20 {k1}, ymm10, QWORD PTR [r8]{1to4}
	vpaddq ymm6 {k1}, ymm10, QWORD PTR [r8+8]{1to4}
	add r9, 2312
	call {vg_mldsa_masks_permute4_avx512}
	sub rdi, 952
	vmovdqa64 zmm10, zmm0
	vmovq QWORD PTR [rdi], xmm10
	vmovdqa64 zmm10, zmm1
	vmovq QWORD PTR [rdi+8], xmm10
	vmovdqa64 zmm10, zmm16
	vmovq QWORD PTR [rdi+16], xmm10
	vmovdqa64 zmm10, zmm17
	vmovq QWORD PTR [rdi+24], xmm10
	vmovdqa64 zmm10, zmm18
	vmovq QWORD PTR [rdi+32], xmm10
	vmovdqa64 zmm10, zmm19
	vmovq QWORD PTR [rdi+40], xmm10
	vmovdqa64 zmm10, zmm20
	vmovq QWORD PTR [rdi+48], xmm10
	vmovdqa64 zmm10, zmm2
	vmovq QWORD PTR [rdi+56], xmm10
	vmovdqa64 zmm10, zmm3
	vmovq QWORD PTR [rdi+64], xmm10
	vmovdqa64 zmm10, zmm21
	vmovq QWORD PTR [rdi+72], xmm10
	vmovdqa64 zmm10, zmm5
	vmovq QWORD PTR [rdi+80], xmm10
	vmovdqa64 zmm10, zmm22
	vmovq QWORD PTR [rdi+88], xmm10
	vmovdqa64 zmm10, zmm23
	vmovq QWORD PTR [rdi+96], xmm10
	vmovdqa64 zmm10, zmm24
	vmovq QWORD PTR [rdi+104], xmm10
	vmovdqa64 zmm10, zmm4
	vmovq QWORD PTR [rdi+112], xmm10
	vmovdqa64 zmm10, zmm25
	vmovq QWORD PTR [rdi+120], xmm10
	vmovdqa64 zmm10, zmm6
	vmovq QWORD PTR [rdi+128], xmm10
	vmovdqa64 zmm10, zmm7
	vmovq QWORD PTR [rdi+136], xmm10
	vmovdqa64 zmm10, zmm26
	vmovq QWORD PTR [rdi+144], xmm10
	vmovdqa64 zmm10, zmm27
	vmovq QWORD PTR [rdi+152], xmm10
	vmovdqa64 zmm10, zmm28
	vmovq QWORD PTR [rdi+160], xmm10
	vmovdqa64 zmm10, zmm29
	vmovq QWORD PTR [rdi+168], xmm10
	vmovdqa64 zmm10, zmm30
	vmovq QWORD PTR [rdi+176], xmm10
	vmovdqa64 zmm10, zmm8
	vmovq QWORD PTR [rdi+184], xmm10
	vmovdqa64 zmm10, zmm9
	vmovq QWORD PTR [rdi+192], xmm10
	vzeroupper
21:
	ret
	.cfi_endproc
	.p2align 6
