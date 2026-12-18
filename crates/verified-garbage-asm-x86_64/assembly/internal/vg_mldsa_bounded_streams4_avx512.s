// The functions of `src/internal/vg_mldsa_bounded_streams4_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mldsa_bounded_streams4_avx512:
	.cfi_startproc
	mov r10, rdx
	add r10, 8192
	mov r11, rdx
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1600], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1632], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1664], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1696], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1728], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1760], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1792], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1824], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1856], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1888], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1920], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1952], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+1984], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2016], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2048], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2080], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2112], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2144], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2176], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2208], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2240], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2272], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2304], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+2336], ymm0
	mov rax, QWORD PTR [rdi]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10], ymm0
	mov rax, QWORD PTR [rdi+8]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+32], ymm0
	mov rax, QWORD PTR [rdi+16]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+64], ymm0
	mov rax, QWORD PTR [rdi+24]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+96], ymm0
	mov rax, QWORD PTR [rdi+32]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+128], ymm0
	mov rax, QWORD PTR [rdi+40]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+160], ymm0
	mov rax, QWORD PTR [rdi+48]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+192], ymm0
	mov rax, QWORD PTR [rdi+56]
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+224], ymm0
	mov eax, esi
	add eax, 2031616
	mov QWORD PTR [r10+256], rax
	mov eax, esi
	add eax, 2031617
	mov QWORD PTR [r10+264], rax
	mov eax, esi
	add eax, 2031618
	mov QWORD PTR [r10+272], rax
	mov eax, esi
	add eax, 2031619
	mov QWORD PTR [r10+280], rax
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [r10+288], ymm0
	vmovdqu YMMWORD PTR [r10+320], ymm0
	vmovdqu YMMWORD PTR [r10+352], ymm0
	vmovdqu YMMWORD PTR [r10+384], ymm0
	vmovdqu YMMWORD PTR [r10+416], ymm0
	vmovdqu YMMWORD PTR [r10+448], ymm0
	vmovdqu YMMWORD PTR [r10+480], ymm0
	vmovdqu YMMWORD PTR [r10+544], ymm0
	vmovdqu YMMWORD PTR [r10+576], ymm0
	vmovdqu YMMWORD PTR [r10+608], ymm0
	vmovdqu YMMWORD PTR [r10+640], ymm0
	vmovdqu YMMWORD PTR [r10+672], ymm0
	vmovdqu YMMWORD PTR [r10+704], ymm0
	vmovdqu YMMWORD PTR [r10+736], ymm0
	vmovdqu YMMWORD PTR [r10+768], ymm0
	movabs rax, -9223372036854775808
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [r10+512], ymm0
	mov r8, r11
	add r8, 840
	mov r9d, 2
20:
	mov rdi, r10
	mov rsi, r10
	add rsi, 800
	mov rdx, r10
	add rdx, 1600
	mov rcx, r10
	add rcx, 2368
	vmovdqu64 ymm0, YMMWORD PTR [rdi]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+32]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+64]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+96]
	vmovdqu64 ymm18, YMMWORD PTR [rdi+128]
	vmovdqu64 ymm19, YMMWORD PTR [rdi+160]
	vmovdqu64 ymm20, YMMWORD PTR [rdi+192]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+224]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+256]
	vmovdqu64 ymm21, YMMWORD PTR [rdi+288]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+320]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+352]
	vmovdqu64 ymm23, YMMWORD PTR [rdi+384]
	vmovdqu64 ymm24, YMMWORD PTR [rdi+416]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+448]
	vmovdqu64 ymm25, YMMWORD PTR [rdi+480]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+512]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+544]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+576]
	vmovdqu64 ymm27, YMMWORD PTR [rdi+608]
	vmovdqu64 ymm28, YMMWORD PTR [rdi+640]
	vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
	vmovdqu64 ymm30, YMMWORD PTR [rdi+704]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+736]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+768]
21:
	vmovdqa ymm10, ymm0
	vpternlogq ymm10, ymm19, ymm5, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vmovdqa ymm11, ymm1
	vpternlogq ymm11, ymm20, ymm22, 150
	vpternlogq ymm11, ymm6, ymm29, 150
	vmovdqa ymm12, ymm2
	vpternlogq ymm12, ymm16, ymm23, 150
	vpternlogq ymm12, ymm7, ymm30, 150
	vmovdqa ymm13, ymm3
	vpternlogq ymm13, ymm17, ymm24, 150
	vpternlogq ymm13, ymm26, ymm8, 150
	vmovdqa ymm14, ymm4
	vpternlogq ymm14, ymm18, ymm21, 150
	vpternlogq ymm14, ymm27, ymm9, 150
	vprorq ymm15, ymm11, 63
	vpternlogq ymm0, ymm14, ymm15, 150
	vpternlogq ymm19, ymm14, ymm15, 150
	vpternlogq ymm5, ymm14, ymm15, 150
	vpternlogq ymm25, ymm14, ymm15, 150
	vpternlogq ymm28, ymm14, ymm15, 150
	vprorq ymm15, ymm12, 63
	vpternlogq ymm1, ymm10, ymm15, 150
	vpternlogq ymm20, ymm10, ymm15, 150
	vpternlogq ymm22, ymm10, ymm15, 150
	vpternlogq ymm6, ymm10, ymm15, 150
	vpternlogq ymm29, ymm10, ymm15, 150
	vprorq ymm15, ymm13, 63
	vpternlogq ymm16, ymm11, ymm15, 150
	vpternlogq ymm2, ymm11, ymm15, 150
	vpternlogq ymm23, ymm11, ymm15, 150
	vpternlogq ymm7, ymm11, ymm15, 150
	vpternlogq ymm30, ymm11, ymm15, 150
	vprorq ymm15, ymm14, 63
	vpternlogq ymm17, ymm12, ymm15, 150
	vpternlogq ymm3, ymm12, ymm15, 150
	vpternlogq ymm24, ymm12, ymm15, 150
	vpternlogq ymm26, ymm12, ymm15, 150
	vpternlogq ymm8, ymm12, ymm15, 150
	vprorq ymm15, ymm10, 63
	vpternlogq ymm18, ymm13, ymm15, 150
	vpternlogq ymm21, ymm13, ymm15, 150
	vpternlogq ymm4, ymm13, ymm15, 150
	vpternlogq ymm27, ymm13, ymm15, 150
	vpternlogq ymm9, ymm13, ymm15, 150
	vmovdqa ymm15, ymm1
	vprorq ymm1, ymm20, 20
	vprorq ymm20, ymm21, 44
	vprorq ymm21, ymm30, 3
	vprorq ymm30, ymm4, 25
	vprorq ymm4, ymm28, 46
	vprorq ymm28, ymm16, 2
	vprorq ymm16, ymm23, 21
	vprorq ymm23, ymm24, 39
	vprorq ymm24, ymm27, 56
	vprorq ymm27, ymm8, 8
	vprorq ymm8, ymm25, 23
	vprorq ymm25, ymm18, 37
	vprorq ymm18, ymm9, 50
	vprorq ymm9, ymm29, 62
	vprorq ymm29, ymm3, 9
	vprorq ymm3, ymm6, 19
	vprorq ymm6, ymm19, 28
	vprorq ymm19, ymm17, 36
	vprorq ymm17, ymm26, 43
	vprorq ymm26, ymm7, 49
	vprorq ymm7, ymm22, 54
	vprorq ymm22, ymm2, 58
	vprorq ymm2, ymm5, 61
	vprorq ymm5, ymm15, 63
	vmovdqa ymm10, ymm0
	vmovdqa ymm11, ymm1
	vpternlogq ymm0, ymm1, ymm16, 210
	vpternlogq ymm1, ymm16, ymm17, 210
	vpternlogq ymm16, ymm17, ymm18, 210
	vpternlogq ymm17, ymm18, ymm10, 210
	vpternlogq ymm18, ymm10, ymm11, 210
	vmovdqa ymm10, ymm2
	vmovdqa ymm11, ymm3
	vpternlogq ymm2, ymm3, ymm21, 210
	vpternlogq ymm3, ymm21, ymm19, 210
	vpternlogq ymm21, ymm19, ymm20, 210
	vpternlogq ymm19, ymm20, ymm10, 210
	vpternlogq ymm20, ymm10, ymm11, 210
	vmovdqa ymm10, ymm4
	vmovdqa ymm11, ymm5
	vpternlogq ymm4, ymm5, ymm22, 210
	vpternlogq ymm5, ymm22, ymm23, 210
	vpternlogq ymm22, ymm23, ymm24, 210
	vpternlogq ymm23, ymm24, ymm10, 210
	vpternlogq ymm24, ymm10, ymm11, 210
	vmovdqa ymm10, ymm6
	vmovdqa ymm11, ymm7
	vpternlogq ymm6, ymm7, ymm26, 210
	vpternlogq ymm7, ymm26, ymm27, 210
	vpternlogq ymm26, ymm27, ymm25, 210
	vpternlogq ymm27, ymm25, ymm10, 210
	vpternlogq ymm25, ymm10, ymm11, 210
	vmovdqa ymm10, ymm8
	vmovdqa ymm11, ymm9
	vpternlogq ymm8, ymm9, ymm28, 210
	vpternlogq ymm9, ymm28, ymm29, 210
	vpternlogq ymm28, ymm29, ymm30, 210
	vpternlogq ymm29, ymm30, ymm10, 210
	vpternlogq ymm30, ymm10, ymm11, 210
	vmovdqu64 ymm15, YMMWORD PTR [rdx]
	vpxorq ymm0, ymm0, ymm15
	add rdx, 32
	cmp rdx, rcx
	jne 21b
	vmovdqu64 YMMWORD PTR [rdi], ymm0
	vmovdqu64 YMMWORD PTR [rdi+32], ymm1
	vmovdqu64 YMMWORD PTR [rdi+64], ymm16
	vmovdqu64 YMMWORD PTR [rdi+96], ymm17
	vmovdqu64 YMMWORD PTR [rdi+128], ymm18
	vmovdqu64 YMMWORD PTR [rdi+160], ymm19
	vmovdqu64 YMMWORD PTR [rdi+192], ymm20
	vmovdqu64 YMMWORD PTR [rdi+224], ymm2
	vmovdqu64 YMMWORD PTR [rdi+256], ymm3
	vmovdqu64 YMMWORD PTR [rdi+288], ymm21
	vmovdqu64 YMMWORD PTR [rdi+320], ymm5
	vmovdqu64 YMMWORD PTR [rdi+352], ymm22
	vmovdqu64 YMMWORD PTR [rdi+384], ymm23
	vmovdqu64 YMMWORD PTR [rdi+416], ymm24
	vmovdqu64 YMMWORD PTR [rdi+448], ymm4
	vmovdqu64 YMMWORD PTR [rdi+480], ymm25
	vmovdqu64 YMMWORD PTR [rdi+512], ymm6
	vmovdqu64 YMMWORD PTR [rdi+544], ymm7
	vmovdqu64 YMMWORD PTR [rdi+576], ymm26
	vmovdqu64 YMMWORD PTR [rdi+608], ymm27
	vmovdqu64 YMMWORD PTR [rdi+640], ymm28
	vmovdqu64 YMMWORD PTR [rdi+672], ymm29
	vmovdqu64 YMMWORD PTR [rdi+704], ymm30
	vmovdqu64 YMMWORD PTR [rdi+736], ymm8
	vmovdqu64 YMMWORD PTR [rdi+768], ymm9
	mov rdi, r10
	mov rsi, r8
	mov ecx, 17
22:
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rsi+2048], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rsi+4096], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rsi+6144], rax
	add rdi, 32
	add rsi, 8
	sub rcx, 1
	jne 22b
	add r8, 136
	sub r9, 1
	jne 20b
	mov rdi, r10
	mov rsi, r11
	mov ecx, 25
23:
	mov rax, QWORD PTR [rdi]
	mov QWORD PTR [rsi], rax
	mov rax, QWORD PTR [rdi+8]
	mov QWORD PTR [rsi+2048], rax
	mov rax, QWORD PTR [rdi+16]
	mov QWORD PTR [rsi+4096], rax
	mov rax, QWORD PTR [rdi+24]
	mov QWORD PTR [rsi+6144], rax
	add rdi, 32
	add rsi, 8
	sub rcx, 1
	jne 23b
	vzeroupper
	mov eax, 1
	ret
	.cfi_endproc
	.p2align 6
