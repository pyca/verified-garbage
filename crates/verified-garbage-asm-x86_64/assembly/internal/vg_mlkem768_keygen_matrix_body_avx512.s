// The functions of `src/internal/vg_mlkem768_keygen_matrix_body_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem768_keygen_matrix_body_avx512:
	mov QWORD PTR [rcx+840], rbx
	mov QWORD PTR [rcx+848], rbp
	mov QWORD PTR [rcx+856], r12
	mov QWORD PTR [rcx+864], r13
	mov QWORD PTR [rcx+872], r14
	mov QWORD PTR [rcx+880], r15
	mov rbx, rcx
	mov rbp, rdi
	mov r12, rsi
	mov r13, rdx
	mov r15d, 1
	mov eax, 3
	mov BYTE PTR [rbx+896], al
	xor eax, eax
	mov QWORD PTR [rbx], rax
	mov QWORD PTR [rbx+8], rax
	mov QWORD PTR [rbx+16], rax
	mov QWORD PTR [rbx+24], rax
	mov QWORD PTR [rbx+32], rax
	mov QWORD PTR [rbx+40], rax
	mov QWORD PTR [rbx+48], rax
	mov QWORD PTR [rbx+56], rax
	mov QWORD PTR [rbx+64], rax
	mov QWORD PTR [rbx+72], rax
	mov QWORD PTR [rbx+80], rax
	mov QWORD PTR [rbx+88], rax
	mov QWORD PTR [rbx+96], rax
	mov QWORD PTR [rbx+104], rax
	mov QWORD PTR [rbx+112], rax
	mov QWORD PTR [rbx+120], rax
	mov QWORD PTR [rbx+128], rax
	mov QWORD PTR [rbx+136], rax
	mov QWORD PTR [rbx+144], rax
	mov QWORD PTR [rbx+152], rax
	mov QWORD PTR [rbx+160], rax
	mov QWORD PTR [rbx+168], rax
	mov QWORD PTR [rbx+176], rax
	mov QWORD PTR [rbx+184], rax
	mov QWORD PTR [rbx+192], rax
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	xor edx, edx
	mov rcx, rbp
	add rcx, 0
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 32
	mov rcx, rbx
	add rcx, 896
	mov r8d, 1
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	mov edx, 33
	mov ecx, 6
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 72
	xor edx, edx
	mov rcx, rbx
	add rcx, 1024
	mov r8d, 64
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	mov rdi, rbx
	add rdi, 904
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
20:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 20b
	mov r8, rbx
	add r8, 18688
	mov r9d, 2
	mov r10d, 1
21:
	mov rax, 1
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11840], ymm0
	mov rax, 32898
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11872], ymm0
	movabs rax, -9223372036854742902
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11904], ymm0
	movabs rax, -9223372034707259392
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11936], ymm0
	mov rax, 32907
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+11968], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12000], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12032], ymm0
	movabs rax, -9223372036854743031
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12064], ymm0
	mov rax, 138
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12096], ymm0
	mov rax, 136
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12128], ymm0
	movabs rax, 2147516425
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12160], ymm0
	movabs rax, 2147483658
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12192], ymm0
	movabs rax, 2147516555
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12224], ymm0
	movabs rax, -9223372036854775669
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12256], ymm0
	movabs rax, -9223372036854742903
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12288], ymm0
	movabs rax, -9223372036854743037
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12320], ymm0
	movabs rax, -9223372036854743038
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12352], ymm0
	movabs rax, -9223372036854775680
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12384], ymm0
	mov rax, 32778
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12416], ymm0
	movabs rax, -9223372034707292150
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12448], ymm0
	movabs rax, -9223372034707259263
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12480], ymm0
	movabs rax, -9223372036854742912
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12512], ymm0
	movabs rax, 2147483649
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12544], ymm0
	movabs rax, -9223372034707259384
	vmovq xmm0, rax
	vpbroadcastq ymm0, xmm0
	vmovdqu YMMWORD PTR [rbx+12576], ymm0
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx+10240], ymm0
	vmovdqu YMMWORD PTR [rbx+10272], ymm0
	vmovdqu YMMWORD PTR [rbx+10304], ymm0
	vmovdqu YMMWORD PTR [rbx+10336], ymm0
	vmovdqu YMMWORD PTR [rbx+10368], ymm0
	vmovdqu YMMWORD PTR [rbx+10400], ymm0
	vmovdqu YMMWORD PTR [rbx+10432], ymm0
	vmovdqu YMMWORD PTR [rbx+10464], ymm0
	vmovdqu YMMWORD PTR [rbx+10496], ymm0
	vmovdqu YMMWORD PTR [rbx+10528], ymm0
	vmovdqu YMMWORD PTR [rbx+10560], ymm0
	vmovdqu YMMWORD PTR [rbx+10592], ymm0
	vmovdqu YMMWORD PTR [rbx+10624], ymm0
	vmovdqu YMMWORD PTR [rbx+10656], ymm0
	vmovdqu YMMWORD PTR [rbx+10688], ymm0
	vmovdqu YMMWORD PTR [rbx+10720], ymm0
	vmovdqu YMMWORD PTR [rbx+10752], ymm0
	vmovdqu YMMWORD PTR [rbx+10784], ymm0
	vmovdqu YMMWORD PTR [rbx+10816], ymm0
	vmovdqu YMMWORD PTR [rbx+10848], ymm0
	vmovdqu YMMWORD PTR [rbx+10880], ymm0
	vmovdqu YMMWORD PTR [rbx+10912], ymm0
	vmovdqu YMMWORD PTR [rbx+10944], ymm0
	vmovdqu YMMWORD PTR [rbx+10976], ymm0
	vmovdqu YMMWORD PTR [rbx+11008], ymm0
	mov rax, QWORD PTR [rbx+1056]
	mov QWORD PTR [rbx+10240], rax
	mov QWORD PTR [rbx+10248], rax
	mov QWORD PTR [rbx+10256], rax
	mov QWORD PTR [rbx+10264], rax
	mov rax, QWORD PTR [rbx+1064]
	mov QWORD PTR [rbx+10272], rax
	mov QWORD PTR [rbx+10280], rax
	mov QWORD PTR [rbx+10288], rax
	mov QWORD PTR [rbx+10296], rax
	mov rax, QWORD PTR [rbx+1072]
	mov QWORD PTR [rbx+10304], rax
	mov QWORD PTR [rbx+10312], rax
	mov QWORD PTR [rbx+10320], rax
	mov QWORD PTR [rbx+10328], rax
	mov rax, QWORD PTR [rbx+1080]
	mov QWORD PTR [rbx+10336], rax
	mov QWORD PTR [rbx+10344], rax
	mov QWORD PTR [rbx+10352], rax
	mov QWORD PTR [rbx+10360], rax
	mov rax, r9
	mov BYTE PTR [rbx+10368], al
	add rax, 1
	mov BYTE PTR [rbx+10376], al
	add rax, 1
	mov BYTE PTR [rbx+10384], al
	add rax, 1
	mov BYTE PTR [rbx+10392], al
	add rax, 1
	mov eax, 31
	mov BYTE PTR [rbx+10369], al
	mov BYTE PTR [rbx+10377], al
	mov BYTE PTR [rbx+10385], al
	mov BYTE PTR [rbx+10393], al
	mov eax, 128
	mov BYTE PTR [rbx+10759], al
	mov BYTE PTR [rbx+10767], al
	mov BYTE PTR [rbx+10775], al
	mov BYTE PTR [rbx+10783], al
	mov rdi, rbx
	add rdi, 10240
	mov rsi, rbx
	add rsi, 11040
	mov rdx, rbx
	add rdx, 11840
	mov rcx, rbx
	add rcx, 12608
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
22:
	vmovdqa64 ymm14, ymm17
	vmovdqa64 ymm13, ymm1
	vpternlogq ymm14, ymm3, ymm24, 150
	vmovdqa64 ymm12, ymm18
	vpternlogq ymm12, ymm21, ymm4, 150
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm10, ymm19, ymm5, 150
	vmovdqa64 ymm11, ymm16
	vpternlogq ymm11, ymm2, ymm23, 150
	vpternlogq ymm11, ymm7, ymm30, 150
	vprorq ymm31, ymm11, 63
	vpternlogq ymm13, ymm20, ymm22, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vpternlogq ymm22, ymm10, ymm31, 150
	vpternlogq ymm13, ymm6, ymm29, 150
	vpternlogq ymm6, ymm10, ymm31, 150
	vpternlogq ymm12, ymm27, ymm9, 150
	vpternlogq ymm20, ymm10, ymm31, 150
	vpternlogq ymm29, ymm10, ymm31, 150
	vpternlogq ymm1, ymm10, ymm31, 150
	vprorq ymm31, ymm12, 63
	vpternlogq ymm3, ymm11, ymm31, 150
	vpternlogq ymm14, ymm26, ymm8, 150
	vpternlogq ymm8, ymm11, ymm31, 150
	vprorq ymm10, ymm10, 63
	vpternlogq ymm18, ymm14, ymm10, 150
	vpternlogq ymm17, ymm11, ymm31, 150
	vpternlogq ymm26, ymm11, ymm31, 150
	vpternlogq ymm24, ymm11, ymm31, 150
	vprorq ymm11, ymm14, 63
	vpternlogq ymm30, ymm13, ymm11, 150
	vpternlogq ymm9, ymm14, ymm10, 150
	vpternlogq ymm16, ymm13, ymm11, 150
	vprorq ymm31, ymm13, 63
	vpternlogq ymm28, ymm12, ymm31, 150
	vpternlogq ymm25, ymm12, ymm31, 150
	vpternlogq ymm0, ymm12, ymm31, 150
	vpternlogq ymm19, ymm12, ymm31, 150
	vpternlogq ymm5, ymm12, ymm31, 150
	vprorq ymm12, ymm20, 20
	vpternlogq ymm23, ymm13, ymm11, 150
	vprorq ymm31, ymm22, 54
	vprorq ymm20, ymm26, 43
	vprorq ymm26, ymm9, 50
	vprorq ymm9, ymm23, 21
	vpternlogq ymm21, ymm14, ymm10, 150
	vprorq ymm22, ymm6, 19
	vprorq ymm5, ymm5, 61
	vpternlogq ymm4, ymm14, ymm10, 150
	vmovdqa64 ymm23, ymm12
	vprorq ymm6, ymm17, 36
	vpternlogq ymm27, ymm14, ymm10, 150
	vprorq ymm14, ymm1, 63
	vprorq ymm1, ymm24, 39
	vpternlogq ymm23, ymm9, ymm20, 210
	vprorq ymm17, ymm21, 44
	vprorq ymm21, ymm30, 3
	vpternlogq ymm7, ymm13, ymm11, 150
	vpternlogq ymm2, ymm13, ymm11, 150
	vprorq ymm24, ymm27, 56
	vprorq ymm27, ymm2, 58
	vprorq ymm13, ymm29, 62
	vmovdqu64 ymm15, YMMWORD PTR [rdx]
	vmovdqa64 ymm2, ymm9
	vpternlogq ymm9, ymm20, ymm26, 210
	vmovdqa64 ymm11, ymm21
	vmovdqa64 ymm30, ymm22
	vpternlogq ymm30, ymm21, ymm6, 210
	vpternlogq ymm21, ymm6, ymm17, 210
	vpternlogq ymm6, ymm17, ymm5, 210
	vpternlogq ymm17, ymm5, ymm22, 210
	vpternlogq ymm5, ymm22, ymm11, 210
	vmovdqa64 ymm11, ymm9
	vprorq ymm22, ymm8, 8
	vprorq ymm8, ymm18, 37
	vpternlogq ymm20, ymm26, ymm0, 210
	vprorq ymm28, ymm28, 46
	vprorq ymm19, ymm19, 28
	vprorq ymm18, ymm7, 49
	vpternlogq ymm26, ymm0, ymm12, 210
	vmovdqa64 ymm7, ymm31
	vprorq ymm29, ymm3, 9
	vpternlogq ymm0, ymm12, ymm2, 210
	vmovdqa64 ymm2, ymm14
	vmovdqa64 ymm10, ymm27
	vprorq ymm3, ymm4, 25
	vpternlogq ymm2, ymm27, ymm1, 210
	vpternlogq ymm27, ymm1, ymm24, 210
	vpternlogq ymm1, ymm24, ymm28, 210
	vpternlogq ymm11, ymm5, ymm1, 150
	vprorq ymm25, ymm25, 23
	vpxorq ymm0, ymm0, ymm15
	vprorq ymm4, ymm16, 2
	vmovdqa64 ymm16, ymm13
	vpternlogq ymm24, ymm28, ymm14, 210
	vpternlogq ymm28, ymm14, ymm10, 210
	vmovdqa64 ymm10, ymm18
	vmovdqa64 ymm14, ymm4
	vmovdqa64 ymm12, ymm26
	vpternlogq ymm12, ymm21, ymm28, 150
	vpternlogq ymm7, ymm18, ymm22, 210
	vpternlogq ymm18, ymm22, ymm8, 210
	vpternlogq ymm22, ymm8, ymm19, 210
	vpternlogq ymm8, ymm19, ymm31, 210
	vpternlogq ymm19, ymm31, ymm10, 210
	vpternlogq ymm16, ymm4, ymm29, 210
	vpternlogq ymm4, ymm29, ymm3, 210
	vpternlogq ymm29, ymm3, ymm25, 210
	vpternlogq ymm12, ymm22, ymm16, 150
	vpternlogq ymm3, ymm25, ymm13, 210
	vmovdqa64 ymm10, ymm0
	vprorq ymm31, ymm12, 63
	vpternlogq ymm25, ymm13, ymm14, 210
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm17, ymm27, 150
	vpternlogq ymm11, ymm7, ymm3, 150
	vprorq ymm14, ymm11, 63
	vpternlogq ymm10, ymm6, ymm2, 150
	vpternlogq ymm13, ymm19, ymm29, 150
	vpternlogq ymm10, ymm8, ymm4, 150
	vpternlogq ymm17, ymm10, ymm14, 150
	vpternlogq ymm23, ymm10, ymm14, 150
	vpternlogq ymm19, ymm10, ymm14, 150
	vpternlogq ymm29, ymm10, ymm14, 150
	vpternlogq ymm27, ymm10, ymm14, 150
	vmovdqa64 ymm14, ymm20
	vpternlogq ymm14, ymm30, ymm24, 150
	vpternlogq ymm30, ymm11, ymm31, 150
	vpternlogq ymm14, ymm18, ymm25, 150
	vprorq ymm10, ymm10, 63
	vpternlogq ymm16, ymm14, ymm10, 150
	vpternlogq ymm25, ymm11, ymm31, 150
	vpternlogq ymm18, ymm11, ymm31, 150
	vpternlogq ymm20, ymm11, ymm31, 150
	vpternlogq ymm24, ymm11, ymm31, 150
	vprorq ymm11, ymm14, 63
	vpternlogq ymm3, ymm13, ymm11, 150
	vprorq ymm31, ymm29, 62
	vpternlogq ymm22, ymm14, ymm10, 150
	vprorq ymm29, ymm13, 63
	vpternlogq ymm6, ymm12, ymm29, 150
	vpternlogq ymm0, ymm12, ymm29, 150
	vpternlogq ymm28, ymm14, ymm10, 150
	vpternlogq ymm21, ymm14, ymm10, 150
	vpternlogq ymm26, ymm14, ymm10, 150
	vprorq ymm10, ymm19, 19
	vprorq ymm19, ymm20, 36
	vprorq ymm20, ymm21, 44
	vprorq ymm21, ymm3, 3
	vpternlogq ymm4, ymm12, ymm29, 150
	vpternlogq ymm2, ymm12, ymm29, 150
	vprorq ymm2, ymm2, 61
	vmovdqu64 ymm15, YMMWORD PTR [rdx+32]
	vpternlogq ymm8, ymm12, ymm29, 150
	vprorq ymm12, ymm23, 63
	vprorq ymm29, ymm17, 20
	vprorq ymm17, ymm18, 43
	vprorq ymm4, ymm4, 46
	vpternlogq ymm1, ymm13, ymm11, 150
	vprorq ymm18, ymm16, 50
	vprorq ymm16, ymm1, 21
	vpternlogq ymm5, ymm13, ymm11, 150
	vmovdqa64 ymm3, ymm10
	vpternlogq ymm3, ymm21, ymm19, 210
	vprorq ymm23, ymm24, 39
	vprorq ymm24, ymm22, 56
	vprorq ymm22, ymm5, 58
	vmovdqa64 ymm5, ymm16
	vprorq ymm14, ymm27, 54
	vmovdqa64 ymm1, ymm29
	vpternlogq ymm1, ymm16, ymm17, 210
	vpternlogq ymm16, ymm17, ymm18, 210
	vpternlogq ymm9, ymm13, ymm11, 150
	vpternlogq ymm17, ymm18, ymm0, 210
	vpternlogq ymm7, ymm13, ymm11, 150
	vpternlogq ymm18, ymm0, ymm29, 210
	vpternlogq ymm0, ymm29, ymm5, 210
	vmovdqa64 ymm13, ymm21
	vmovdqa64 ymm5, ymm12
	vprorq ymm6, ymm6, 28
	vprorq ymm29, ymm30, 9
	vprorq ymm30, ymm28, 25
	vprorq ymm28, ymm9, 2
	vprorq ymm27, ymm25, 8
	vprorq ymm25, ymm26, 37
	vprorq ymm26, ymm7, 49
	vpxorq ymm0, ymm0, ymm15
	vpternlogq ymm5, ymm22, ymm23, 210
	vmovdqa64 ymm11, ymm22
	vpternlogq ymm22, ymm23, ymm24, 210
	vpternlogq ymm23, ymm24, ymm4, 210
	vpternlogq ymm24, ymm4, ymm12, 210
	vpternlogq ymm4, ymm12, ymm11, 210
	vpternlogq ymm21, ymm19, ymm20, 210
	vpternlogq ymm19, ymm20, ymm2, 210
	vmovdqa64 ymm9, ymm31
	vmovdqa64 ymm12, ymm28
	vpternlogq ymm20, ymm2, ymm10, 210
	vmovdqa64 ymm11, ymm26
	vmovdqa64 ymm7, ymm14
	vpternlogq ymm7, ymm26, ymm27, 210
	vpternlogq ymm26, ymm27, ymm25, 210
	vprorq ymm8, ymm8, 23
	vpternlogq ymm9, ymm28, ymm29, 210
	vpternlogq ymm28, ymm29, ymm30, 210
	vpternlogq ymm27, ymm25, ymm6, 210
	vpternlogq ymm29, ymm30, ymm8, 210
	vpternlogq ymm30, ymm8, ymm31, 210
	vpternlogq ymm2, ymm10, ymm13, 210
	vpternlogq ymm25, ymm6, ymm14, 210
	vpternlogq ymm6, ymm14, ymm11, 210
	vpternlogq ymm8, ymm31, ymm12, 210
	add rdx, 64
	cmp rdx, rcx
	jne 22b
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
	mov rax, QWORD PTR [rbx+10240]
	mov QWORD PTR [r8], rax
	mov rax, QWORD PTR [rbx+10272]
	mov QWORD PTR [r8+8], rax
	mov rax, QWORD PTR [rbx+10304]
	mov QWORD PTR [r8+16], rax
	mov rax, QWORD PTR [rbx+10336]
	mov QWORD PTR [r8+24], rax
	mov rax, QWORD PTR [rbx+10368]
	mov QWORD PTR [r8+32], rax
	mov rax, QWORD PTR [rbx+10400]
	mov QWORD PTR [r8+40], rax
	mov rax, QWORD PTR [rbx+10432]
	mov QWORD PTR [r8+48], rax
	mov rax, QWORD PTR [rbx+10464]
	mov QWORD PTR [r8+56], rax
	mov rax, QWORD PTR [rbx+10496]
	mov QWORD PTR [r8+64], rax
	mov rax, QWORD PTR [rbx+10528]
	mov QWORD PTR [r8+72], rax
	mov rax, QWORD PTR [rbx+10560]
	mov QWORD PTR [r8+80], rax
	mov rax, QWORD PTR [rbx+10592]
	mov QWORD PTR [r8+88], rax
	mov rax, QWORD PTR [rbx+10624]
	mov QWORD PTR [r8+96], rax
	mov rax, QWORD PTR [rbx+10656]
	mov QWORD PTR [r8+104], rax
	mov rax, QWORD PTR [rbx+10688]
	mov QWORD PTR [r8+112], rax
	mov rax, QWORD PTR [rbx+10720]
	mov QWORD PTR [r8+120], rax
	mov rax, QWORD PTR [rbx+10248]
	mov QWORD PTR [r8+128], rax
	mov rax, QWORD PTR [rbx+10280]
	mov QWORD PTR [r8+136], rax
	mov rax, QWORD PTR [rbx+10312]
	mov QWORD PTR [r8+144], rax
	mov rax, QWORD PTR [rbx+10344]
	mov QWORD PTR [r8+152], rax
	mov rax, QWORD PTR [rbx+10376]
	mov QWORD PTR [r8+160], rax
	mov rax, QWORD PTR [rbx+10408]
	mov QWORD PTR [r8+168], rax
	mov rax, QWORD PTR [rbx+10440]
	mov QWORD PTR [r8+176], rax
	mov rax, QWORD PTR [rbx+10472]
	mov QWORD PTR [r8+184], rax
	mov rax, QWORD PTR [rbx+10504]
	mov QWORD PTR [r8+192], rax
	mov rax, QWORD PTR [rbx+10536]
	mov QWORD PTR [r8+200], rax
	mov rax, QWORD PTR [rbx+10568]
	mov QWORD PTR [r8+208], rax
	mov rax, QWORD PTR [rbx+10600]
	mov QWORD PTR [r8+216], rax
	mov rax, QWORD PTR [rbx+10632]
	mov QWORD PTR [r8+224], rax
	mov rax, QWORD PTR [rbx+10664]
	mov QWORD PTR [r8+232], rax
	mov rax, QWORD PTR [rbx+10696]
	mov QWORD PTR [r8+240], rax
	mov rax, QWORD PTR [rbx+10728]
	mov QWORD PTR [r8+248], rax
	mov rax, QWORD PTR [rbx+10256]
	mov QWORD PTR [r8+256], rax
	mov rax, QWORD PTR [rbx+10288]
	mov QWORD PTR [r8+264], rax
	mov rax, QWORD PTR [rbx+10320]
	mov QWORD PTR [r8+272], rax
	mov rax, QWORD PTR [rbx+10352]
	mov QWORD PTR [r8+280], rax
	mov rax, QWORD PTR [rbx+10384]
	mov QWORD PTR [r8+288], rax
	mov rax, QWORD PTR [rbx+10416]
	mov QWORD PTR [r8+296], rax
	mov rax, QWORD PTR [rbx+10448]
	mov QWORD PTR [r8+304], rax
	mov rax, QWORD PTR [rbx+10480]
	mov QWORD PTR [r8+312], rax
	mov rax, QWORD PTR [rbx+10512]
	mov QWORD PTR [r8+320], rax
	mov rax, QWORD PTR [rbx+10544]
	mov QWORD PTR [r8+328], rax
	mov rax, QWORD PTR [rbx+10576]
	mov QWORD PTR [r8+336], rax
	mov rax, QWORD PTR [rbx+10608]
	mov QWORD PTR [r8+344], rax
	mov rax, QWORD PTR [rbx+10640]
	mov QWORD PTR [r8+352], rax
	mov rax, QWORD PTR [rbx+10672]
	mov QWORD PTR [r8+360], rax
	mov rax, QWORD PTR [rbx+10704]
	mov QWORD PTR [r8+368], rax
	mov rax, QWORD PTR [rbx+10736]
	mov QWORD PTR [r8+376], rax
	mov rax, QWORD PTR [rbx+10264]
	mov QWORD PTR [r8+384], rax
	mov rax, QWORD PTR [rbx+10296]
	mov QWORD PTR [r8+392], rax
	mov rax, QWORD PTR [rbx+10328]
	mov QWORD PTR [r8+400], rax
	mov rax, QWORD PTR [rbx+10360]
	mov QWORD PTR [r8+408], rax
	mov rax, QWORD PTR [rbx+10392]
	mov QWORD PTR [r8+416], rax
	mov rax, QWORD PTR [rbx+10424]
	mov QWORD PTR [r8+424], rax
	mov rax, QWORD PTR [rbx+10456]
	mov QWORD PTR [r8+432], rax
	mov rax, QWORD PTR [rbx+10488]
	mov QWORD PTR [r8+440], rax
	mov rax, QWORD PTR [rbx+10520]
	mov QWORD PTR [r8+448], rax
	mov rax, QWORD PTR [rbx+10552]
	mov QWORD PTR [r8+456], rax
	mov rax, QWORD PTR [rbx+10584]
	mov QWORD PTR [r8+464], rax
	mov rax, QWORD PTR [rbx+10616]
	mov QWORD PTR [r8+472], rax
	mov rax, QWORD PTR [rbx+10648]
	mov QWORD PTR [r8+480], rax
	mov rax, QWORD PTR [rbx+10680]
	mov QWORD PTR [r8+488], rax
	mov rax, QWORD PTR [rbx+10712]
	mov QWORD PTR [r8+496], rax
	mov rax, QWORD PTR [rbx+10744]
	mov QWORD PTR [r8+504], rax
	vzeroupper
	add r8, 512
	add r9, 4
	sub r10, 1
	jne 21b
	mov rdi, rbx
	add rdi, 18688
	mov rsi, rbx
	add rsi, 7680
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 18816
	mov rsi, rbx
	add rsi, 8192
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 18944
	mov rsi, rbx
	add rsi, 8704
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 19072
	mov rsi, rbx
	add rsi, 9216
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17160
	mov rsi, rbx
	add rsi, 1056
	mov ecx, 4
23:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 23b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
24:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 24b
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	xor eax, eax
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
25:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 25b
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	xor eax, eax
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
26:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 26b
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	xor eax, eax
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
27:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 27b
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 1
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 10240
	mov r9d, 7936
	call {vg_mlkem16_sample_prf_avx512}
	and r15d, eax
	xor eax, eax
	mov QWORD PTR [rbx+16960], rax
	mov QWORD PTR [rbx+16968], rax
	mov QWORD PTR [rbx+16976], rax
	mov QWORD PTR [rbx+16984], rax
	mov QWORD PTR [rbx+16992], rax
	mov QWORD PTR [rbx+17000], rax
	mov QWORD PTR [rbx+17008], rax
	mov QWORD PTR [rbx+17016], rax
	mov QWORD PTR [rbx+17024], rax
	mov QWORD PTR [rbx+17032], rax
	mov QWORD PTR [rbx+17040], rax
	mov QWORD PTR [rbx+17048], rax
	mov QWORD PTR [rbx+17056], rax
	mov QWORD PTR [rbx+17064], rax
	mov QWORD PTR [rbx+17072], rax
	mov QWORD PTR [rbx+17080], rax
	mov QWORD PTR [rbx+17088], rax
	mov QWORD PTR [rbx+17096], rax
	mov QWORD PTR [rbx+17104], rax
	mov QWORD PTR [rbx+17112], rax
	mov QWORD PTR [rbx+17120], rax
	mov QWORD PTR [rbx+17128], rax
	mov QWORD PTR [rbx+17136], rax
	mov QWORD PTR [rbx+17144], rax
	mov QWORD PTR [rbx+17152], rax
	mov rdi, rbx
	add rdi, 17664
	mov rsi, rbx
	add rsi, 6656
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, rbx
	add rdi, 17792
	mov rsi, rbx
	add rsi, 7168
	call {vg_mlkem16_cbd2_avx512}
	mov rdi, r13
	add rdi, 0
	mov rsi, rbx
	add rsi, 18432
	mov rdx, rbx
	add rdx, 21504
	mov rcx, rbx
	add rcx, 6656
	mov r8, rbx
	add r8, 10240
	call {vg_mlkem768_kpke_keygen_ntt_avx512}
	test r15d, r15d
	jne 28f
	jmp 29f
28:
	mov rdi, r12
	add rdi, 0
	mov rsi, rbx
	add rsi, 2048
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 21504
	mov r8, rbx
	add r8, 10240
	call {vg_mlkem768_kpke_keygen_row_avx512}
29:
	mov rdi, rbx
	add rdi, 17160
	mov rsi, r12
	add rsi, 0
	mov ecx, 34
210:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 210b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
211:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 211b
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 1
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
212:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 212b
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 1
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
213:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 213b
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 1
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
214:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 214b
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 2
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 3584
	mov rdx, rbx
	add rdx, 10240
	call {vg_mlkem16_sample_hash2_avx512}
	and r15d, eax
	test r15d, r15d
	jne 215f
	jmp 216f
215:
	mov rdi, r12
	add rdi, 384
	mov rsi, rbx
	add rsi, 3584
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 22528
	mov r8, rbx
	add r8, 10240
	call {vg_mlkem768_kpke_keygen_row_avx512}
216:
	mov rdi, rbx
	add rdi, 17160
	mov rsi, r12
	add rsi, 272
	mov ecx, 51
217:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 217b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
218:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 218b
	xor eax, eax
	mov BYTE PTR [rbx+32], al
	mov eax, 2
	mov BYTE PTR [rbx+33], al
	mov rdi, rbx
	add rdi, 34
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
219:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 219b
	mov eax, 1
	mov BYTE PTR [rbx+66], al
	mov eax, 2
	mov BYTE PTR [rbx+67], al
	mov rdi, rbx
	add rdi, 68
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
220:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 220b
	mov eax, 2
	mov BYTE PTR [rbx+100], al
	mov eax, 2
	mov BYTE PTR [rbx+101], al
	mov rdi, rbx
	add rdi, 102
	mov rsi, rbx
	add rsi, 904
	mov ecx, 4
221:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 221b
	xor eax, eax
	mov BYTE PTR [rbx+134], al
	mov eax, 3
	mov BYTE PTR [rbx+135], al
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 10240
	call {vg_mlkem16_sample_hash_avx512}
	and r15d, eax
	test r15d, r15d
	jne 222f
	jmp 223f
222:
	mov rdi, r12
	add rdi, 768
	mov rsi, rbx
	add rsi, 5120
	mov rdx, rbx
	add rdx, 18432
	mov rcx, rbx
	add rcx, 23552
	mov r8, rbx
	add r8, 10240
	call {vg_mlkem768_kpke_keygen_row_avx512}
	mov rdi, r12
	add rdi, 1152
	mov rsi, rbx
	add rsi, 1024
	mov ecx, 4
224:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 224b
	mov rdi, r13
	add rdi, 1152
	mov rsi, r12
	add rsi, 0
	mov ecx, 148
225:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 225b
	mov rdi, rbx
	add rdi, 0
	mov rsi, rbx
	add rsi, 16960
	mov ecx, 25
226:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 226b
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r12
	add rcx, 680
	mov r8d, 504
	mov r9, rbx
	add r9, 200
	call {vg_keccak_absorb_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	mov edx, 96
	mov ecx, 6
	mov r8, rbx
	add r8, 200
	call {vg_keccak_pad_scratch_avx512}
	mov rdi, rbx
	add rdi, 0
	mov esi, 136
	xor edx, edx
	mov rcx, r13
	add rcx, 2336
	mov r8d, 32
	mov r9, rbx
	add r9, 200
	call {vg_keccak_squeeze_scratch_avx512}
	mov rdi, r13
	add rdi, 2368
	mov rsi, rbp
	add rsi, 32
	mov ecx, 4
227:
	mov rax, QWORD PTR [rsi]
	mov QWORD PTR [rdi], rax
	add rdi, 8
	add rsi, 8
	sub rcx, 1
	jne 227b
	mov rdi, r13
	add rdi, 2400
	mov rsi, rbx
	add rsi, 2048
	mov ecx, 144
228:
	vmovdqu ymm0, YMMWORD PTR [rsi]
	vmovdqu YMMWORD PTR [rdi], ymm0
	add rdi, 32
	add rsi, 32
	sub rcx, 1
	jne 228b
	mov eax, 1
	mov QWORD PTR [r13+7008], rax
223:
	mov eax, r15d
	mov r15, QWORD PTR [rbx+880]
	mov r14, QWORD PTR [rbx+872]
	mov r13, QWORD PTR [rbx+864]
	mov r12, QWORD PTR [rbx+856]
	mov rbp, QWORD PTR [rbx+848]
	mov rbx, QWORD PTR [rbx+840]
	ret
	.p2align 6
