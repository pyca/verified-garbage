// The functions of `src/internal/vg_mlkem16_sample_hash2_avx512.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_mlkem16_sample_hash2_avx512:
	.cfi_startproc
	.cfi_undefined rbx
	.cfi_undefined r12
	.cfi_undefined r13
	.cfi_undefined r14
	.cfi_undefined r15
	mov QWORD PTR [rdx+4384], rbx
	mov QWORD PTR [rdx+4392], r15
	mov QWORD PTR [rdx+4400], r12
	mov QWORD PTR [rdx+4408], r13
	mov QWORD PTR [rdx+4416], r14
	mov rbx, rdx
	mov r12, rdi
	mov r13, rsi
	mov r14d, 1
	vpxor ymm0, ymm0, ymm0
	vmovdqu YMMWORD PTR [rbx], ymm0
	vmovdqu YMMWORD PTR [rbx+32], ymm0
	vmovdqu YMMWORD PTR [rbx+64], ymm0
	vmovdqu YMMWORD PTR [rbx+96], ymm0
	vmovdqu YMMWORD PTR [rbx+128], ymm0
	vmovdqu YMMWORD PTR [rbx+160], ymm0
	vmovdqu YMMWORD PTR [rbx+192], ymm0
	vmovdqu YMMWORD PTR [rbx+224], ymm0
	vmovdqu YMMWORD PTR [rbx+256], ymm0
	vmovdqu YMMWORD PTR [rbx+288], ymm0
	vmovdqu YMMWORD PTR [rbx+320], ymm0
	vmovdqu YMMWORD PTR [rbx+352], ymm0
	vmovdqu YMMWORD PTR [rbx+384], ymm0
	vmovdqu YMMWORD PTR [rbx+416], ymm0
	vmovdqu YMMWORD PTR [rbx+448], ymm0
	vmovdqu YMMWORD PTR [rbx+480], ymm0
	vmovdqu YMMWORD PTR [rbx+512], ymm0
	vmovdqu YMMWORD PTR [rbx+544], ymm0
	vmovdqu YMMWORD PTR [rbx+576], ymm0
	vmovdqu YMMWORD PTR [rbx+608], ymm0
	vmovdqu YMMWORD PTR [rbx+640], ymm0
	vmovdqu YMMWORD PTR [rbx+672], ymm0
	vmovdqu YMMWORD PTR [rbx+704], ymm0
	vmovdqu YMMWORD PTR [rbx+736], ymm0
	vmovdqu YMMWORD PTR [rbx+768], ymm0
	mov rax, QWORD PTR [r12]
	mov QWORD PTR [rbx], rax
	mov rax, QWORD PTR [r12+8]
	mov QWORD PTR [rbx+32], rax
	mov rax, QWORD PTR [r12+16]
	mov QWORD PTR [rbx+64], rax
	mov rax, QWORD PTR [r12+24]
	mov QWORD PTR [rbx+96], rax
	movzx eax, BYTE PTR [r12+32]
	mov BYTE PTR [rbx+128], al
	movzx eax, BYTE PTR [r12+33]
	mov BYTE PTR [rbx+129], al
	mov rax, QWORD PTR [r12+34]
	mov QWORD PTR [rbx+8], rax
	mov rax, QWORD PTR [r12+42]
	mov QWORD PTR [rbx+40], rax
	mov rax, QWORD PTR [r12+50]
	mov QWORD PTR [rbx+72], rax
	mov rax, QWORD PTR [r12+58]
	mov QWORD PTR [rbx+104], rax
	movzx eax, BYTE PTR [r12+66]
	mov BYTE PTR [rbx+136], al
	movzx eax, BYTE PTR [r12+67]
	mov BYTE PTR [rbx+137], al
	mov rax, QWORD PTR [r12+68]
	mov QWORD PTR [rbx+16], rax
	mov rax, QWORD PTR [r12+76]
	mov QWORD PTR [rbx+48], rax
	mov rax, QWORD PTR [r12+84]
	mov QWORD PTR [rbx+80], rax
	mov rax, QWORD PTR [r12+92]
	mov QWORD PTR [rbx+112], rax
	movzx eax, BYTE PTR [r12+100]
	mov BYTE PTR [rbx+144], al
	movzx eax, BYTE PTR [r12+101]
	mov BYTE PTR [rbx+145], al
	mov rax, QWORD PTR [r12+102]
	mov QWORD PTR [rbx+24], rax
	mov rax, QWORD PTR [r12+110]
	mov QWORD PTR [rbx+56], rax
	mov rax, QWORD PTR [r12+118]
	mov QWORD PTR [rbx+88], rax
	mov rax, QWORD PTR [r12+126]
	mov QWORD PTR [rbx+120], rax
	movzx eax, BYTE PTR [r12+134]
	mov BYTE PTR [rbx+152], al
	movzx eax, BYTE PTR [r12+135]
	mov BYTE PTR [rbx+153], al
	mov eax, 31
	mov BYTE PTR [rbx+130], al
	mov BYTE PTR [rbx+138], al
	mov BYTE PTR [rbx+146], al
	mov BYTE PTR [rbx+154], al
	mov eax, 128
	mov BYTE PTR [rbx+647], al
	mov BYTE PTR [rbx+655], al
	mov BYTE PTR [rbx+663], al
	mov BYTE PTR [rbx+671], al
	vmovdqu64 ymm10, YMMWORD PTR [rbx]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6720]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm0, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+32]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6728]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm1, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+64]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6736]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm16, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+96]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6744]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm17, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+128]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6752]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm18, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+160]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6760]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm19, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+192]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6768]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm20, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+224]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6776]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm2, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+256]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6784]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm3, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+288]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6792]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm21, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+320]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6800]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm5, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+352]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6808]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm22, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+384]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6816]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm23, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+416]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6824]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm24, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+448]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6832]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm4, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+480]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6840]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm25, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+512]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6848]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm6, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+544]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6856]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm7, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+576]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6864]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm26, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+608]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6872]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm27, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+640]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6880]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm28, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+672]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6888]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm29, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+704]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6896]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm30, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+736]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6904]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm8, ymm10
	vmovdqu64 ymm10, YMMWORD PTR [rbx+768]
	vpermq ymm10, ymm10, 147
	vmovq xmm11, QWORD PTR [rbx+6912]
	vpblendd ymm10, ymm10, ymm11, 3
	vmovdqa64 ymm9, ymm10
	mov r8, rbx
	add r8, 6920
	mov r15, rbx
	add r15, 2368
	mov r10d, 2
20:
	vmovq xmm10, QWORD PTR [r8]
	vpxorq ymm0, ymm0, ymm10
	vmovq xmm10, QWORD PTR [r8+8]
	vpxorq ymm1, ymm1, ymm10
	vmovq xmm10, QWORD PTR [r8+16]
	vpxorq ymm16, ymm16, ymm10
	vmovq xmm10, QWORD PTR [r8+24]
	vpxorq ymm17, ymm17, ymm10
	vmovq xmm10, QWORD PTR [r8+32]
	vpxorq ymm18, ymm18, ymm10
	vmovq xmm10, QWORD PTR [r8+40]
	vpxorq ymm19, ymm19, ymm10
	vmovq xmm10, QWORD PTR [r8+48]
	vpxorq ymm20, ymm20, ymm10
	vmovq xmm10, QWORD PTR [r8+56]
	vpxorq ymm2, ymm2, ymm10
	vmovq xmm10, QWORD PTR [r8+64]
	vpxorq ymm3, ymm3, ymm10
	vmovq xmm10, QWORD PTR [r8+72]
	vpxorq ymm21, ymm21, ymm10
	vmovq xmm10, QWORD PTR [r8+80]
	vpxorq ymm5, ymm5, ymm10
	vmovq xmm10, QWORD PTR [r8+88]
	vpxorq ymm22, ymm22, ymm10
	vmovq xmm10, QWORD PTR [r8+96]
	vpxorq ymm23, ymm23, ymm10
	vmovq xmm10, QWORD PTR [r8+104]
	vpxorq ymm24, ymm24, ymm10
	vmovq xmm10, QWORD PTR [r8+112]
	vpxorq ymm4, ymm4, ymm10
	vmovq xmm10, QWORD PTR [r8+120]
	vpxorq ymm25, ymm25, ymm10
	vmovq xmm10, QWORD PTR [r8+128]
	vpxorq ymm6, ymm6, ymm10
	add r8, 136
	call {vg_mlkem16_squeeze3_avx512}
	add r15, 168
	sub r10, 1
	jne 20b
	vmovdqa64 ymm10, ymm0
	vmovq QWORD PTR [rbx+6720], xmm10
	vmovdqa64 ymm10, ymm1
	vmovq QWORD PTR [rbx+6728], xmm10
	vmovdqa64 ymm10, ymm16
	vmovq QWORD PTR [rbx+6736], xmm10
	vmovdqa64 ymm10, ymm17
	vmovq QWORD PTR [rbx+6744], xmm10
	vmovdqa64 ymm10, ymm18
	vmovq QWORD PTR [rbx+6752], xmm10
	vmovdqa64 ymm10, ymm19
	vmovq QWORD PTR [rbx+6760], xmm10
	vmovdqa64 ymm10, ymm20
	vmovq QWORD PTR [rbx+6768], xmm10
	vmovdqa64 ymm10, ymm2
	vmovq QWORD PTR [rbx+6776], xmm10
	vmovdqa64 ymm10, ymm3
	vmovq QWORD PTR [rbx+6784], xmm10
	vmovdqa64 ymm10, ymm21
	vmovq QWORD PTR [rbx+6792], xmm10
	vmovdqa64 ymm10, ymm5
	vmovq QWORD PTR [rbx+6800], xmm10
	vmovdqa64 ymm10, ymm22
	vmovq QWORD PTR [rbx+6808], xmm10
	vmovdqa64 ymm10, ymm23
	vmovq QWORD PTR [rbx+6816], xmm10
	vmovdqa64 ymm10, ymm24
	vmovq QWORD PTR [rbx+6824], xmm10
	vmovdqa64 ymm10, ymm4
	vmovq QWORD PTR [rbx+6832], xmm10
	vmovdqa64 ymm10, ymm25
	vmovq QWORD PTR [rbx+6840], xmm10
	vmovdqa64 ymm10, ymm6
	vmovq QWORD PTR [rbx+6848], xmm10
	vmovdqa64 ymm10, ymm7
	vmovq QWORD PTR [rbx+6856], xmm10
	vmovdqa64 ymm10, ymm26
	vmovq QWORD PTR [rbx+6864], xmm10
	vmovdqa64 ymm10, ymm27
	vmovq QWORD PTR [rbx+6872], xmm10
	vmovdqa64 ymm10, ymm28
	vmovq QWORD PTR [rbx+6880], xmm10
	vmovdqa64 ymm10, ymm29
	vmovq QWORD PTR [rbx+6888], xmm10
	vmovdqa64 ymm10, ymm30
	vmovq QWORD PTR [rbx+6896], xmm10
	vmovdqa64 ymm10, ymm8
	vmovq QWORD PTR [rbx+6904], xmm10
	vmovdqa64 ymm10, ymm9
	vmovq QWORD PTR [rbx+6912], xmm10
	mov r15, rbx
	add r15, 2704
	mov r10d, 1
21:
	call {vg_mlkem16_squeeze3_avx512}
	add r15, 168
	sub r10, 1
	jne 21b
	vpermq ymm10, ymm0, 57
	vmovdqu64 YMMWORD PTR [rbx], ymm10
	vpermq ymm10, ymm1, 57
	vmovdqu64 YMMWORD PTR [rbx+32], ymm10
	vpermq ymm10, ymm16, 57
	vmovdqu64 YMMWORD PTR [rbx+64], ymm10
	vpermq ymm10, ymm17, 57
	vmovdqu64 YMMWORD PTR [rbx+96], ymm10
	vpermq ymm10, ymm18, 57
	vmovdqu64 YMMWORD PTR [rbx+128], ymm10
	vpermq ymm10, ymm19, 57
	vmovdqu64 YMMWORD PTR [rbx+160], ymm10
	vpermq ymm10, ymm20, 57
	vmovdqu64 YMMWORD PTR [rbx+192], ymm10
	vpermq ymm10, ymm2, 57
	vmovdqu64 YMMWORD PTR [rbx+224], ymm10
	vpermq ymm10, ymm3, 57
	vmovdqu64 YMMWORD PTR [rbx+256], ymm10
	vpermq ymm10, ymm21, 57
	vmovdqu64 YMMWORD PTR [rbx+288], ymm10
	vpermq ymm10, ymm5, 57
	vmovdqu64 YMMWORD PTR [rbx+320], ymm10
	vpermq ymm10, ymm22, 57
	vmovdqu64 YMMWORD PTR [rbx+352], ymm10
	vpermq ymm10, ymm23, 57
	vmovdqu64 YMMWORD PTR [rbx+384], ymm10
	vpermq ymm10, ymm24, 57
	vmovdqu64 YMMWORD PTR [rbx+416], ymm10
	vpermq ymm10, ymm4, 57
	vmovdqu64 YMMWORD PTR [rbx+448], ymm10
	vpermq ymm10, ymm25, 57
	vmovdqu64 YMMWORD PTR [rbx+480], ymm10
	vpermq ymm10, ymm6, 57
	vmovdqu64 YMMWORD PTR [rbx+512], ymm10
	vpermq ymm10, ymm7, 57
	vmovdqu64 YMMWORD PTR [rbx+544], ymm10
	vpermq ymm10, ymm26, 57
	vmovdqu64 YMMWORD PTR [rbx+576], ymm10
	vpermq ymm10, ymm27, 57
	vmovdqu64 YMMWORD PTR [rbx+608], ymm10
	vpermq ymm10, ymm28, 57
	vmovdqu64 YMMWORD PTR [rbx+640], ymm10
	vpermq ymm10, ymm29, 57
	vmovdqu64 YMMWORD PTR [rbx+672], ymm10
	vpermq ymm10, ymm30, 57
	vmovdqu64 YMMWORD PTR [rbx+704], ymm10
	vpermq ymm10, ymm8, 57
	vmovdqu64 YMMWORD PTR [rbx+736], ymm10
	vpermq ymm10, ymm9, 57
	vmovdqu64 YMMWORD PTR [rbx+768], ymm10
	call {vg_mlkem16_sample_tail_avx512}
	ret
	.cfi_endproc
	.p2align 6
