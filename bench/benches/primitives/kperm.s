.text
.p2align 6
.globl th8
th8:

  leaq Lrc_keccak_avx512+192(%rip), %rax
  movq $-192, %r10
  .p2align 5
Lth8_round:
  vmovdqa64 %zmm3, %zmm29
  vmovdqa64 %zmm0, %zmm30
  vmovdqa64 %zmm1, %zmm28
  vpternlogq $150, %zmm10, %zmm5, %zmm30
  vpternlogq $150, %zmm20, %zmm15, %zmm30
  vpternlogq $150, %zmm11, %zmm6, %zmm28
  vmovdqa64 %zmm4, %zmm27
  vpternlogq $150, %zmm14, %zmm9, %zmm27
  vpternlogq $150, %zmm13, %zmm8, %zmm29
  vpternlogq $150, %zmm23, %zmm18, %zmm29
  vmovdqa64 %zmm2, %zmm26
  vpternlogq $150, %zmm24, %zmm19, %zmm27
  vpternlogq $150, %zmm12, %zmm7, %zmm26
  vpternlogq $150, %zmm22, %zmm17, %zmm26
  vprolq $1, %zmm26, %zmm25
  vpternlogq $150, %zmm25, %zmm30, %zmm6
  vpternlogq $150, %zmm25, %zmm30, %zmm1
  vpternlogq $150, %zmm21, %zmm16, %zmm28
  vpternlogq $150, %zmm25, %zmm30, %zmm21
  vpternlogq $150, %zmm25, %zmm30, %zmm11
  vpternlogq $150, %zmm25, %zmm30, %zmm16
  vprolq $1, %zmm30, %zmm25
  vprolq $1, %zmm27, %zmm30
  vpternlogq $150, %zmm30, %zmm26, %zmm8
  vpternlogq $150, %zmm30, %zmm26, %zmm18
  vpternlogq $150, %zmm25, %zmm29, %zmm9
  vpternlogq $150, %zmm25, %zmm29, %zmm14
  vpternlogq $150, %zmm25, %zmm29, %zmm24
  vpternlogq $150, %zmm25, %zmm29, %zmm19
  vpternlogq $150, %zmm25, %zmm29, %zmm4
  vprolq $1, %zmm29, %zmm25
  vpternlogq $150, %zmm30, %zmm26, %zmm23
  vpternlogq $150, %zmm25, %zmm28, %zmm7
  vprolq $1, %zmm28, %zmm29
  vpternlogq $150, %zmm29, %zmm27, %zmm20
  vpternlogq $150, %zmm30, %zmm26, %zmm3
  vpternlogq $150, %zmm25, %zmm28, %zmm17
  vpternlogq $150, %zmm30, %zmm26, %zmm13
  vpternlogq $150, %zmm29, %zmm27, %zmm0
  vprolq $44, %zmm6, %zmm30
  vpternlogq $150, %zmm25, %zmm28, %zmm2
  vpternlogq $150, %zmm25, %zmm28, %zmm12
  vprolq $21, %zmm18, %zmm6
  vprolq $14, %zmm24, %zmm18
  vprolq $43, %zmm12, %zmm24
  vmovdqa64 %zmm30, %zmm12
  vpternlogq $150, %zmm25, %zmm28, %zmm22
  vprolq $45, %zmm16, %zmm25
  vprolq $28, %zmm3, %zmm16
  vprolq $20, %zmm9, %zmm3
  vprolq $61, %zmm22, %zmm9
  vpternlogq $150, %zmm29, %zmm27, %zmm10
  vprolq $3, %zmm10, %zmm10
  vprolq $1, %zmm1, %zmm28
  vprolq $25, %zmm13, %zmm1
  vpshufb Lkeccak_avx512_bytes1(%rip), %zmm19, %zmm13
  vpternlogq $150, %zmm29, %zmm27, %zmm15
  vprolq $41, %zmm15, %zmm15
  vprolq $6, %zmm7, %zmm19
  vpternlogq $150, %zmm29, %zmm27, %zmm5
  vprolq $10, %zmm11, %zmm29
  vmovdqa64 %zmm24, %zmm26
  vpternlogq $210, %zmm6, %zmm24, %zmm12
  vpshufb Lkeccak_avx512_bytes7(%rip), %zmm23, %zmm11
  vprolq $27, %zmm4, %zmm23
  vpternlogq $210, %zmm18, %zmm6, %zmm24
  vpternlogq $210, %zmm0, %zmm18, %zmm6
  vmovdqa64 %zmm28, %zmm7
  vpternlogq $210, %zmm1, %zmm19, %zmm7
  vmovdqa64 %zmm9, %zmm27
  vpternlogq $210, %zmm30, %zmm0, %zmm18
  vpternlogq $210, %zmm26, %zmm30, %zmm0
  vpxorq (%rax,%r10,1){1to8}, %zmm0, %zmm0
  vmovdqa64 %zmm25, %zmm22
  vprolq $18, %zmm20, %zmm20
  vprolq $2, %zmm21, %zmm30
  vprolq $15, %zmm17, %zmm4
  vpternlogq $210, %zmm16, %zmm9, %zmm22
  vpternlogq $210, %zmm3, %zmm16, %zmm9
  vprolq $55, %zmm8, %zmm21
  vpternlogq $210, %zmm10, %zmm3, %zmm16
  vmovdqa64 %zmm19, %zmm17
  vprolq $36, %zmm5, %zmm5
  vprolq $39, %zmm14, %zmm8
  vprolq $62, %zmm2, %zmm14
  vpternlogq $210, %zmm13, %zmm1, %zmm19
  vpternlogq $210, %zmm20, %zmm13, %zmm1
  vpternlogq $210, %zmm25, %zmm10, %zmm3
  vmovdqa64 %zmm4, %zmm26
  vpternlogq $210, %zmm28, %zmm20, %zmm13
  vpternlogq $210, %zmm17, %zmm28, %zmm20
  vmovdqa64 %zmm12, %zmm28
  vmovdqa64 %zmm30, %zmm2
  vpternlogq $210, %zmm27, %zmm25, %zmm10
  vmovdqa64 %zmm0, %zmm25
  vpternlogq $150, %zmm7, %zmm16, %zmm25
  vmovdqa64 %zmm29, %zmm17
  vpternlogq $150, %zmm19, %zmm3, %zmm28
  vmovdqa64 %zmm14, %zmm27
  vpternlogq $210, %zmm11, %zmm4, %zmm17
  vpternlogq $210, %zmm23, %zmm11, %zmm4
  vpternlogq $210, %zmm5, %zmm23, %zmm11
  vpternlogq $210, %zmm29, %zmm5, %zmm23
  vpternlogq $210, %zmm26, %zmm29, %zmm5
  vmovdqa64 %zmm6, %zmm29
  vpternlogq $210, %zmm21, %zmm14, %zmm2
  vpternlogq $210, %zmm8, %zmm21, %zmm14
  vpternlogq $210, %zmm15, %zmm8, %zmm21
  vpternlogq $210, %zmm30, %zmm15, %zmm8
  vpternlogq $150, %zmm14, %zmm23, %zmm25
  vpternlogq $150, %zmm13, %zmm22, %zmm29
  vpternlogq $210, %zmm27, %zmm30, %zmm15
  vpternlogq $150, %zmm21, %zmm5, %zmm28
  vmovdqa64 %zmm18, %zmm27
  vmovdqa64 %zmm24, %zmm26
  vpternlogq $150, %zmm20, %zmm9, %zmm27
  vpternlogq $150, %zmm1, %zmm10, %zmm26
  vpternlogq $150, %zmm8, %zmm17, %zmm26
  vprolq $1, %zmm26, %zmm30
  vpternlogq $150, %zmm2, %zmm11, %zmm27
  vpternlogq $150, %zmm15, %zmm4, %zmm29
  vpternlogq $150, %zmm30, %zmm25, %zmm3
  vpternlogq $150, %zmm30, %zmm25, %zmm19
  vpternlogq $150, %zmm30, %zmm25, %zmm5
  vpternlogq $150, %zmm30, %zmm25, %zmm12
  vpternlogq $150, %zmm30, %zmm25, %zmm21
  vprolq $1, %zmm27, %zmm30
  vpternlogq $150, %zmm30, %zmm26, %zmm13
  vpternlogq $150, %zmm30, %zmm26, %zmm4
  vpternlogq $150, %zmm30, %zmm26, %zmm6
  vpternlogq $150, %zmm30, %zmm26, %zmm15
  vpternlogq $150, %zmm30, %zmm26, %zmm22
  vprolq $1, %zmm29, %zmm30
  vprolq $1, %zmm28, %zmm26
  vpternlogq $150, %zmm30, %zmm28, %zmm8
  vpternlogq $150, %zmm26, %zmm27, %zmm16
  vpternlogq $150, %zmm26, %zmm27, %zmm0
  vpternlogq $150, %zmm26, %zmm27, %zmm14
  vpternlogq $150, %zmm26, %zmm27, %zmm7
  vpternlogq $150, %zmm26, %zmm27, %zmm23
  vprolq $1, %zmm25, %zmm27
  vprolq $45, %zmm5, %zmm25
  vpternlogq $150, %zmm27, %zmm29, %zmm9
  vprolq $44, %zmm3, %zmm26
  vprolq $28, %zmm6, %zmm5
  vprolq $20, %zmm9, %zmm6
  vprolq $3, %zmm7, %zmm7
  vpternlogq $150, %zmm27, %zmm29, %zmm2
  vprolq $61, %zmm8, %zmm9
  vpternlogq $150, %zmm27, %zmm29, %zmm11
  vmovdqa64 %zmm25, %zmm8
  vpternlogq $210, %zmm5, %zmm9, %zmm8
  vpternlogq $150, %zmm27, %zmm29, %zmm18
  vpternlogq $150, %zmm30, %zmm28, %zmm17
  vprolq $21, %zmm4, %zmm3
  vprolq $14, %zmm2, %zmm4
  vprolq $18, %zmm14, %zmm14
  vpternlogq $150, %zmm30, %zmm28, %zmm1
  vpternlogq $150, %zmm30, %zmm28, %zmm10
  vprolq $43, %zmm1, %zmm2
  vpternlogq $150, %zmm27, %zmm29, %zmm20
  vprolq $10, %zmm19, %zmm29
  vprolq $36, %zmm16, %zmm16
  vpternlogq $150, %zmm30, %zmm28, %zmm24
  vprolq $1, %zmm12, %zmm28
  vmovdqa64 %zmm26, %zmm1
  vprolq $25, %zmm13, %zmm12
  vprolq $41, %zmm23, %zmm23
  vpternlogq $210, %zmm3, %zmm2, %zmm1
  vpshufb Lkeccak_avx512_bytes1(%rip), %zmm11, %zmm13
  vprolq $6, %zmm10, %zmm11
  vprolq $2, %zmm21, %zmm27
  vprolq $55, %zmm22, %zmm21
  vmovdqa64 %zmm9, %zmm30
  vprolq $39, %zmm20, %zmm22
  vprolq $62, %zmm24, %zmm20
  vmovdqa64 %zmm27, %zmm24
  vpternlogq $210, %zmm6, %zmm5, %zmm9
  vpternlogq $210, %zmm7, %zmm6, %zmm5
  vmovdqa64 %zmm2, %zmm10
  vpternlogq $210, %zmm4, %zmm3, %zmm2
  vpternlogq $210, %zmm0, %zmm4, %zmm3
  vpternlogq $210, %zmm26, %zmm0, %zmm4
  vpternlogq $210, %zmm21, %zmm20, %zmm24
  vpternlogq $210, %zmm10, %zmm26, %zmm0
  vpternlogq $210, %zmm25, %zmm7, %zmm6
  vmovdqa64 %zmm28, %zmm10
  vpternlogq $210, %zmm12, %zmm11, %zmm10
  vpternlogq $210, %zmm30, %zmm25, %zmm7
  vmovdqa64 %zmm11, %zmm25
  vpshufb Lkeccak_avx512_bytes7(%rip), %zmm15, %zmm19
  vprolq $27, %zmm18, %zmm15
  vprolq $15, %zmm17, %zmm18
  vmovdqa64 %zmm29, %zmm17
  vpternlogq $210, %zmm19, %zmm18, %zmm17
  vpternlogq $210, %zmm13, %zmm12, %zmm11
  vpternlogq $210, %zmm14, %zmm13, %zmm12
  vpternlogq $210, %zmm28, %zmm14, %zmm13
  vmovdqa64 %zmm18, %zmm30
  vmovdqa64 %zmm20, %zmm26
  vpternlogq $210, %zmm15, %zmm19, %zmm18
  vpternlogq $210, %zmm16, %zmm15, %zmm19
  vpternlogq $210, %zmm25, %zmm28, %zmm14
  vpternlogq $210, %zmm22, %zmm21, %zmm20
  vpternlogq $210, %zmm29, %zmm16, %zmm15
  vpxorq 8(%rax,%r10,1){1to8}, %zmm0, %zmm0
  vpternlogq $210, %zmm30, %zmm29, %zmm16
  vpternlogq $210, %zmm23, %zmm22, %zmm21
  vpternlogq $210, %zmm27, %zmm23, %zmm22
  vpternlogq $210, %zmm26, %zmm27, %zmm23
  addq $16, %r10
  jne Lth8_round
  retq

.p2align 6
.globl zn8
zn8:

  leaq Lkeccak_zen_late+384(%rip), %rax
  movq $-384, %r10
  .p2align 5
Lzn8_round:
  vpxorq %zmm5, %zmm0, %zmm28
  vpxorq %zmm7, %zmm2, %zmm27
  vpxorq %zmm9, %zmm4, %zmm26
  vpxorq %zmm14, %zmm26, %zmm26
  vpxorq %zmm12, %zmm27, %zmm27
  vpternlogq $150, %zmm24, %zmm19, %zmm26
  vpxorq %zmm6, %zmm1, %zmm25
  vprolq $1, %zmm26, %zmm31
  vpxorq %zmm11, %zmm25, %zmm25
  vpxorq %zmm8, %zmm3, %zmm30
  vpxorq %zmm13, %zmm30, %zmm29
  vpternlogq $150, %zmm21, %zmm16, %zmm25
  vprolq $1, %zmm25, %zmm30
  vpxorq %zmm26, %zmm30, %zmm30
  vpxorq %zmm10, %zmm28, %zmm28
  vpternlogq $150, (%rax,%r10,1){1to8}, %zmm30, %zmm0
  vpternlogq $150, %zmm22, %zmm17, %zmm27
  vpxorq %zmm27, %zmm31, %zmm26
  vprolq $1, %zmm27, %zmm27
  vpternlogq $150, %zmm20, %zmm15, %zmm28
  vpternlogq $150, (%rax,%r10,1){1to8}, %zmm28, %zmm27
  vprolq $1, %zmm28, %zmm28
  vpternlogq $150, %zmm23, %zmm18, %zmm29
  vpternlogq $150, 8(%rax,%r10,1){1to8}, %zmm29, %zmm28
  vpxorq %zmm27, %zmm6, %zmm6
  vprolq $1, %zmm29, %zmm29
  vpxorq %zmm25, %zmm29, %zmm29
  vpxorq %zmm28, %zmm24, %zmm24
  vprolq $44, %zmm6, %zmm25
  vpxorq %zmm28, %zmm19, %zmm19
  vpxorq %zmm26, %zmm18, %zmm31
  vprolq $14, %zmm24, %zmm18
  vpxorq %zmm29, %zmm12, %zmm24
  vmovdqa64 %zmm25, %zmm12
  vprolq $43, %zmm24, %zmm24
  vpxorq %zmm28, %zmm4, %zmm4
  vprolq $21, %zmm31, %zmm6
  vpternlogq $210, %zmm6, %zmm24, %zmm12
  vpxorq %zmm28, %zmm14, %zmm14
  vpxorq %zmm28, %zmm9, %zmm28
  vpxorq %zmm30, %zmm10, %zmm31
  vpxorq %zmm29, %zmm22, %zmm9
  vprolq $3, %zmm31, %zmm10
  vpxorq %zmm30, %zmm20, %zmm20
  vpxorq %zmm26, %zmm3, %zmm31
  vprolq $20, %zmm28, %zmm3
  vmovdqa64 %zmm24, %zmm22
  vprolq $18, %zmm20, %zmm20
  vpxorq %zmm27, %zmm16, %zmm28
  vprolq $28, %zmm31, %zmm16
  vpxorq %zmm26, %zmm23, %zmm31
  vpxorq %zmm27, %zmm1, %zmm1
  vpternlogq $210, %zmm18, %zmm6, %zmm24
  vpternlogq $210, %zmm0, %zmm18, %zmm6
  vprolq $61, %zmm9, %zmm9
  vpternlogq $210, %zmm25, %zmm0, %zmm18
  vpternlogq $210, %zmm22, %zmm25, %zmm0
  vprolq $45, %zmm28, %zmm25
  vprolq $1, %zmm1, %zmm28
  vpxorq %zmm29, %zmm7, %zmm7
  vmovdqa64 %zmm25, %zmm22
  vpxorq %zmm30, %zmm15, %zmm15
  vprolq $41, %zmm15, %zmm15
  vpxorq %zmm26, %zmm13, %zmm1
  vpshufb Lkeccak_zen_bytes1(%rip), %zmm19, %zmm13
  vpternlogq $210, %zmm16, %zmm9, %zmm22
  vprolq $25, %zmm1, %zmm1
  vpxorq %zmm29, %zmm17, %zmm17
  vprolq $6, %zmm7, %zmm19
  vprolq $27, %zmm4, %zmm23
  vprolq $15, %zmm17, %zmm4
  vpxorq %zmm26, %zmm8, %zmm8
  vmovdqa64 %zmm9, %zmm7
  vpxorq %zmm27, %zmm11, %zmm11
  vprolq $10, %zmm11, %zmm26
  vpternlogq $210, %zmm3, %zmm16, %zmm9
  vpternlogq $210, %zmm10, %zmm3, %zmm16
  vpternlogq $210, %zmm25, %zmm10, %zmm3
  vpternlogq $210, %zmm7, %zmm25, %zmm10
  vmovdqa64 %zmm26, %zmm17
  vpxorq %zmm30, %zmm5, %zmm5
  vprolq $36, %zmm5, %zmm5
  vpshufb Lkeccak_zen_bytes7(%rip), %zmm31, %zmm11
  vmovdqa64 %zmm19, %zmm31
  vpxorq %zmm27, %zmm21, %zmm27
  vprolq $55, %zmm8, %zmm21
  vmovdqa64 %zmm28, %zmm7
  vpxorq %zmm29, %zmm2, %zmm2
  vpternlogq $210, %zmm1, %zmm19, %zmm7
  vpternlogq $210, %zmm13, %zmm1, %zmm19
  vpternlogq $210, %zmm20, %zmm13, %zmm1
  vpternlogq $210, %zmm28, %zmm20, %zmm13
  vprolq $39, %zmm14, %zmm8
  vprolq $62, %zmm2, %zmm14
  vpternlogq $210, %zmm11, %zmm4, %zmm17
  vpternlogq $210, %zmm31, %zmm28, %zmm20
  vmovdqa64 %zmm4, %zmm28
  vpternlogq $210, %zmm23, %zmm11, %zmm4
  vpternlogq $210, %zmm5, %zmm23, %zmm11
  vpternlogq $210, %zmm26, %zmm5, %zmm23
  vpternlogq $210, %zmm28, %zmm26, %zmm5
  vprolq $2, %zmm27, %zmm30
  vmovdqa64 %zmm30, %zmm2
  vpxorq %zmm9, %zmm18, %zmm27
  vpternlogq $210, %zmm21, %zmm14, %zmm2
  vmovdqa64 %zmm14, %zmm26
  vpternlogq $210, %zmm8, %zmm21, %zmm14
  vpternlogq $210, %zmm15, %zmm8, %zmm21
  vpxorq %zmm3, %zmm12, %zmm31
  vpternlogq $210, %zmm30, %zmm15, %zmm8
  vpxorq %zmm16, %zmm0, %zmm28
  vpxorq %zmm19, %zmm31, %zmm25
  vpternlogq $150, %zmm21, %zmm5, %zmm25
  vprolq $1, %zmm25, %zmm29
  vpternlogq $210, %zmm26, %zmm30, %zmm15
  vpxorq %zmm20, %zmm27, %zmm31
  vpxorq %zmm10, %zmm24, %zmm26
  vpternlogq $150, %zmm2, %zmm11, %zmm31
  vpxorq %zmm31, %zmm29, %zmm30
  vpxorq %zmm1, %zmm26, %zmm29
  vpternlogq $150, %zmm8, %zmm17, %zmm29
  vprolq $1, %zmm29, %zmm27
  vprolq $1, %zmm31, %zmm26
  vpxorq %zmm22, %zmm6, %zmm31
  vpxorq %zmm29, %zmm26, %zmm26
  vpxorq %zmm13, %zmm31, %zmm29
  vpxorq %zmm7, %zmm28, %zmm31
  vpternlogq $150, %zmm15, %zmm4, %zmm29
  vpternlogq $150, %zmm14, %zmm23, %zmm31
  vprolq $1, %zmm31, %zmm28
  vpternlogq $150, 16(%rax,%r10,1){1to8}, %zmm31, %zmm27
  vprolq $1, %zmm29, %zmm31
  vpternlogq $150, 24(%rax,%r10,1){1to8}, %zmm29, %zmm28
  vpxorq %zmm25, %zmm31, %zmm29
  vpxorq %zmm27, %zmm3, %zmm25
  vpxorq %zmm29, %zmm1, %zmm31
  vpternlogq $150, 16(%rax,%r10,1){1to8}, %zmm30, %zmm0
  vpxorq %zmm26, %zmm4, %zmm3
  vpxorq %zmm28, %zmm2, %zmm4
  vprolq $43, %zmm31, %zmm2
  vprolq $21, %zmm3, %zmm3
  vprolq $44, %zmm25, %zmm25
  vmovdqa64 %zmm25, %zmm1
  vpternlogq $210, %zmm3, %zmm2, %zmm1
  vprolq $14, %zmm4, %zmm4
  vmovdqa64 %zmm2, %zmm31
  vpxorq %zmm30, %zmm14, %zmm14
  vpxorq %zmm30, %zmm7, %zmm7
  vpternlogq $210, %zmm4, %zmm3, %zmm2
  vpternlogq $210, %zmm0, %zmm4, %zmm3
  vpternlogq $210, %zmm25, %zmm0, %zmm4
  vpxorq %zmm26, %zmm6, %zmm6
  vpternlogq $210, %zmm31, %zmm25, %zmm0
  vpxorq %zmm27, %zmm5, %zmm25
  vprolq $28, %zmm6, %zmm5
  vprolq $45, %zmm25, %zmm31
  vpxorq %zmm28, %zmm9, %zmm6
  vprolq $20, %zmm6, %zmm6
  vpxorq %zmm29, %zmm8, %zmm9
  vprolq $61, %zmm9, %zmm9
  vpxorq %zmm27, %zmm12, %zmm8
  vprolq $3, %zmm7, %zmm7
  vpxorq %zmm29, %zmm17, %zmm17
  vpxorq %zmm30, %zmm16, %zmm16
  vpxorq %zmm26, %zmm13, %zmm12
  vpxorq %zmm28, %zmm11, %zmm13
  vpxorq %zmm29, %zmm10, %zmm25
  vprolq $6, %zmm25, %zmm11
  vpxorq %zmm26, %zmm15, %zmm10
  vprolq $25, %zmm12, %zmm12
  vmovdqa64 %zmm9, %zmm25
  vpxorq %zmm30, %zmm23, %zmm30
  vprolq $1, %zmm8, %zmm23
  vpxorq %zmm27, %zmm19, %zmm19
  vpxorq %zmm27, %zmm21, %zmm21
  vmovdqa64 %zmm31, %zmm8
  vpshufb Lkeccak_zen_bytes1(%rip), %zmm13, %zmm13
  vprolq $18, %zmm14, %zmm14
  vpternlogq $210, %zmm5, %zmm9, %zmm8
  vpternlogq $210, %zmm6, %zmm5, %zmm9
  vpternlogq $210, %zmm7, %zmm6, %zmm5
  vpternlogq $210, %zmm31, %zmm7, %zmm6
  vpxorq %zmm28, %zmm18, %zmm27
  vprolq $15, %zmm17, %zmm18
  vprolq $27, %zmm27, %zmm15
  vpxorq %zmm29, %zmm24, %zmm24
  vprolq $36, %zmm16, %zmm16
  vprolq $10, %zmm19, %zmm29
  vpxorq %zmm28, %zmm20, %zmm28
  vprolq $62, %zmm24, %zmm20
  vmovdqa64 %zmm29, %zmm17
  vpshufb Lkeccak_zen_bytes7(%rip), %zmm10, %zmm19
  vpternlogq $210, %zmm25, %zmm31, %zmm7
  vmovdqa64 %zmm18, %zmm25
  vprolq $2, %zmm21, %zmm27
  vpxorq %zmm26, %zmm22, %zmm21
  vprolq $39, %zmm28, %zmm22
  vmovdqa64 %zmm23, %zmm10
  vpternlogq $210, %zmm12, %zmm11, %zmm10
  vmovdqa64 %zmm11, %zmm28
  vpternlogq $210, %zmm13, %zmm12, %zmm11
  vpternlogq $210, %zmm14, %zmm13, %zmm12
  vpternlogq $210, %zmm23, %zmm14, %zmm13
  vpternlogq $210, %zmm28, %zmm23, %zmm14
  vmovdqa64 %zmm27, %zmm24
  vprolq $55, %zmm21, %zmm21
  vmovdqa64 %zmm20, %zmm31
  vpternlogq $210, %zmm21, %zmm20, %zmm24
  vpternlogq $210, %zmm19, %zmm18, %zmm17
  vpternlogq $210, %zmm15, %zmm19, %zmm18
  vpternlogq $210, %zmm16, %zmm15, %zmm19
  vprolq $41, %zmm30, %zmm23
  vpternlogq $210, %zmm29, %zmm16, %zmm15
  vpternlogq $210, %zmm25, %zmm29, %zmm16
  vpternlogq $210, %zmm22, %zmm21, %zmm20
  vpternlogq $210, %zmm23, %zmm22, %zmm21
  vpternlogq $210, %zmm27, %zmm23, %zmm22
  vpternlogq $210, %zmm31, %zmm27, %zmm23
  addq $32, %r10
  jne Lzn8_round
  vpxorq Lkeccak_zen_last(%rip){1to8}, %zmm0, %zmm0
  retq

.p2align 6
.globl th4
th4:

  leaq Lrc_keccak_avx512+192(%rip), %rax
  movq $-192, %r10
  .p2align 5
Lth4_round:
  vmovdqa64 %ymm3, %ymm29
  vmovdqa64 %ymm0, %ymm25
  vmovdqa64 %ymm4, %ymm27
  vpternlogq $150, %ymm13, %ymm8, %ymm29
  vmovdqa64 %ymm2, %ymm26
  vmovdqa64 %ymm1, %ymm28
  vpternlogq $150, %ymm10, %ymm5, %ymm25
  vpternlogq $150, %ymm12, %ymm7, %ymm26
  vpternlogq $150, %ymm20, %ymm15, %ymm25
  vpternlogq $150, %ymm11, %ymm6, %ymm28
  vpternlogq $150, %ymm22, %ymm17, %ymm26
  vprolq $1, %ymm26, %ymm30
  vpternlogq $150, %ymm30, %ymm25, %ymm11
  vpternlogq $150, %ymm23, %ymm18, %ymm29
  vpternlogq $150, %ymm14, %ymm9, %ymm27
  vpternlogq $150, %ymm21, %ymm16, %ymm28
  vpternlogq $150, %ymm30, %ymm25, %ymm21
  vpternlogq $150, %ymm30, %ymm25, %ymm1
  vpternlogq $150, %ymm30, %ymm25, %ymm6
  vpternlogq $150, %ymm30, %ymm25, %ymm16
  vprolq $1, %ymm25, %ymm25
  vpternlogq $150, %ymm24, %ymm19, %ymm27
  vpternlogq $150, %ymm25, %ymm29, %ymm19
  vprolq $1, %ymm27, %ymm30
  vpternlogq $150, %ymm30, %ymm26, %ymm23
  vpternlogq $150, %ymm30, %ymm26, %ymm18
  vpternlogq $150, %ymm25, %ymm29, %ymm24
  vpternlogq $150, %ymm30, %ymm26, %ymm13
  vpternlogq $150, %ymm30, %ymm26, %ymm3
  vpternlogq $150, %ymm30, %ymm26, %ymm8
  vprolq $1, %ymm28, %ymm30
  vpternlogq $150, %ymm30, %ymm27, %ymm10
  vpternlogq $150, %ymm30, %ymm27, %ymm20
  vprolq $1, %ymm29, %ymm26
  vpternlogq $150, %ymm30, %ymm27, %ymm5
  vpternlogq $150, %ymm26, %ymm28, %ymm22
  vpternlogq $150, %ymm30, %ymm27, %ymm0
  vpternlogq $150, %ymm30, %ymm27, %ymm15
  vprolq $44, %ymm6, %ymm27
  vprolq $21, %ymm18, %ymm6
  vprolq $14, %ymm24, %ymm18
  vpternlogq $150, %ymm26, %ymm28, %ymm12
  vprolq $10, %ymm11, %ymm30
  vprolq $45, %ymm16, %ymm11
  vpternlogq $150, %ymm25, %ymm29, %ymm9
  vprolq $28, %ymm3, %ymm16
  vprolq $20, %ymm9, %ymm3
  vprolq $43, %ymm12, %ymm24
  vprolq $18, %ymm20, %ymm20
  vprolq $3, %ymm10, %ymm10
  vpternlogq $150, %ymm25, %ymm29, %ymm4
  vpternlogq $150, %ymm25, %ymm29, %ymm14
  vprolq $1, %ymm1, %ymm29
  vprolq $61, %ymm22, %ymm9
  vprolq $25, %ymm13, %ymm1
  vpshufb Lkeccak_avx512_bytes1(%rip), %ymm19, %ymm13
  vpternlogq $150, %ymm26, %ymm28, %ymm7
  vprolq $41, %ymm15, %ymm15
  vprolq $6, %ymm7, %ymm19
  vmovdqa64 %ymm11, %ymm22
  vpternlogq $210, %ymm16, %ymm9, %ymm22
  vpternlogq $150, %ymm26, %ymm28, %ymm2
  vpternlogq $150, %ymm26, %ymm28, %ymm17
  vprolq $2, %ymm21, %ymm28
  vmovdqa64 %ymm24, %ymm7
  vmovdqa64 %ymm27, %ymm12
  vprolq $55, %ymm8, %ymm21
  vpternlogq $210, %ymm6, %ymm24, %ymm12
  vpternlogq $210, %ymm18, %ymm6, %ymm24
  vpternlogq $210, %ymm0, %ymm18, %ymm6
  vmovdqa64 %ymm9, %ymm26
  vpternlogq $210, %ymm27, %ymm0, %ymm18
  vpternlogq $210, %ymm3, %ymm16, %ymm9
  vpternlogq $210, %ymm10, %ymm3, %ymm16
  vpternlogq $210, %ymm11, %ymm10, %ymm3
  vpternlogq $210, %ymm26, %ymm11, %ymm10
  vpshufb Lkeccak_avx512_bytes7(%rip), %ymm23, %ymm11
  vmovdqa64 %ymm19, %ymm25
  vprolq $27, %ymm4, %ymm23
  vmovdqa64 %ymm24, %ymm26
  vprolq $15, %ymm17, %ymm4
  vmovdqa64 %ymm30, %ymm17
  vprolq $39, %ymm14, %ymm8
  vpternlogq $210, %ymm7, %ymm27, %ymm0
  vmovdqa64 %ymm29, %ymm7
  vpternlogq $210, %ymm1, %ymm19, %ymm7
  vpternlogq $210, %ymm13, %ymm1, %ymm19
  vpternlogq $210, %ymm20, %ymm13, %ymm1
  vpternlogq $210, %ymm29, %ymm20, %ymm13
  vprolq $62, %ymm2, %ymm14
  vmovdqa64 %ymm28, %ymm2
  vpternlogq $210, %ymm21, %ymm14, %ymm2
  vpternlogq $210, %ymm11, %ymm4, %ymm17
  vpternlogq $150, %ymm1, %ymm10, %ymm26
  vpxorq (%rax,%r10,1){1to4}, %ymm0, %ymm0
  vpternlogq $210, %ymm25, %ymm29, %ymm20
  vmovdqa64 %ymm4, %ymm25
  vprolq $36, %ymm5, %ymm5
  vmovdqa64 %ymm18, %ymm27
  vpternlogq $210, %ymm23, %ymm11, %ymm4
  vpternlogq $210, %ymm5, %ymm23, %ymm11
  vpternlogq $210, %ymm30, %ymm5, %ymm23
  vpternlogq $210, %ymm25, %ymm30, %ymm5
  vmovdqa64 %ymm14, %ymm29
  vpternlogq $150, %ymm20, %ymm9, %ymm27
  vpternlogq $210, %ymm8, %ymm21, %ymm14
  vmovdqa64 %ymm0, %ymm25
  vpternlogq $210, %ymm15, %ymm8, %ymm21
  vpternlogq $210, %ymm28, %ymm15, %ymm8
  vpternlogq $210, %ymm29, %ymm28, %ymm15
  vmovdqa64 %ymm12, %ymm28
  vpternlogq $150, %ymm8, %ymm17, %ymm26
  vpternlogq $150, %ymm7, %ymm16, %ymm25
  vprolq $1, %ymm26, %ymm29
  vpternlogq $150, %ymm2, %ymm11, %ymm27
  vpternlogq $150, %ymm19, %ymm3, %ymm28
  vprolq $1, %ymm27, %ymm30
  vpternlogq $150, %ymm21, %ymm5, %ymm28
  vpternlogq $150, %ymm14, %ymm23, %ymm25
  vpternlogq $150, %ymm29, %ymm25, %ymm12
  vpternlogq $150, %ymm29, %ymm25, %ymm19
  vpternlogq $150, %ymm29, %ymm25, %ymm21
  vpternlogq $150, %ymm29, %ymm25, %ymm5
  vpternlogq $150, %ymm29, %ymm25, %ymm3
  vmovdqa64 %ymm6, %ymm29
  vpternlogq $150, %ymm30, %ymm26, %ymm6
  vpternlogq $150, %ymm13, %ymm22, %ymm29
  vprolq $1, %ymm25, %ymm25
  vpternlogq $150, %ymm15, %ymm4, %ymm29
  vpternlogq $150, %ymm30, %ymm26, %ymm4
  vpternlogq $150, %ymm25, %ymm29, %ymm2
  vpternlogq $150, %ymm30, %ymm26, %ymm15
  vpternlogq $150, %ymm30, %ymm26, %ymm13
  vpternlogq $150, %ymm30, %ymm26, %ymm22
  vprolq $2, %ymm21, %ymm30
  vprolq $1, %ymm28, %ymm21
  vpternlogq $150, %ymm25, %ymm29, %ymm18
  vpternlogq $150, %ymm21, %ymm27, %ymm0
  vprolq $1, %ymm29, %ymm26
  vpternlogq $150, %ymm21, %ymm27, %ymm7
  vprolq $3, %ymm7, %ymm7
  vpternlogq $150, %ymm26, %ymm28, %ymm8
  vpternlogq $150, %ymm26, %ymm28, %ymm17
  vpternlogq $150, %ymm21, %ymm27, %ymm23
  vpternlogq $150, %ymm21, %ymm27, %ymm14
  vpternlogq $150, %ymm21, %ymm27, %ymm16
  vprolq $44, %ymm3, %ymm21
  vpternlogq $150, %ymm25, %ymm29, %ymm20
  vprolq $1, %ymm12, %ymm27
  vpternlogq $150, %ymm25, %ymm29, %ymm11
  vprolq $21, %ymm4, %ymm3
  vprolq $14, %ymm2, %ymm4
  vpternlogq $150, %ymm26, %ymm28, %ymm1
  vprolq $43, %ymm1, %ymm2
  vpternlogq $150, %ymm25, %ymm29, %ymm9
  vprolq $10, %ymm19, %ymm29
  vpshufb Lkeccak_avx512_bytes7(%rip), %ymm15, %ymm19
  vprolq $45, %ymm5, %ymm25
  vprolq $28, %ymm6, %ymm5
  vprolq $20, %ymm9, %ymm6
  vprolq $27, %ymm18, %ymm15
  vprolq $61, %ymm8, %ymm9
  vprolq $15, %ymm17, %ymm18
  vprolq $25, %ymm13, %ymm12
  vpternlogq $150, %ymm26, %ymm28, %ymm24
  vpshufb Lkeccak_avx512_bytes1(%rip), %ymm11, %ymm13
  vpternlogq $150, %ymm26, %ymm28, %ymm10
  vprolq $6, %ymm10, %ymm11
  vmovdqa64 %ymm2, %ymm10
  vmovdqa64 %ymm9, %ymm28
  vmovdqa64 %ymm25, %ymm8
  vprolq $18, %ymm14, %ymm14
  vmovdqa64 %ymm21, %ymm1
  vmovdqa64 %ymm11, %ymm26
  vpternlogq $210, %ymm3, %ymm2, %ymm1
  vpternlogq $210, %ymm4, %ymm3, %ymm2
  vpternlogq $210, %ymm0, %ymm4, %ymm3
  vpternlogq $210, %ymm21, %ymm0, %ymm4
  vpternlogq $210, %ymm5, %ymm9, %ymm8
  vpternlogq $210, %ymm6, %ymm5, %ymm9
  vpternlogq $210, %ymm7, %ymm6, %ymm5
  vpternlogq $210, %ymm10, %ymm21, %ymm0
  vprolq $55, %ymm22, %ymm21
  vprolq $39, %ymm20, %ymm22
  vmovdqa64 %ymm27, %ymm10
  vpternlogq $210, %ymm12, %ymm11, %ymm10
  vprolq $41, %ymm23, %ymm23
  vpternlogq $210, %ymm13, %ymm12, %ymm11
  vpternlogq $210, %ymm14, %ymm13, %ymm12
  vprolq $62, %ymm24, %ymm20
  vmovdqa64 %ymm30, %ymm24
  vpternlogq $210, %ymm27, %ymm14, %ymm13
  vmovdqa64 %ymm29, %ymm17
  vpternlogq $210, %ymm26, %ymm27, %ymm14
  vpternlogq $210, %ymm25, %ymm7, %ymm6
  vpternlogq $210, %ymm21, %ymm20, %ymm24
  vmovdqa64 %ymm18, %ymm26
  vpternlogq $210, %ymm19, %ymm18, %ymm17
  vpternlogq $210, %ymm15, %ymm19, %ymm18
  vmovdqa64 %ymm20, %ymm27
  vpternlogq $210, %ymm22, %ymm21, %ymm20
  vpternlogq $210, %ymm23, %ymm22, %ymm21
  vpternlogq $210, %ymm28, %ymm25, %ymm7
  vpternlogq $210, %ymm30, %ymm23, %ymm22
  vpternlogq $210, %ymm27, %ymm30, %ymm23
  vprolq $36, %ymm16, %ymm16
  vpternlogq $210, %ymm16, %ymm15, %ymm19
  vpternlogq $210, %ymm29, %ymm16, %ymm15
  vpternlogq $210, %ymm26, %ymm29, %ymm16
  vpxorq 8(%rax,%r10,1){1to4}, %ymm0, %ymm0
  addq $16, %r10
  jne Lth4_round
  retq

.p2align 6
.globl zn4
zn4:

  leaq Lkeccak_zen_late+384(%rip), %rax
  movq $-384, %r10
  .p2align 5
Lzn4_round:
  vpxorq %ymm8, %ymm3, %ymm28
  vpxorq %ymm9, %ymm4, %ymm31
  vpxorq %ymm5, %ymm0, %ymm25
  vpxorq %ymm7, %ymm2, %ymm26
  vpxorq %ymm14, %ymm31, %ymm29
  vpternlogq $150, %ymm24, %ymm19, %ymm29
  vpxorq %ymm6, %ymm1, %ymm27
  vpxorq %ymm13, %ymm28, %ymm31
  vpxorq %ymm10, %ymm25, %ymm28
  vpxorq %ymm12, %ymm26, %ymm30
  vpternlogq $150, %ymm22, %ymm17, %ymm30
  vprolq $1, %ymm29, %ymm26
  vpxorq %ymm11, %ymm27, %ymm25
  vpternlogq $150, %ymm23, %ymm18, %ymm31
  vpternlogq $150, %ymm20, %ymm15, %ymm28
  vpxorq %ymm30, %ymm26, %ymm26
  vprolq $1, %ymm30, %ymm27
  vpternlogq $150, (%rax,%r10,1){1to4}, %ymm28, %ymm27
  vprolq $1, %ymm28, %ymm28
  vpternlogq $150, %ymm21, %ymm16, %ymm25
  vprolq $1, %ymm25, %ymm30
  vpxorq %ymm29, %ymm30, %ymm30
  vpxorq %ymm30, %ymm10, %ymm10
  vprolq $3, %ymm10, %ymm10
  vpternlogq $150, (%rax,%r10,1){1to4}, %ymm30, %ymm0
  vpternlogq $150, 8(%rax,%r10,1){1to4}, %ymm31, %ymm28
  vprolq $1, %ymm31, %ymm31
  vpxorq %ymm28, %ymm19, %ymm19
  vpxorq %ymm25, %ymm31, %ymm29
  vpxorq %ymm28, %ymm24, %ymm25
  vpxorq %ymm27, %ymm6, %ymm31
  vpxorq %ymm29, %ymm12, %ymm12
  vprolq $43, %ymm12, %ymm24
  vpxorq %ymm26, %ymm18, %ymm18
  vprolq $21, %ymm18, %ymm6
  vprolq $14, %ymm25, %ymm18
  vprolq $44, %ymm31, %ymm25
  vmovdqa64 %ymm24, %ymm31
  vmovdqa64 %ymm25, %ymm12
  vpternlogq $210, %ymm6, %ymm24, %ymm12
  vpternlogq $210, %ymm18, %ymm6, %ymm24
  vpxorq %ymm29, %ymm22, %ymm22
  vpxorq %ymm28, %ymm9, %ymm9
  vpternlogq $210, %ymm0, %ymm18, %ymm6
  vpternlogq $210, %ymm25, %ymm0, %ymm18
  vpternlogq $210, %ymm31, %ymm25, %ymm0
  vpxorq %ymm27, %ymm16, %ymm31
  vpxorq %ymm26, %ymm3, %ymm16
  vprolq $20, %ymm9, %ymm3
  vprolq $45, %ymm31, %ymm25
  vprolq $61, %ymm22, %ymm9
  vmovdqa64 %ymm9, %ymm31
  vprolq $28, %ymm16, %ymm16
  vmovdqa64 %ymm25, %ymm22
  vpternlogq $210, %ymm16, %ymm9, %ymm22
  vpternlogq $210, %ymm3, %ymm16, %ymm9
  vpternlogq $210, %ymm10, %ymm3, %ymm16
  vpternlogq $210, %ymm25, %ymm10, %ymm3
  vpternlogq $210, %ymm31, %ymm25, %ymm10
  vpxorq %ymm26, %ymm13, %ymm31
  vpxorq %ymm27, %ymm1, %ymm25
  vprolq $25, %ymm31, %ymm1
  vpxorq %ymm29, %ymm7, %ymm7
  vpxorq %ymm30, %ymm20, %ymm20
  vpxorq %ymm26, %ymm23, %ymm31
  vpshufb Lkeccak_zen_bytes1(%rip), %ymm19, %ymm13
  vprolq $6, %ymm7, %ymm19
  vprolq $18, %ymm20, %ymm20
  vprolq $1, %ymm25, %ymm25
  vpxorq %ymm30, %ymm5, %ymm7
  vprolq $36, %ymm7, %ymm5
  vpxorq %ymm28, %ymm4, %ymm23
  vpxorq %ymm29, %ymm17, %ymm4
  vpxorq %ymm30, %ymm15, %ymm7
  vpxorq %ymm27, %ymm11, %ymm11
  vprolq $10, %ymm11, %ymm30
  vprolq $27, %ymm23, %ymm23
  vpshufb Lkeccak_zen_bytes7(%rip), %ymm31, %ymm11
  vmovdqa64 %ymm30, %ymm17
  vprolq $15, %ymm4, %ymm4
  vpxorq %ymm27, %ymm21, %ymm27
  vprolq $2, %ymm27, %ymm27
  vmovdqa64 %ymm19, %ymm31
  vpxorq %ymm29, %ymm2, %ymm29
  vmovdqa64 %ymm27, %ymm2
  vpxorq %ymm26, %ymm8, %ymm26
  vpxorq %ymm28, %ymm14, %ymm28
  vprolq $41, %ymm7, %ymm15
  vmovdqa64 %ymm25, %ymm7
  vprolq $39, %ymm28, %ymm8
  vprolq $62, %ymm29, %ymm14
  vpternlogq $210, %ymm1, %ymm19, %ymm7
  vprolq $55, %ymm26, %ymm21
  vpternlogq $210, %ymm13, %ymm1, %ymm19
  vpternlogq $210, %ymm20, %ymm13, %ymm1
  vpternlogq $210, %ymm25, %ymm20, %ymm13
  vpternlogq $210, %ymm31, %ymm25, %ymm20
  vpxorq %ymm10, %ymm24, %ymm29
  vpxorq %ymm22, %ymm6, %ymm31
  vpternlogq $210, %ymm11, %ymm4, %ymm17
  vmovdqa64 %ymm4, %ymm25
  vpternlogq $210, %ymm23, %ymm11, %ymm4
  vpternlogq $210, %ymm5, %ymm23, %ymm11
  vpternlogq $210, %ymm30, %ymm5, %ymm23
  vpternlogq $210, %ymm21, %ymm14, %ymm2
  vmovdqa64 %ymm14, %ymm28
  vpternlogq $210, %ymm8, %ymm21, %ymm14
  vpxorq %ymm9, %ymm18, %ymm26
  vpternlogq $210, %ymm15, %ymm8, %ymm21
  vpternlogq $210, %ymm27, %ymm15, %ymm8
  vpternlogq $210, %ymm25, %ymm30, %ymm5
  vpxorq %ymm3, %ymm12, %ymm30
  vpternlogq $210, %ymm28, %ymm27, %ymm15
  vpxorq %ymm16, %ymm0, %ymm28
  vpxorq %ymm1, %ymm29, %ymm29
  vpxorq %ymm13, %ymm31, %ymm31
  vpxorq %ymm20, %ymm26, %ymm26
  vpxorq %ymm19, %ymm30, %ymm25
  vpternlogq $150, %ymm8, %ymm17, %ymm29
  vpxorq %ymm7, %ymm28, %ymm28
  vpternlogq $150, %ymm21, %ymm5, %ymm25
  vpternlogq $150, %ymm14, %ymm23, %ymm28
  vprolq $1, %ymm29, %ymm27
  vpternlogq $150, %ymm15, %ymm4, %ymm31
  vpternlogq $150, %ymm2, %ymm11, %ymm26
  vprolq $1, %ymm25, %ymm30
  vpxorq %ymm26, %ymm30, %ymm30
  vprolq $1, %ymm26, %ymm26
  vpxorq %ymm30, %ymm7, %ymm7
  vpternlogq $150, 16(%rax,%r10,1){1to4}, %ymm28, %ymm27
  vpxorq %ymm29, %ymm26, %ymm26
  vprolq $1, %ymm31, %ymm29
  vpxorq %ymm25, %ymm29, %ymm29
  vpxorq %ymm29, %ymm1, %ymm1
  vprolq $3, %ymm7, %ymm7
  vpxorq %ymm27, %ymm3, %ymm25
  vprolq $1, %ymm28, %ymm28
  vpternlogq $150, 24(%rax,%r10,1){1to4}, %ymm31, %ymm28
  vprolq $44, %ymm25, %ymm25
  vpxorq %ymm28, %ymm9, %ymm9
  vpxorq %ymm26, %ymm4, %ymm3
  vpxorq %ymm28, %ymm2, %ymm2
  vprolq $14, %ymm2, %ymm4
  vprolq $43, %ymm1, %ymm2
  vmovdqa64 %ymm2, %ymm31
  vmovdqa64 %ymm25, %ymm1
  vprolq $21, %ymm3, %ymm3
  vpternlogq $210, %ymm3, %ymm2, %ymm1
  vpternlogq $150, 16(%rax,%r10,1){1to4}, %ymm30, %ymm0
  vpternlogq $210, %ymm4, %ymm3, %ymm2
  vpternlogq $210, %ymm0, %ymm4, %ymm3
  vpxorq %ymm26, %ymm6, %ymm6
  vpxorq %ymm30, %ymm16, %ymm16
  vpternlogq $210, %ymm25, %ymm0, %ymm4
  vpternlogq $210, %ymm31, %ymm25, %ymm0
  vpxorq %ymm27, %ymm5, %ymm25
  vpxorq %ymm30, %ymm14, %ymm14
  vpxorq %ymm28, %ymm11, %ymm11
  vprolq $28, %ymm6, %ymm5
  vprolq $20, %ymm9, %ymm6
  vpxorq %ymm29, %ymm8, %ymm31
  vprolq $36, %ymm16, %ymm16
  vprolq $61, %ymm31, %ymm9
  vprolq $45, %ymm25, %ymm25
  vmovdqa64 %ymm25, %ymm8
  vpxorq %ymm27, %ymm12, %ymm12
  vprolq $18, %ymm14, %ymm14
  vpternlogq $210, %ymm5, %ymm9, %ymm8
  vmovdqa64 %ymm9, %ymm31
  vpternlogq $210, %ymm6, %ymm5, %ymm9
  vpternlogq $210, %ymm7, %ymm6, %ymm5
  vpternlogq $210, %ymm25, %ymm7, %ymm6
  vpternlogq $210, %ymm31, %ymm25, %ymm7
  vpxorq %ymm26, %ymm13, %ymm31
  vprolq $1, %ymm12, %ymm25
  vprolq $25, %ymm31, %ymm12
  vpxorq %ymm29, %ymm10, %ymm31
  vmovdqa64 %ymm25, %ymm10
  vpshufb Lkeccak_zen_bytes1(%rip), %ymm11, %ymm13
  vprolq $6, %ymm31, %ymm11
  vpxorq %ymm29, %ymm17, %ymm31
  vpxorq %ymm27, %ymm19, %ymm17
  vpxorq %ymm28, %ymm18, %ymm18
  vpxorq %ymm26, %ymm15, %ymm19
  vpshufb Lkeccak_zen_bytes7(%rip), %ymm19, %ymm19
  vprolq $27, %ymm18, %ymm15
  vprolq $15, %ymm31, %ymm18
  vpxorq %ymm29, %ymm24, %ymm29
  vpxorq %ymm26, %ymm22, %ymm22
  vpxorq %ymm30, %ymm23, %ymm31
  vpxorq %ymm28, %ymm20, %ymm26
  vmovdqa64 %ymm18, %ymm28
  vprolq $10, %ymm17, %ymm30
  vmovdqa64 %ymm11, %ymm23
  vpxorq %ymm27, %ymm21, %ymm17
  vprolq $55, %ymm22, %ymm21
  vprolq $2, %ymm17, %ymm27
  vprolq $62, %ymm29, %ymm20
  vmovdqa64 %ymm27, %ymm24
  vmovdqa64 %ymm30, %ymm17
  vprolq $39, %ymm26, %ymm22
  vpternlogq $210, %ymm12, %ymm11, %ymm10
  vpternlogq $210, %ymm13, %ymm12, %ymm11
  vpternlogq $210, %ymm14, %ymm13, %ymm12
  vpternlogq $210, %ymm25, %ymm14, %ymm13
  vpternlogq $210, %ymm23, %ymm25, %ymm14
  vpternlogq $210, %ymm19, %ymm18, %ymm17
  vpternlogq $210, %ymm21, %ymm20, %ymm24
  vprolq $41, %ymm31, %ymm23
  vmovdqa64 %ymm20, %ymm26
  vpternlogq $210, %ymm22, %ymm21, %ymm20
  vpternlogq $210, %ymm15, %ymm19, %ymm18
  vpternlogq $210, %ymm16, %ymm15, %ymm19
  vpternlogq $210, %ymm23, %ymm22, %ymm21
  vpternlogq $210, %ymm27, %ymm23, %ymm22
  vpternlogq $210, %ymm26, %ymm27, %ymm23
  vpternlogq $210, %ymm30, %ymm16, %ymm15
  vpternlogq $210, %ymm28, %ymm30, %ymm16
  addq $32, %r10
  jne Lzn4_round
  vpxorq Lkeccak_zen_last(%rip){1to4}, %ymm0, %ymm0
  retq

.intel_syntax noprefix
.p2align 6
.globl us8
us8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
21:
	vmovdqa64 zmm11, zmm1
	vmovdqa64 zmm12, zmm16
	vmovdqa64 zmm14, zmm18
	vmovdqa64 zmm13, zmm17
	vmovdqa64 zmm10, zmm0
	vpternlogq zmm11, zmm20, zmm22, 150
	vpternlogq zmm14, zmm21, zmm4, 150
	vpternlogq zmm12, zmm2, zmm23, 150
	vpternlogq zmm11, zmm6, zmm29, 150
	vpternlogq zmm14, zmm27, zmm9, 150
	vpternlogq zmm12, zmm7, zmm30, 150
	vprorq zmm15, zmm11, 63
	vpternlogq zmm10, zmm19, zmm5, 150
	vpternlogq zmm13, zmm3, zmm24, 150
	vpternlogq zmm13, zmm26, zmm8, 150
	vpternlogq zmm10, zmm25, zmm28, 150
	vpternlogq zmm25, zmm14, zmm15, 150
	vpternlogq zmm28, zmm14, zmm15, 150
	vpternlogq zmm0, zmm14, zmm15, 150
	vpternlogq zmm5, zmm14, zmm15, 150
	vpternlogq zmm19, zmm14, zmm15, 150
	vprorq zmm15, zmm12, 63
	vprorq zmm28, zmm28, 46
	vpternlogq zmm22, zmm10, zmm15, 150
	vpternlogq zmm6, zmm10, zmm15, 150
	vpternlogq zmm20, zmm10, zmm15, 150
	vpternlogq zmm29, zmm10, zmm15, 150
	vpternlogq zmm1, zmm10, zmm15, 150
	vprorq zmm15, zmm13, 63
	vpternlogq zmm7, zmm11, zmm15, 150
	vpternlogq zmm16, zmm11, zmm15, 150
	vpternlogq zmm30, zmm11, zmm15, 150
	vpternlogq zmm2, zmm11, zmm15, 150
	vpternlogq zmm23, zmm11, zmm15, 150
	vprorq zmm15, zmm14, 63
	vpternlogq zmm3, zmm12, zmm15, 150
	vpternlogq zmm24, zmm12, zmm15, 150
	vpternlogq zmm8, zmm12, zmm15, 150
	vpternlogq zmm26, zmm12, zmm15, 150
	vpternlogq zmm17, zmm12, zmm15, 150
	vprorq zmm15, zmm10, 63
	vpternlogq zmm21, zmm13, zmm15, 150
	vpternlogq zmm9, zmm13, zmm15, 150
	vprorq zmm17, zmm17, 36
	vprorq zmm26, zmm26, 43
	vprorq zmm2, zmm2, 58
	vpternlogq zmm27, zmm13, zmm15, 150
	vmovdqa64 zmm11, zmm26
	vprorq zmm27, zmm27, 56
	vprorq zmm24, zmm24, 39
	vpternlogq zmm4, zmm13, zmm15, 150
	vprorq zmm1, zmm1, 63
	vprorq zmm6, zmm6, 19
	vpternlogq zmm18, zmm13, zmm15, 150
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdx]
	vprorq zmm23, zmm23, 21
	vprorq zmm20, zmm20, 20
	vmovdqa64 zmm10, zmm20
	vmovdqa64 zmm20, zmm26
	vprorq zmm5, zmm5, 61
	vprorq zmm21, zmm21, 44
	vprorq zmm9, zmm9, 50
	vprorq zmm30, zmm30, 3
	vmovdqa64 zmm26, zmm9
	vprorq zmm4, zmm4, 25
	vprorq zmm18, zmm18, 37
	vpternlogq zmm20, zmm9, zmm0, 210
	vmovdqa64 zmm13, zmm20
	vprorq zmm3, zmm3, 9
	vprorq zmm16, zmm16, 2
	vpternlogq zmm9, zmm23, zmm11, 156
	vmovdqa64 zmm12, zmm9
	vprorq zmm22, zmm22, 54
	vprorq zmm19, zmm19, 28
	vpternlogq zmm26, zmm0, zmm10, 210
	vmovdqa64 zmm14, zmm26
	vpternlogq zmm0, zmm10, zmm23, 210
	vpternlogq zmm23, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm17
	vmovdqa64 zmm10, zmm6
	vmovdqa64 zmm6, zmm17
	vmovdqa64 zmm17, zmm21
	vpternlogq zmm6, zmm21, zmm5, 210
	vpternlogq zmm21, zmm30, zmm11, 156
	vprorq zmm25, zmm25, 23
	vpternlogq zmm17, zmm5, zmm10, 210
	vpternlogq zmm5, zmm10, zmm30, 210
	vprorq zmm29, zmm29, 62
	vprorq zmm8, zmm8, 8
	vprorq zmm7, zmm7, 49
	vpternlogq zmm30, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm24
	vmovdqa64 zmm10, zmm1
	vmovdqa64 zmm1, zmm24
	vmovdqa64 zmm24, zmm27
	vpternlogq zmm1, zmm27, zmm28, 210
	vpternlogq zmm27, zmm2, zmm11, 156
	vpternlogq zmm24, zmm28, zmm10, 210
	vpternlogq zmm28, zmm10, zmm2, 210
	vpternlogq zmm2, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm22
	vmovdqa64 zmm10, zmm8
	vmovdqa64 zmm8, zmm18
	vpternlogq zmm8, zmm19, zmm22, 210
	vmovdqa64 zmm22, zmm10
	vpternlogq zmm22, zmm18, zmm19, 210
	vpternlogq zmm18, zmm7, zmm10, 156
	vpternlogq zmm19, zmm11, zmm7, 210
	vpternlogq zmm7, zmm11, zmm10, 198
	vmovdqa64 zmm10, zmm29
	vmovdqa64 zmm29, zmm3
	vmovdqa64 zmm11, zmm3
	vmovdqa64 zmm3, zmm4
	vpternlogq zmm3, zmm25, zmm10, 210
	vpternlogq zmm29, zmm4, zmm25, 210
	vpternlogq zmm4, zmm16, zmm11, 156
	vpternlogq zmm25, zmm10, zmm16, 210
	vpternlogq zmm16, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm23
	vpternlogq zmm11, zmm17, zmm27, 150
	vpternlogq zmm11, zmm19, zmm29, 150
	vpternlogq zmm12, zmm5, zmm1, 150
	vpxorq zmm0, zmm0, zmm15
	vmovdqa64 zmm10, zmm0
	vpternlogq zmm14, zmm21, zmm28, 150
	vprorq zmm15, zmm11, 63
	vpternlogq zmm10, zmm6, zmm2, 150
	vpternlogq zmm14, zmm22, zmm16, 150
	vpternlogq zmm13, zmm30, zmm24, 150
	vpternlogq zmm12, zmm7, zmm3, 150
	vpternlogq zmm0, zmm14, zmm15, 150
	vpternlogq zmm10, zmm8, zmm4, 150
	vpternlogq zmm4, zmm14, zmm15, 150
	vpternlogq zmm2, zmm14, zmm15, 150
	vpternlogq zmm8, zmm14, zmm15, 150
	vpternlogq zmm13, zmm18, zmm25, 150
	vpternlogq zmm6, zmm14, zmm15, 150
	vprorq zmm15, zmm12, 63
	vprorq zmm2, zmm2, 61
	vpternlogq zmm27, zmm10, zmm15, 150
	vpternlogq zmm29, zmm10, zmm15, 150
	vpternlogq zmm19, zmm10, zmm15, 150
	vpternlogq zmm17, zmm10, zmm15, 150
	vpternlogq zmm23, zmm10, zmm15, 150
	vprorq zmm15, zmm13, 63
	vpternlogq zmm1, zmm11, zmm15, 150
	vpternlogq zmm9, zmm11, zmm15, 150
	vpternlogq zmm5, zmm11, zmm15, 150
	vpternlogq zmm7, zmm11, zmm15, 150
	vpternlogq zmm3, zmm11, zmm15, 150
	vprorq zmm15, zmm14, 63
	vpternlogq zmm20, zmm12, zmm15, 150
	vpternlogq zmm24, zmm12, zmm15, 150
	vpternlogq zmm25, zmm12, zmm15, 150
	vpternlogq zmm30, zmm12, zmm15, 150
	vpternlogq zmm18, zmm12, zmm15, 150
	vprorq zmm15, zmm10, 63
	vpternlogq zmm16, zmm13, zmm15, 150
	vprorq zmm18, zmm18, 43
	vpternlogq zmm21, zmm13, zmm15, 150
	vmovdqa64 zmm11, zmm18
	vprorq zmm16, zmm16, 50
	vprorq zmm1, zmm1, 21
	vpternlogq zmm22, zmm13, zmm15, 150
	vpternlogq zmm28, zmm13, zmm15, 150
	vprorq zmm17, zmm17, 20
	vprorq zmm5, zmm5, 58
	vmovdqa64 zmm10, zmm17
	vmovdqa64 zmm17, zmm18
	vmovdqa64 zmm18, zmm16
	vprorq zmm20, zmm20, 36
	vprorq zmm3, zmm3, 3
	vpternlogq zmm26, zmm13, zmm15, 150
	vprorq zmm24, zmm24, 39
	vprorq zmm22, zmm22, 56
	vpternlogq zmm17, zmm16, zmm0, 210
	vprorq zmm19, zmm19, 19
	vprorq zmm7, zmm7, 49
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdx+32]
	vprorq zmm23, zmm23, 63
	vprorq zmm28, zmm28, 25
	vpternlogq zmm18, zmm0, zmm10, 210
	vpternlogq zmm0, zmm10, zmm1, 210
	vprorq zmm27, zmm27, 54
	vprorq zmm21, zmm21, 44
	vprorq zmm9, zmm9, 2
	vprorq zmm26, zmm26, 37
	vpternlogq zmm16, zmm1, zmm11, 156
	vprorq zmm25, zmm25, 8
	vprorq zmm30, zmm30, 9
	vpxorq zmm0, zmm0, zmm15
	vprorq zmm8, zmm8, 23
	vprorq zmm29, zmm29, 62
	vpternlogq zmm1, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm20
	vmovdqa64 zmm10, zmm19
	vmovdqa64 zmm19, zmm20
	vmovdqa64 zmm20, zmm21
	vprorq zmm4, zmm4, 46
	vprorq zmm6, zmm6, 28
	vpternlogq zmm20, zmm2, zmm10, 210
	vpternlogq zmm19, zmm21, zmm2, 210
	vpternlogq zmm2, zmm10, zmm3, 210
	vpternlogq zmm21, zmm3, zmm11, 156
	vpternlogq zmm3, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm24
	vmovdqa64 zmm10, zmm23
	vmovdqa64 zmm23, zmm24
	vmovdqa64 zmm24, zmm22
	vpternlogq zmm23, zmm22, zmm4, 210
	vpternlogq zmm22, zmm5, zmm11, 156
	vpternlogq zmm24, zmm4, zmm10, 210
	vpternlogq zmm4, zmm10, zmm5, 210
	vpternlogq zmm5, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm27
	vmovdqa64 zmm10, zmm25
	vmovdqa64 zmm25, zmm26
	vpternlogq zmm25, zmm6, zmm27, 210
	vmovdqa64 zmm27, zmm10
	vpternlogq zmm27, zmm26, zmm6, 210
	vpternlogq zmm6, zmm11, zmm7, 210
	vpternlogq zmm26, zmm7, zmm10, 156
	vpternlogq zmm7, zmm11, zmm10, 198
	vmovdqa64 zmm11, zmm30
	vmovdqa64 zmm10, zmm29
	vmovdqa64 zmm29, zmm30
	vmovdqa64 zmm30, zmm28
	vpternlogq zmm30, zmm8, zmm10, 210
	vpternlogq zmm29, zmm28, zmm8, 210
	vpternlogq zmm28, zmm9, zmm11, 156
	vpternlogq zmm8, zmm10, zmm9, 210
	vpternlogq zmm9, zmm10, zmm11, 198
	add rdx, 64
	cmp rdx, rcx
	jne 21b
ret

.p2align 6
.globl us4
us4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
21:
	vmovdqa64 ymm11, ymm1
	vmovdqa64 ymm12, ymm16
	vmovdqa64 ymm14, ymm18
	vmovdqa64 ymm13, ymm17
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm11, ymm20, ymm22, 150
	vpternlogq ymm14, ymm21, ymm4, 150
	vpternlogq ymm12, ymm2, ymm23, 150
	vpternlogq ymm11, ymm6, ymm29, 150
	vpternlogq ymm14, ymm27, ymm9, 150
	vpternlogq ymm12, ymm7, ymm30, 150
	vprorq ymm15, ymm11, 63
	vpternlogq ymm10, ymm19, ymm5, 150
	vpternlogq ymm13, ymm3, ymm24, 150
	vpternlogq ymm13, ymm26, ymm8, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vpternlogq ymm25, ymm14, ymm15, 150
	vpternlogq ymm28, ymm14, ymm15, 150
	vpternlogq ymm0, ymm14, ymm15, 150
	vpternlogq ymm5, ymm14, ymm15, 150
	vpternlogq ymm19, ymm14, ymm15, 150
	vprorq ymm15, ymm12, 63
	vprorq ymm28, ymm28, 46
	vpternlogq ymm22, ymm10, ymm15, 150
	vpternlogq ymm6, ymm10, ymm15, 150
	vpternlogq ymm20, ymm10, ymm15, 150
	vpternlogq ymm29, ymm10, ymm15, 150
	vpternlogq ymm1, ymm10, ymm15, 150
	vprorq ymm15, ymm13, 63
	vpternlogq ymm7, ymm11, ymm15, 150
	vpternlogq ymm16, ymm11, ymm15, 150
	vpternlogq ymm30, ymm11, ymm15, 150
	vpternlogq ymm2, ymm11, ymm15, 150
	vpternlogq ymm23, ymm11, ymm15, 150
	vprorq ymm15, ymm14, 63
	vpternlogq ymm3, ymm12, ymm15, 150
	vpternlogq ymm24, ymm12, ymm15, 150
	vpternlogq ymm8, ymm12, ymm15, 150
	vpternlogq ymm26, ymm12, ymm15, 150
	vpternlogq ymm17, ymm12, ymm15, 150
	vprorq ymm15, ymm10, 63
	vpternlogq ymm21, ymm13, ymm15, 150
	vpternlogq ymm9, ymm13, ymm15, 150
	vprorq ymm17, ymm17, 36
	vprorq ymm26, ymm26, 43
	vprorq ymm2, ymm2, 58
	vpternlogq ymm27, ymm13, ymm15, 150
	vmovdqa64 ymm11, ymm26
	vprorq ymm27, ymm27, 56
	vprorq ymm24, ymm24, 39
	vpternlogq ymm4, ymm13, ymm15, 150
	vprorq ymm1, ymm1, 63
	vprorq ymm6, ymm6, 19
	vpternlogq ymm18, ymm13, ymm15, 150
	vmovdqu64 ymm15, YMMWORD PTR [rdx]
	vprorq ymm23, ymm23, 21
	vprorq ymm20, ymm20, 20
	vmovdqa64 ymm10, ymm20
	vmovdqa64 ymm20, ymm26
	vprorq ymm5, ymm5, 61
	vprorq ymm21, ymm21, 44
	vprorq ymm9, ymm9, 50
	vprorq ymm30, ymm30, 3
	vmovdqa64 ymm26, ymm9
	vprorq ymm4, ymm4, 25
	vprorq ymm18, ymm18, 37
	vpternlogq ymm20, ymm9, ymm0, 210
	vmovdqa64 ymm13, ymm20
	vprorq ymm3, ymm3, 9
	vprorq ymm16, ymm16, 2
	vpternlogq ymm9, ymm23, ymm11, 156
	vmovdqa64 ymm12, ymm9
	vprorq ymm22, ymm22, 54
	vprorq ymm19, ymm19, 28
	vpternlogq ymm26, ymm0, ymm10, 210
	vmovdqa64 ymm14, ymm26
	vpternlogq ymm0, ymm10, ymm23, 210
	vpternlogq ymm23, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm17
	vmovdqa64 ymm10, ymm6
	vmovdqa64 ymm6, ymm17
	vmovdqa64 ymm17, ymm21
	vpternlogq ymm6, ymm21, ymm5, 210
	vpternlogq ymm21, ymm30, ymm11, 156
	vprorq ymm25, ymm25, 23
	vpternlogq ymm17, ymm5, ymm10, 210
	vpternlogq ymm5, ymm10, ymm30, 210
	vprorq ymm29, ymm29, 62
	vprorq ymm8, ymm8, 8
	vprorq ymm7, ymm7, 49
	vpternlogq ymm30, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm24
	vmovdqa64 ymm10, ymm1
	vmovdqa64 ymm1, ymm24
	vmovdqa64 ymm24, ymm27
	vpternlogq ymm1, ymm27, ymm28, 210
	vpternlogq ymm27, ymm2, ymm11, 156
	vpternlogq ymm24, ymm28, ymm10, 210
	vpternlogq ymm28, ymm10, ymm2, 210
	vpternlogq ymm2, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm22
	vmovdqa64 ymm10, ymm8
	vmovdqa64 ymm8, ymm18
	vpternlogq ymm8, ymm19, ymm22, 210
	vmovdqa64 ymm22, ymm10
	vpternlogq ymm22, ymm18, ymm19, 210
	vpternlogq ymm18, ymm7, ymm10, 156
	vpternlogq ymm19, ymm11, ymm7, 210
	vpternlogq ymm7, ymm11, ymm10, 198
	vmovdqa64 ymm10, ymm29
	vmovdqa64 ymm29, ymm3
	vmovdqa64 ymm11, ymm3
	vmovdqa64 ymm3, ymm4
	vpternlogq ymm3, ymm25, ymm10, 210
	vpternlogq ymm29, ymm4, ymm25, 210
	vpternlogq ymm4, ymm16, ymm11, 156
	vpternlogq ymm25, ymm10, ymm16, 210
	vpternlogq ymm16, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm23
	vpternlogq ymm11, ymm17, ymm27, 150
	vpternlogq ymm11, ymm19, ymm29, 150
	vpternlogq ymm12, ymm5, ymm1, 150
	vpxorq ymm0, ymm0, ymm15
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm14, ymm21, ymm28, 150
	vprorq ymm15, ymm11, 63
	vpternlogq ymm10, ymm6, ymm2, 150
	vpternlogq ymm14, ymm22, ymm16, 150
	vpternlogq ymm13, ymm30, ymm24, 150
	vpternlogq ymm12, ymm7, ymm3, 150
	vpternlogq ymm0, ymm14, ymm15, 150
	vpternlogq ymm10, ymm8, ymm4, 150
	vpternlogq ymm4, ymm14, ymm15, 150
	vpternlogq ymm2, ymm14, ymm15, 150
	vpternlogq ymm8, ymm14, ymm15, 150
	vpternlogq ymm13, ymm18, ymm25, 150
	vpternlogq ymm6, ymm14, ymm15, 150
	vprorq ymm15, ymm12, 63
	vprorq ymm2, ymm2, 61
	vpternlogq ymm27, ymm10, ymm15, 150
	vpternlogq ymm29, ymm10, ymm15, 150
	vpternlogq ymm19, ymm10, ymm15, 150
	vpternlogq ymm17, ymm10, ymm15, 150
	vpternlogq ymm23, ymm10, ymm15, 150
	vprorq ymm15, ymm13, 63
	vpternlogq ymm1, ymm11, ymm15, 150
	vpternlogq ymm9, ymm11, ymm15, 150
	vpternlogq ymm5, ymm11, ymm15, 150
	vpternlogq ymm7, ymm11, ymm15, 150
	vpternlogq ymm3, ymm11, ymm15, 150
	vprorq ymm15, ymm14, 63
	vpternlogq ymm20, ymm12, ymm15, 150
	vpternlogq ymm24, ymm12, ymm15, 150
	vpternlogq ymm25, ymm12, ymm15, 150
	vpternlogq ymm30, ymm12, ymm15, 150
	vpternlogq ymm18, ymm12, ymm15, 150
	vprorq ymm15, ymm10, 63
	vpternlogq ymm16, ymm13, ymm15, 150
	vprorq ymm18, ymm18, 43
	vpternlogq ymm21, ymm13, ymm15, 150
	vmovdqa64 ymm11, ymm18
	vprorq ymm16, ymm16, 50
	vprorq ymm1, ymm1, 21
	vpternlogq ymm22, ymm13, ymm15, 150
	vpternlogq ymm28, ymm13, ymm15, 150
	vprorq ymm17, ymm17, 20
	vprorq ymm5, ymm5, 58
	vmovdqa64 ymm10, ymm17
	vmovdqa64 ymm17, ymm18
	vmovdqa64 ymm18, ymm16
	vprorq ymm20, ymm20, 36
	vprorq ymm3, ymm3, 3
	vpternlogq ymm26, ymm13, ymm15, 150
	vprorq ymm24, ymm24, 39
	vprorq ymm22, ymm22, 56
	vpternlogq ymm17, ymm16, ymm0, 210
	vprorq ymm19, ymm19, 19
	vprorq ymm7, ymm7, 49
	vmovdqu64 ymm15, YMMWORD PTR [rdx+32]
	vprorq ymm23, ymm23, 63
	vprorq ymm28, ymm28, 25
	vpternlogq ymm18, ymm0, ymm10, 210
	vpternlogq ymm0, ymm10, ymm1, 210
	vprorq ymm27, ymm27, 54
	vprorq ymm21, ymm21, 44
	vprorq ymm9, ymm9, 2
	vprorq ymm26, ymm26, 37
	vpternlogq ymm16, ymm1, ymm11, 156
	vprorq ymm25, ymm25, 8
	vprorq ymm30, ymm30, 9
	vpxorq ymm0, ymm0, ymm15
	vprorq ymm8, ymm8, 23
	vprorq ymm29, ymm29, 62
	vpternlogq ymm1, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm20
	vmovdqa64 ymm10, ymm19
	vmovdqa64 ymm19, ymm20
	vmovdqa64 ymm20, ymm21
	vprorq ymm4, ymm4, 46
	vprorq ymm6, ymm6, 28
	vpternlogq ymm20, ymm2, ymm10, 210
	vpternlogq ymm19, ymm21, ymm2, 210
	vpternlogq ymm2, ymm10, ymm3, 210
	vpternlogq ymm21, ymm3, ymm11, 156
	vpternlogq ymm3, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm24
	vmovdqa64 ymm10, ymm23
	vmovdqa64 ymm23, ymm24
	vmovdqa64 ymm24, ymm22
	vpternlogq ymm23, ymm22, ymm4, 210
	vpternlogq ymm22, ymm5, ymm11, 156
	vpternlogq ymm24, ymm4, ymm10, 210
	vpternlogq ymm4, ymm10, ymm5, 210
	vpternlogq ymm5, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm27
	vmovdqa64 ymm10, ymm25
	vmovdqa64 ymm25, ymm26
	vpternlogq ymm25, ymm6, ymm27, 210
	vmovdqa64 ymm27, ymm10
	vpternlogq ymm27, ymm26, ymm6, 210
	vpternlogq ymm6, ymm11, ymm7, 210
	vpternlogq ymm26, ymm7, ymm10, 156
	vpternlogq ymm7, ymm11, ymm10, 198
	vmovdqa64 ymm11, ymm30
	vmovdqa64 ymm10, ymm29
	vmovdqa64 ymm29, ymm30
	vmovdqa64 ymm30, ymm28
	vpternlogq ymm30, ymm8, ymm10, 210
	vpternlogq ymm29, ymm28, ymm8, 210
	vpternlogq ymm28, ymm9, ymm11, 156
	vpternlogq ymm8, ymm10, ymm9, 210
	vpternlogq ymm9, ymm10, ymm11, 198
	add rdx, 64
	cmp rdx, rcx
	jne 21b
ret
.att_syntax
.data
.p2align 6
myrc: .fill 96,8,1
Lrc_keccak_avx512: .fill 64,8,1
Lrc_keccak_zen: .fill 64,8,1
Lkeccak_avx512_bytes1: .fill 8,8,0x0706050403020100
Lkeccak_avx512_bytes7: .fill 8,8,0x0706050403020100
Lkeccak_zen_bytes1: .fill 8,8,0x0706050403020100
Lkeccak_zen_bytes7: .fill 8,8,0x0706050403020100
Lkeccak_zen_late: .fill 64,8,1
Lkeccak_zen_last: .fill 64,8,1
.text
.intel_syntax noprefix
.p2align 6
.globl ux8
ux8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
21:
	vmovdqa64 zmm11, zmm1
	vmovdqa64 zmm12, zmm16
	vmovdqa64 zmm14, zmm18
	vmovdqa64 zmm13, zmm17
	vmovdqa64 zmm10, zmm0
	vpternlogq zmm11, zmm20, zmm22, 150
	vpternlogq zmm14, zmm21, zmm4, 150
	vpternlogq zmm12, zmm2, zmm23, 150
	vpternlogq zmm11, zmm6, zmm29, 150
	vpternlogq zmm14, zmm27, zmm9, 150
	vpternlogq zmm12, zmm7, zmm30, 150
	vprorq zmm15, zmm11, 63
	vpxorq zmm15, zmm15, zmm14
	vpternlogq zmm10, zmm19, zmm5, 150
	vpternlogq zmm13, zmm3, zmm24, 150
	vpternlogq zmm13, zmm26, zmm8, 150
	vpternlogq zmm10, zmm25, zmm28, 150
	vpxorq zmm25, zmm25, zmm15
	vpxorq zmm28, zmm28, zmm15
	vpxorq zmm0, zmm0, zmm15
	vpxorq zmm5, zmm5, zmm15
	vpxorq zmm19, zmm19, zmm15
	vprorq zmm15, zmm12, 63
	vpxorq zmm15, zmm15, zmm10
	vprorq zmm28, zmm28, 46
	vpxorq zmm22, zmm22, zmm15
	vpxorq zmm6, zmm6, zmm15
	vpxorq zmm20, zmm20, zmm15
	vpxorq zmm29, zmm29, zmm15
	vpxorq zmm1, zmm1, zmm15
	vprorq zmm15, zmm13, 63
	vpxorq zmm15, zmm15, zmm11
	vpxorq zmm7, zmm7, zmm15
	vpxorq zmm16, zmm16, zmm15
	vpxorq zmm30, zmm30, zmm15
	vpxorq zmm2, zmm2, zmm15
	vpxorq zmm23, zmm23, zmm15
	vprorq zmm15, zmm14, 63
	vpxorq zmm15, zmm15, zmm12
	vpxorq zmm3, zmm3, zmm15
	vpxorq zmm24, zmm24, zmm15
	vpxorq zmm8, zmm8, zmm15
	vpxorq zmm26, zmm26, zmm15
	vpxorq zmm17, zmm17, zmm15
	vprorq zmm15, zmm10, 63
	vpxorq zmm15, zmm15, zmm13
	vpxorq zmm21, zmm21, zmm15
	vpxorq zmm9, zmm9, zmm15
	vprorq zmm17, zmm17, 36
	vprorq zmm26, zmm26, 43
	vprorq zmm2, zmm2, 58
	vpxorq zmm27, zmm27, zmm15
	vmovdqa64 zmm11, zmm26
	vprorq zmm27, zmm27, 56
	vprorq zmm24, zmm24, 39
	vpxorq zmm4, zmm4, zmm15
	vprorq zmm1, zmm1, 63
	vprorq zmm6, zmm6, 19
	vpxorq zmm18, zmm18, zmm15
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdx]
	vprorq zmm23, zmm23, 21
	vprorq zmm20, zmm20, 20
	vmovdqa64 zmm10, zmm20
	vmovdqa64 zmm20, zmm26
	vprorq zmm5, zmm5, 61
	vprorq zmm21, zmm21, 44
	vprorq zmm9, zmm9, 50
	vprorq zmm30, zmm30, 3
	vmovdqa64 zmm26, zmm9
	vprorq zmm4, zmm4, 25
	vprorq zmm18, zmm18, 37
	vpternlogq zmm20, zmm9, zmm0, 210
	vmovdqa64 zmm13, zmm20
	vprorq zmm3, zmm3, 9
	vprorq zmm16, zmm16, 2
	vpternlogq zmm9, zmm23, zmm11, 156
	vmovdqa64 zmm12, zmm9
	vprorq zmm22, zmm22, 54
	vprorq zmm19, zmm19, 28
	vpternlogq zmm26, zmm0, zmm10, 210
	vmovdqa64 zmm14, zmm26
	vpternlogq zmm0, zmm10, zmm23, 210
	vpternlogq zmm23, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm17
	vmovdqa64 zmm10, zmm6
	vmovdqa64 zmm6, zmm17
	vmovdqa64 zmm17, zmm21
	vpternlogq zmm6, zmm21, zmm5, 210
	vpternlogq zmm21, zmm30, zmm11, 156
	vprorq zmm25, zmm25, 23
	vpternlogq zmm17, zmm5, zmm10, 210
	vpternlogq zmm5, zmm10, zmm30, 210
	vprorq zmm29, zmm29, 62
	vprorq zmm8, zmm8, 8
	vprorq zmm7, zmm7, 49
	vpternlogq zmm30, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm24
	vmovdqa64 zmm10, zmm1
	vmovdqa64 zmm1, zmm24
	vmovdqa64 zmm24, zmm27
	vpternlogq zmm1, zmm27, zmm28, 210
	vpternlogq zmm27, zmm2, zmm11, 156
	vpternlogq zmm24, zmm28, zmm10, 210
	vpternlogq zmm28, zmm10, zmm2, 210
	vpternlogq zmm2, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm22
	vmovdqa64 zmm10, zmm8
	vmovdqa64 zmm8, zmm18
	vpternlogq zmm8, zmm19, zmm22, 210
	vmovdqa64 zmm22, zmm10
	vpternlogq zmm22, zmm18, zmm19, 210
	vpternlogq zmm18, zmm7, zmm10, 156
	vpternlogq zmm19, zmm11, zmm7, 210
	vpternlogq zmm7, zmm11, zmm10, 198
	vmovdqa64 zmm10, zmm29
	vmovdqa64 zmm29, zmm3
	vmovdqa64 zmm11, zmm3
	vmovdqa64 zmm3, zmm4
	vpternlogq zmm3, zmm25, zmm10, 210
	vpternlogq zmm29, zmm4, zmm25, 210
	vpternlogq zmm4, zmm16, zmm11, 156
	vpternlogq zmm25, zmm10, zmm16, 210
	vpternlogq zmm16, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm23
	vpternlogq zmm11, zmm17, zmm27, 150
	vpternlogq zmm11, zmm19, zmm29, 150
	vpternlogq zmm12, zmm5, zmm1, 150
	vpxorq zmm0, zmm0, zmm15
	vmovdqa64 zmm10, zmm0
	vpternlogq zmm14, zmm21, zmm28, 150
	vprorq zmm15, zmm11, 63
	vpxorq zmm15, zmm15, zmm14
	vpternlogq zmm10, zmm6, zmm2, 150
	vpternlogq zmm14, zmm22, zmm16, 150
	vpternlogq zmm13, zmm30, zmm24, 150
	vpternlogq zmm12, zmm7, zmm3, 150
	vpxorq zmm0, zmm0, zmm15
	vpternlogq zmm10, zmm8, zmm4, 150
	vpxorq zmm4, zmm4, zmm15
	vpxorq zmm2, zmm2, zmm15
	vpxorq zmm8, zmm8, zmm15
	vpternlogq zmm13, zmm18, zmm25, 150
	vpxorq zmm6, zmm6, zmm15
	vprorq zmm15, zmm12, 63
	vpxorq zmm15, zmm15, zmm10
	vprorq zmm2, zmm2, 61
	vpxorq zmm27, zmm27, zmm15
	vpxorq zmm29, zmm29, zmm15
	vpxorq zmm19, zmm19, zmm15
	vpxorq zmm17, zmm17, zmm15
	vpxorq zmm23, zmm23, zmm15
	vprorq zmm15, zmm13, 63
	vpxorq zmm15, zmm15, zmm11
	vpxorq zmm1, zmm1, zmm15
	vpxorq zmm9, zmm9, zmm15
	vpxorq zmm5, zmm5, zmm15
	vpxorq zmm7, zmm7, zmm15
	vpxorq zmm3, zmm3, zmm15
	vprorq zmm15, zmm14, 63
	vpxorq zmm15, zmm15, zmm12
	vpxorq zmm20, zmm20, zmm15
	vpxorq zmm24, zmm24, zmm15
	vpxorq zmm25, zmm25, zmm15
	vpxorq zmm30, zmm30, zmm15
	vpxorq zmm18, zmm18, zmm15
	vprorq zmm15, zmm10, 63
	vpxorq zmm15, zmm15, zmm13
	vpxorq zmm16, zmm16, zmm15
	vprorq zmm18, zmm18, 43
	vpxorq zmm21, zmm21, zmm15
	vmovdqa64 zmm11, zmm18
	vprorq zmm16, zmm16, 50
	vprorq zmm1, zmm1, 21
	vpxorq zmm22, zmm22, zmm15
	vpxorq zmm28, zmm28, zmm15
	vprorq zmm17, zmm17, 20
	vprorq zmm5, zmm5, 58
	vmovdqa64 zmm10, zmm17
	vmovdqa64 zmm17, zmm18
	vmovdqa64 zmm18, zmm16
	vprorq zmm20, zmm20, 36
	vprorq zmm3, zmm3, 3
	vpxorq zmm26, zmm26, zmm15
	vprorq zmm24, zmm24, 39
	vprorq zmm22, zmm22, 56
	vpternlogq zmm17, zmm16, zmm0, 210
	vprorq zmm19, zmm19, 19
	vprorq zmm7, zmm7, 49
	vbroadcasti32x4 zmm15, XMMWORD PTR [rdx+32]
	vprorq zmm23, zmm23, 63
	vprorq zmm28, zmm28, 25
	vpternlogq zmm18, zmm0, zmm10, 210
	vpternlogq zmm0, zmm10, zmm1, 210
	vprorq zmm27, zmm27, 54
	vprorq zmm21, zmm21, 44
	vprorq zmm9, zmm9, 2
	vprorq zmm26, zmm26, 37
	vpternlogq zmm16, zmm1, zmm11, 156
	vprorq zmm25, zmm25, 8
	vprorq zmm30, zmm30, 9
	vpxorq zmm0, zmm0, zmm15
	vprorq zmm8, zmm8, 23
	vprorq zmm29, zmm29, 62
	vpternlogq zmm1, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm20
	vmovdqa64 zmm10, zmm19
	vmovdqa64 zmm19, zmm20
	vmovdqa64 zmm20, zmm21
	vprorq zmm4, zmm4, 46
	vprorq zmm6, zmm6, 28
	vpternlogq zmm20, zmm2, zmm10, 210
	vpternlogq zmm19, zmm21, zmm2, 210
	vpternlogq zmm2, zmm10, zmm3, 210
	vpternlogq zmm21, zmm3, zmm11, 156
	vpternlogq zmm3, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm24
	vmovdqa64 zmm10, zmm23
	vmovdqa64 zmm23, zmm24
	vmovdqa64 zmm24, zmm22
	vpternlogq zmm23, zmm22, zmm4, 210
	vpternlogq zmm22, zmm5, zmm11, 156
	vpternlogq zmm24, zmm4, zmm10, 210
	vpternlogq zmm4, zmm10, zmm5, 210
	vpternlogq zmm5, zmm10, zmm11, 198
	vmovdqa64 zmm11, zmm27
	vmovdqa64 zmm10, zmm25
	vmovdqa64 zmm25, zmm26
	vpternlogq zmm25, zmm6, zmm27, 210
	vmovdqa64 zmm27, zmm10
	vpternlogq zmm27, zmm26, zmm6, 210
	vpternlogq zmm6, zmm11, zmm7, 210
	vpternlogq zmm26, zmm7, zmm10, 156
	vpternlogq zmm7, zmm11, zmm10, 198
	vmovdqa64 zmm11, zmm30
	vmovdqa64 zmm10, zmm29
	vmovdqa64 zmm29, zmm30
	vmovdqa64 zmm30, zmm28
	vpternlogq zmm30, zmm8, zmm10, 210
	vpternlogq zmm29, zmm28, zmm8, 210
	vpternlogq zmm28, zmm9, zmm11, 156
	vpternlogq zmm8, zmm10, zmm9, 210
	vpternlogq zmm9, zmm10, zmm11, 198
	add rdx, 64
	cmp rdx, rcx
	jne 21b
ret
.p2align 6
.globl ux4
ux4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
21:
	vmovdqa64 ymm11, ymm1
	vmovdqa64 ymm12, ymm16
	vmovdqa64 ymm14, ymm18
	vmovdqa64 ymm13, ymm17
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm11, ymm20, ymm22, 150
	vpternlogq ymm14, ymm21, ymm4, 150
	vpternlogq ymm12, ymm2, ymm23, 150
	vpternlogq ymm11, ymm6, ymm29, 150
	vpternlogq ymm14, ymm27, ymm9, 150
	vpternlogq ymm12, ymm7, ymm30, 150
	vprorq ymm15, ymm11, 63
	vpxorq ymm15, ymm15, ymm14
	vpternlogq ymm10, ymm19, ymm5, 150
	vpternlogq ymm13, ymm3, ymm24, 150
	vpternlogq ymm13, ymm26, ymm8, 150
	vpternlogq ymm10, ymm25, ymm28, 150
	vpxorq ymm25, ymm25, ymm15
	vpxorq ymm28, ymm28, ymm15
	vpxorq ymm0, ymm0, ymm15
	vpxorq ymm5, ymm5, ymm15
	vpxorq ymm19, ymm19, ymm15
	vprorq ymm15, ymm12, 63
	vpxorq ymm15, ymm15, ymm10
	vprorq ymm28, ymm28, 46
	vpxorq ymm22, ymm22, ymm15
	vpxorq ymm6, ymm6, ymm15
	vpxorq ymm20, ymm20, ymm15
	vpxorq ymm29, ymm29, ymm15
	vpxorq ymm1, ymm1, ymm15
	vprorq ymm15, ymm13, 63
	vpxorq ymm15, ymm15, ymm11
	vpxorq ymm7, ymm7, ymm15
	vpxorq ymm16, ymm16, ymm15
	vpxorq ymm30, ymm30, ymm15
	vpxorq ymm2, ymm2, ymm15
	vpxorq ymm23, ymm23, ymm15
	vprorq ymm15, ymm14, 63
	vpxorq ymm15, ymm15, ymm12
	vpxorq ymm3, ymm3, ymm15
	vpxorq ymm24, ymm24, ymm15
	vpxorq ymm8, ymm8, ymm15
	vpxorq ymm26, ymm26, ymm15
	vpxorq ymm17, ymm17, ymm15
	vprorq ymm15, ymm10, 63
	vpxorq ymm15, ymm15, ymm13
	vpxorq ymm21, ymm21, ymm15
	vpxorq ymm9, ymm9, ymm15
	vprorq ymm17, ymm17, 36
	vprorq ymm26, ymm26, 43
	vprorq ymm2, ymm2, 58
	vpxorq ymm27, ymm27, ymm15
	vmovdqa64 ymm11, ymm26
	vprorq ymm27, ymm27, 56
	vprorq ymm24, ymm24, 39
	vpxorq ymm4, ymm4, ymm15
	vprorq ymm1, ymm1, 63
	vprorq ymm6, ymm6, 19
	vpxorq ymm18, ymm18, ymm15
	vmovdqu64 ymm15, YMMWORD PTR [rdx]
	vprorq ymm23, ymm23, 21
	vprorq ymm20, ymm20, 20
	vmovdqa64 ymm10, ymm20
	vmovdqa64 ymm20, ymm26
	vprorq ymm5, ymm5, 61
	vprorq ymm21, ymm21, 44
	vprorq ymm9, ymm9, 50
	vprorq ymm30, ymm30, 3
	vmovdqa64 ymm26, ymm9
	vprorq ymm4, ymm4, 25
	vprorq ymm18, ymm18, 37
	vpternlogq ymm20, ymm9, ymm0, 210
	vmovdqa64 ymm13, ymm20
	vprorq ymm3, ymm3, 9
	vprorq ymm16, ymm16, 2
	vpternlogq ymm9, ymm23, ymm11, 156
	vmovdqa64 ymm12, ymm9
	vprorq ymm22, ymm22, 54
	vprorq ymm19, ymm19, 28
	vpternlogq ymm26, ymm0, ymm10, 210
	vmovdqa64 ymm14, ymm26
	vpternlogq ymm0, ymm10, ymm23, 210
	vpternlogq ymm23, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm17
	vmovdqa64 ymm10, ymm6
	vmovdqa64 ymm6, ymm17
	vmovdqa64 ymm17, ymm21
	vpternlogq ymm6, ymm21, ymm5, 210
	vpternlogq ymm21, ymm30, ymm11, 156
	vprorq ymm25, ymm25, 23
	vpternlogq ymm17, ymm5, ymm10, 210
	vpternlogq ymm5, ymm10, ymm30, 210
	vprorq ymm29, ymm29, 62
	vprorq ymm8, ymm8, 8
	vprorq ymm7, ymm7, 49
	vpternlogq ymm30, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm24
	vmovdqa64 ymm10, ymm1
	vmovdqa64 ymm1, ymm24
	vmovdqa64 ymm24, ymm27
	vpternlogq ymm1, ymm27, ymm28, 210
	vpternlogq ymm27, ymm2, ymm11, 156
	vpternlogq ymm24, ymm28, ymm10, 210
	vpternlogq ymm28, ymm10, ymm2, 210
	vpternlogq ymm2, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm22
	vmovdqa64 ymm10, ymm8
	vmovdqa64 ymm8, ymm18
	vpternlogq ymm8, ymm19, ymm22, 210
	vmovdqa64 ymm22, ymm10
	vpternlogq ymm22, ymm18, ymm19, 210
	vpternlogq ymm18, ymm7, ymm10, 156
	vpternlogq ymm19, ymm11, ymm7, 210
	vpternlogq ymm7, ymm11, ymm10, 198
	vmovdqa64 ymm10, ymm29
	vmovdqa64 ymm29, ymm3
	vmovdqa64 ymm11, ymm3
	vmovdqa64 ymm3, ymm4
	vpternlogq ymm3, ymm25, ymm10, 210
	vpternlogq ymm29, ymm4, ymm25, 210
	vpternlogq ymm4, ymm16, ymm11, 156
	vpternlogq ymm25, ymm10, ymm16, 210
	vpternlogq ymm16, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm23
	vpternlogq ymm11, ymm17, ymm27, 150
	vpternlogq ymm11, ymm19, ymm29, 150
	vpternlogq ymm12, ymm5, ymm1, 150
	vpxorq ymm0, ymm0, ymm15
	vmovdqa64 ymm10, ymm0
	vpternlogq ymm14, ymm21, ymm28, 150
	vprorq ymm15, ymm11, 63
	vpxorq ymm15, ymm15, ymm14
	vpternlogq ymm10, ymm6, ymm2, 150
	vpternlogq ymm14, ymm22, ymm16, 150
	vpternlogq ymm13, ymm30, ymm24, 150
	vpternlogq ymm12, ymm7, ymm3, 150
	vpxorq ymm0, ymm0, ymm15
	vpternlogq ymm10, ymm8, ymm4, 150
	vpxorq ymm4, ymm4, ymm15
	vpxorq ymm2, ymm2, ymm15
	vpxorq ymm8, ymm8, ymm15
	vpternlogq ymm13, ymm18, ymm25, 150
	vpxorq ymm6, ymm6, ymm15
	vprorq ymm15, ymm12, 63
	vpxorq ymm15, ymm15, ymm10
	vprorq ymm2, ymm2, 61
	vpxorq ymm27, ymm27, ymm15
	vpxorq ymm29, ymm29, ymm15
	vpxorq ymm19, ymm19, ymm15
	vpxorq ymm17, ymm17, ymm15
	vpxorq ymm23, ymm23, ymm15
	vprorq ymm15, ymm13, 63
	vpxorq ymm15, ymm15, ymm11
	vpxorq ymm1, ymm1, ymm15
	vpxorq ymm9, ymm9, ymm15
	vpxorq ymm5, ymm5, ymm15
	vpxorq ymm7, ymm7, ymm15
	vpxorq ymm3, ymm3, ymm15
	vprorq ymm15, ymm14, 63
	vpxorq ymm15, ymm15, ymm12
	vpxorq ymm20, ymm20, ymm15
	vpxorq ymm24, ymm24, ymm15
	vpxorq ymm25, ymm25, ymm15
	vpxorq ymm30, ymm30, ymm15
	vpxorq ymm18, ymm18, ymm15
	vprorq ymm15, ymm10, 63
	vpxorq ymm15, ymm15, ymm13
	vpxorq ymm16, ymm16, ymm15
	vprorq ymm18, ymm18, 43
	vpxorq ymm21, ymm21, ymm15
	vmovdqa64 ymm11, ymm18
	vprorq ymm16, ymm16, 50
	vprorq ymm1, ymm1, 21
	vpxorq ymm22, ymm22, ymm15
	vpxorq ymm28, ymm28, ymm15
	vprorq ymm17, ymm17, 20
	vprorq ymm5, ymm5, 58
	vmovdqa64 ymm10, ymm17
	vmovdqa64 ymm17, ymm18
	vmovdqa64 ymm18, ymm16
	vprorq ymm20, ymm20, 36
	vprorq ymm3, ymm3, 3
	vpxorq ymm26, ymm26, ymm15
	vprorq ymm24, ymm24, 39
	vprorq ymm22, ymm22, 56
	vpternlogq ymm17, ymm16, ymm0, 210
	vprorq ymm19, ymm19, 19
	vprorq ymm7, ymm7, 49
	vmovdqu64 ymm15, YMMWORD PTR [rdx+32]
	vprorq ymm23, ymm23, 63
	vprorq ymm28, ymm28, 25
	vpternlogq ymm18, ymm0, ymm10, 210
	vpternlogq ymm0, ymm10, ymm1, 210
	vprorq ymm27, ymm27, 54
	vprorq ymm21, ymm21, 44
	vprorq ymm9, ymm9, 2
	vprorq ymm26, ymm26, 37
	vpternlogq ymm16, ymm1, ymm11, 156
	vprorq ymm25, ymm25, 8
	vprorq ymm30, ymm30, 9
	vpxorq ymm0, ymm0, ymm15
	vprorq ymm8, ymm8, 23
	vprorq ymm29, ymm29, 62
	vpternlogq ymm1, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm20
	vmovdqa64 ymm10, ymm19
	vmovdqa64 ymm19, ymm20
	vmovdqa64 ymm20, ymm21
	vprorq ymm4, ymm4, 46
	vprorq ymm6, ymm6, 28
	vpternlogq ymm20, ymm2, ymm10, 210
	vpternlogq ymm19, ymm21, ymm2, 210
	vpternlogq ymm2, ymm10, ymm3, 210
	vpternlogq ymm21, ymm3, ymm11, 156
	vpternlogq ymm3, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm24
	vmovdqa64 ymm10, ymm23
	vmovdqa64 ymm23, ymm24
	vmovdqa64 ymm24, ymm22
	vpternlogq ymm23, ymm22, ymm4, 210
	vpternlogq ymm22, ymm5, ymm11, 156
	vpternlogq ymm24, ymm4, ymm10, 210
	vpternlogq ymm4, ymm10, ymm5, 210
	vpternlogq ymm5, ymm10, ymm11, 198
	vmovdqa64 ymm11, ymm27
	vmovdqa64 ymm10, ymm25
	vmovdqa64 ymm25, ymm26
	vpternlogq ymm25, ymm6, ymm27, 210
	vmovdqa64 ymm27, ymm10
	vpternlogq ymm27, ymm26, ymm6, 210
	vpternlogq ymm6, ymm11, ymm7, 210
	vpternlogq ymm26, ymm7, ymm10, 156
	vpternlogq ymm7, ymm11, ymm10, 198
	vmovdqa64 ymm11, ymm30
	vmovdqa64 ymm10, ymm29
	vmovdqa64 ymm29, ymm30
	vmovdqa64 ymm30, ymm28
	vpternlogq ymm30, ymm8, ymm10, 210
	vpternlogq ymm29, ymm28, ymm8, 210
	vpternlogq ymm28, ymm9, ymm11, 156
	vpternlogq ymm8, ymm10, ymm9, 210
	vpternlogq ymm9, ymm10, ymm11, 198
	add rdx, 64
	cmp rdx, rcx
	jne 21b
ret
.att_syntax
.text
.intel_syntax noprefix
.p2align 6
.globl a0w8
a0w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm31,zmm0
vmovdqa64 zmm13,zmm1
vpternlogq zmm31,zmm19,zmm5,150
vpternlogq zmm31,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vmovdqa64 zmm12,zmm18
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm14,zmm3,zmm24,150
vpternlogq zmm14,zmm26,zmm8,150
vmovdqa64 zmm11,zmm16
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm10,zmm11,63
vpternlogq zmm20,zmm31,zmm10,150
vpternlogq zmm1,zmm31,zmm10,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm31,zmm10,150
vpternlogq zmm22,zmm31,zmm10,150
vpternlogq zmm6,zmm31,zmm10,150
vprorq zmm10,zmm31,63
vprorq zmm31,zmm12,63
vpternlogq zmm3,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm21,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm27,zmm14,zmm10,150
vpternlogq zmm18,zmm14,zmm10,150
vprorq zmm10,zmm14,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm2,zmm13,zmm10,150
vprorq zmm14,zmm13,63
vpternlogq zmm28,zmm12,zmm14,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm7,zmm13,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm0,zmm12,zmm14,150
vprorq zmm31,zmm20,20
vpternlogq zmm16,zmm13,zmm10,150
vpternlogq zmm23,zmm13,zmm10,150
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vprorq zmm9,zmm23,21
vmovdqa64 zmm23,zmm31
vpternlogq zmm30,zmm13,zmm10,150
vprorq zmm10,zmm6,19
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm21,zmm30,3
vpternlogq zmm5,zmm12,zmm14,150
vprorq zmm5,zmm5,61
vprorq zmm13,zmm1,63
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm25,zmm12,zmm14,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vpternlogq zmm19,zmm12,zmm14,150
vprorq zmm14,zmm22,54
vmovdqa64 zmm11,zmm9
vpternlogq zmm23,zmm9,zmm20,0xd2
vprorq zmm22,zmm8,8
vprorq zmm8,zmm18,37
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm2,zmm13
vpternlogq zmm2,zmm27,zmm1,0xd2
vmovdqa64 zmm12,zmm21
vpternlogq zmm26,zmm0,zmm31,0xd2
vpternlogq zmm0,zmm31,zmm11,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vpxorq zmm0,zmm0,zmm15
vmovdqa64 zmm30,zmm10
vprorq zmm28,zmm28,46
vprorq zmm31,zmm29,62
vprorq zmm18,zmm7,49
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vprorq zmm29,zmm3,9
vpternlogq zmm6,zmm17,zmm5,0xd2
vmovdqa64 zmm7,zmm27
vprorq zmm19,zmm19,28
vprorq zmm3,zmm4,25
vprorq zmm4,zmm16,2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm17,zmm5,zmm10,0xd2
vmovdqa64 zmm11,zmm18
vpternlogq zmm24,zmm28,zmm13,0xd2
vpternlogq zmm28,zmm13,zmm7,0xd2
vmovdqa64 zmm13,zmm23
vmovdqa64 zmm16,zmm31
vpternlogq zmm5,zmm10,zmm12,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm10,zmm6,zmm2,150
vmovdqa64 zmm7,zmm14
vpternlogq zmm13,zmm17,zmm27,150
vmovdqa64 zmm12,zmm4
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm14,0xd2
vpternlogq zmm19,zmm14,zmm11,0xd2
vmovdqa64 zmm14,zmm20
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm4,zmm29,zmm3,0xd2
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm31,0xd2
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm14,zmm30,zmm24,150
vpternlogq zmm25,zmm31,zmm12,0xd2
vpternlogq zmm13,zmm19,zmm29,150
vmovdqa64 zmm12,zmm26
vmovdqa64 zmm11,zmm9
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm11,zmm5,zmm1,150
vpternlogq zmm11,zmm7,zmm3,150
vprorq zmm31,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm17,zmm10,zmm31,150
vpternlogq zmm27,zmm10,zmm31,150
vpternlogq zmm19,zmm10,zmm31,150
vpternlogq zmm23,zmm10,zmm31,150
vpternlogq zmm29,zmm10,zmm31,150
vprorq zmm31,zmm12,63
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm14,63
vprorq zmm11,zmm13,63
vpternlogq zmm3,zmm13,zmm31,150
vpternlogq zmm6,zmm12,zmm11,150
vpternlogq zmm0,zmm12,zmm11,150
vpternlogq zmm4,zmm12,zmm11,150
vpternlogq zmm2,zmm12,zmm11,150
vpternlogq zmm8,zmm12,zmm11,150
vprorq zmm12,zmm10,63
vprorq zmm10,zmm19,19
vpternlogq zmm21,zmm14,zmm12,150
vprorq zmm11,zmm17,20
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm2,zmm2,61
vpternlogq zmm16,zmm14,zmm12,150
vprorq zmm21,zmm3,3
vpternlogq zmm22,zmm14,zmm12,150
vmovdqa64 zmm3,zmm10
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm26,zmm14,zmm12,150
vpternlogq zmm7,zmm13,zmm31,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vprorq zmm4,zmm4,46
vpternlogq zmm1,zmm13,zmm31,150
vpternlogq zmm5,zmm13,zmm31,150
vprorq zmm16,zmm1,21
vpternlogq zmm28,zmm14,zmm12,150
vprorq zmm14,zmm27,54
vprorq zmm6,zmm6,28
vpternlogq zmm9,zmm13,zmm31,150
vprorq zmm13,zmm23,63
vmovdqa64 zmm1,zmm11
vprorq zmm23,zmm24,39
vprorq zmm8,zmm8,23
vpternlogq zmm1,zmm16,zmm17,0xd2
vprorq zmm24,zmm22,56
vprorq zmm22,zmm5,58
vprorq zmm12,zmm29,62
vprorq zmm29,zmm30,9
vmovdqa64 zmm31,zmm21
vprorq zmm30,zmm28,25
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm12
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vmovdqa64 zmm5,zmm16
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm11,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vpternlogq zmm0,zmm11,zmm5,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vmovdqa64 zmm5,zmm13
vpternlogq zmm5,zmm22,zmm23,0xd2
vpternlogq zmm2,zmm10,zmm31,0xd2
vmovdqa64 zmm10,zmm22
vprorq zmm27,zmm25,8
vprorq zmm25,zmm26,37
vprorq zmm26,zmm7,49
vmovdqa64 zmm7,zmm14
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vpternlogq zmm24,zmm4,zmm13,0xd2
vmovdqa64 zmm31,zmm26
vmovdqa64 zmm11,zmm28
vpternlogq zmm26,zmm27,zmm25,0xd2
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm4,zmm13,zmm10,0xd2
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm6,zmm14,zmm31,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm30,zmm8,zmm12,0xd2
vpternlogq zmm8,zmm12,zmm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a3w8
a3w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm31,zmm0
vmovdqa64 zmm13,zmm1
vpternlogq zmm31,zmm19,zmm5,150
vpternlogq zmm31,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vmovdqa64 zmm12,zmm18
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm14,zmm3,zmm24,150
vpternlogq zmm14,zmm26,zmm8,150
vmovdqa64 zmm11,zmm16
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm10,zmm11,63
vpternlogq zmm20,zmm31,zmm10,150
vpternlogq zmm1,zmm31,zmm10,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm31,zmm10,150
vpternlogq zmm22,zmm31,zmm10,150
vpternlogq zmm6,zmm31,zmm10,150
vprorq zmm10,zmm31,63
vprorq zmm31,zmm12,63
vpternlogq zmm3,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm21,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm27,zmm14,zmm10,150
vpternlogq zmm18,zmm14,zmm10,150
vprorq zmm10,zmm14,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm2,zmm13,zmm10,150
vprorq zmm14,zmm13,63
vpternlogq zmm28,zmm12,zmm14,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm7,zmm13,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm0,zmm12,zmm14,150
vprorq zmm31,zmm20,20
vpternlogq zmm16,zmm13,zmm10,150
vpternlogq zmm23,zmm13,zmm10,150
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vprorq zmm9,zmm23,21
vmovdqa64 zmm23,zmm31
vpternlogq zmm30,zmm13,zmm10,150
vprorq zmm10,zmm6,19
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm21,zmm30,3
vpternlogq zmm5,zmm12,zmm14,150
vprorq zmm5,zmm5,61
vprorq zmm13,zmm1,63
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm25,zmm12,zmm14,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vpternlogq zmm19,zmm12,zmm14,150
vprorq zmm14,zmm22,54
vmovdqa64 zmm11,zmm9
vpternlogq zmm23,zmm9,zmm20,0xd2
vprorq zmm22,zmm8,8
vprorq zmm8,zmm18,37
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm2,zmm13
vpternlogq zmm2,zmm27,zmm1,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vmovdqa64 zmm12,zmm21
vpternlogq zmm26,zmm0,zmm31,0xd2
vpternlogq zmm0,zmm31,zmm11,0xd2
vpxorq zmm0,zmm0,zmm15
vmovdqa64 zmm30,zmm10
vprorq zmm28,zmm28,46
vprorq zmm31,zmm29,62
vprorq zmm18,zmm7,49
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vprorq zmm29,zmm3,9
vpternlogq zmm6,zmm17,zmm5,0xd2
vmovdqa64 zmm7,zmm27
vprorq zmm19,zmm19,28
vprorq zmm3,zmm4,25
vprorq zmm4,zmm16,2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm17,zmm5,zmm10,0xd2
vmovdqa64 zmm11,zmm18
vpternlogq zmm24,zmm28,zmm13,0xd2
vpternlogq zmm28,zmm13,zmm7,0xd2
vmovdqa64 zmm13,zmm23
vmovdqa64 zmm16,zmm31
vpternlogq zmm5,zmm10,zmm12,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm10,zmm6,zmm2,150
vmovdqa64 zmm7,zmm14
vpternlogq zmm13,zmm17,zmm27,150
vmovdqa64 zmm12,zmm4
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm14,0xd2
vpternlogq zmm19,zmm14,zmm11,0xd2
vmovdqa64 zmm14,zmm20
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm4,zmm29,zmm3,0xd2
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm31,0xd2
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm14,zmm30,zmm24,150
vpternlogq zmm25,zmm31,zmm12,0xd2
vpternlogq zmm13,zmm19,zmm29,150
vmovdqa64 zmm12,zmm26
vmovdqa64 zmm11,zmm9
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm11,zmm5,zmm1,150
vpternlogq zmm11,zmm7,zmm3,150
vprorq zmm31,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm17,zmm10,zmm31,150
vpternlogq zmm27,zmm10,zmm31,150
vpternlogq zmm19,zmm10,zmm31,150
vpternlogq zmm23,zmm10,zmm31,150
vpternlogq zmm29,zmm10,zmm31,150
vprorq zmm31,zmm12,63
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm14,63
vprorq zmm11,zmm13,63
vpternlogq zmm3,zmm13,zmm31,150
vpternlogq zmm6,zmm12,zmm11,150
vpternlogq zmm0,zmm12,zmm11,150
vpternlogq zmm4,zmm12,zmm11,150
vpternlogq zmm2,zmm12,zmm11,150
vpternlogq zmm8,zmm12,zmm11,150
vprorq zmm12,zmm10,63
vprorq zmm10,zmm19,19
vpternlogq zmm21,zmm14,zmm12,150
vprorq zmm11,zmm17,20
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm2,zmm2,61
vpternlogq zmm16,zmm14,zmm12,150
vprorq zmm21,zmm3,3
vpternlogq zmm22,zmm14,zmm12,150
vmovdqa64 zmm3,zmm10
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm26,zmm14,zmm12,150
vpternlogq zmm7,zmm13,zmm31,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vprorq zmm4,zmm4,46
vpternlogq zmm1,zmm13,zmm31,150
vpternlogq zmm5,zmm13,zmm31,150
vprorq zmm16,zmm1,21
vpternlogq zmm28,zmm14,zmm12,150
vprorq zmm14,zmm27,54
vprorq zmm6,zmm6,28
vpternlogq zmm9,zmm13,zmm31,150
vprorq zmm13,zmm23,63
vmovdqa64 zmm1,zmm11
vprorq zmm23,zmm24,39
vprorq zmm8,zmm8,23
vpternlogq zmm1,zmm16,zmm17,0xd2
vprorq zmm24,zmm22,56
vprorq zmm22,zmm5,58
vprorq zmm12,zmm29,62
vprorq zmm29,zmm30,9
vmovdqa64 zmm31,zmm21
vprorq zmm30,zmm28,25
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm12
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vmovdqa64 zmm5,zmm16
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm11,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vpternlogq zmm0,zmm11,zmm5,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vmovdqa64 zmm5,zmm13
vpternlogq zmm5,zmm22,zmm23,0xd2
vpternlogq zmm2,zmm10,zmm31,0xd2
vmovdqa64 zmm10,zmm22
vprorq zmm27,zmm25,8
vprorq zmm25,zmm26,37
vprorq zmm26,zmm7,49
vmovdqa64 zmm7,zmm14
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vpternlogq zmm24,zmm4,zmm13,0xd2
vmovdqa64 zmm31,zmm26
vmovdqa64 zmm11,zmm28
vpternlogq zmm26,zmm27,zmm25,0xd2
vpternlogq zmm27,zmm25,zmm6,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vpternlogq zmm4,zmm13,zmm10,0xd2
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm6,zmm14,zmm31,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm30,zmm8,zmm12,0xd2
vpternlogq zmm8,zmm12,zmm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a8w8
a8w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm31,zmm0
vmovdqa64 zmm13,zmm1
vpternlogq zmm31,zmm19,zmm5,150
vpternlogq zmm31,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vmovdqa64 zmm12,zmm18
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm14,zmm3,zmm24,150
vpternlogq zmm14,zmm26,zmm8,150
vmovdqa64 zmm11,zmm16
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm10,zmm11,63
vpternlogq zmm20,zmm31,zmm10,150
vpternlogq zmm1,zmm31,zmm10,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm31,zmm10,150
vpternlogq zmm22,zmm31,zmm10,150
vpternlogq zmm6,zmm31,zmm10,150
vprorq zmm10,zmm31,63
vprorq zmm31,zmm12,63
vpternlogq zmm3,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm21,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm27,zmm14,zmm10,150
vpternlogq zmm18,zmm14,zmm10,150
vprorq zmm10,zmm14,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm2,zmm13,zmm10,150
vprorq zmm14,zmm13,63
vpternlogq zmm28,zmm12,zmm14,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm7,zmm13,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm0,zmm12,zmm14,150
vprorq zmm31,zmm20,20
vpternlogq zmm16,zmm13,zmm10,150
vpternlogq zmm23,zmm13,zmm10,150
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vprorq zmm9,zmm23,21
vmovdqa64 zmm23,zmm31
vpternlogq zmm30,zmm13,zmm10,150
vprorq zmm10,zmm6,19
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm21,zmm30,3
vpternlogq zmm5,zmm12,zmm14,150
vprorq zmm5,zmm5,61
vprorq zmm13,zmm1,63
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm25,zmm12,zmm14,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vpternlogq zmm19,zmm12,zmm14,150
vprorq zmm14,zmm22,54
vmovdqa64 zmm11,zmm9
vpternlogq zmm23,zmm9,zmm20,0xd2
vprorq zmm22,zmm8,8
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vprorq zmm8,zmm18,37
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm2,zmm13
vpternlogq zmm2,zmm27,zmm1,0xd2
vmovdqa64 zmm12,zmm21
vpternlogq zmm26,zmm0,zmm31,0xd2
vpternlogq zmm0,zmm31,zmm11,0xd2
vpxorq zmm0,zmm0,zmm15
vmovdqa64 zmm30,zmm10
vprorq zmm28,zmm28,46
vprorq zmm31,zmm29,62
vprorq zmm18,zmm7,49
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vprorq zmm29,zmm3,9
vpternlogq zmm6,zmm17,zmm5,0xd2
vmovdqa64 zmm7,zmm27
vprorq zmm19,zmm19,28
vprorq zmm3,zmm4,25
vprorq zmm4,zmm16,2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm17,zmm5,zmm10,0xd2
vmovdqa64 zmm11,zmm18
vpternlogq zmm24,zmm28,zmm13,0xd2
vpternlogq zmm28,zmm13,zmm7,0xd2
vmovdqa64 zmm13,zmm23
vmovdqa64 zmm16,zmm31
vpternlogq zmm5,zmm10,zmm12,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm10,zmm6,zmm2,150
vmovdqa64 zmm7,zmm14
vpternlogq zmm13,zmm17,zmm27,150
vmovdqa64 zmm12,zmm4
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm14,0xd2
vpternlogq zmm19,zmm14,zmm11,0xd2
vmovdqa64 zmm14,zmm20
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm4,zmm29,zmm3,0xd2
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm31,0xd2
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm14,zmm30,zmm24,150
vpternlogq zmm25,zmm31,zmm12,0xd2
vpternlogq zmm13,zmm19,zmm29,150
vmovdqa64 zmm12,zmm26
vmovdqa64 zmm11,zmm9
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm11,zmm5,zmm1,150
vpternlogq zmm11,zmm7,zmm3,150
vprorq zmm31,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm17,zmm10,zmm31,150
vpternlogq zmm27,zmm10,zmm31,150
vpternlogq zmm19,zmm10,zmm31,150
vpternlogq zmm23,zmm10,zmm31,150
vpternlogq zmm29,zmm10,zmm31,150
vprorq zmm31,zmm12,63
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm14,63
vprorq zmm11,zmm13,63
vpternlogq zmm3,zmm13,zmm31,150
vpternlogq zmm6,zmm12,zmm11,150
vpternlogq zmm0,zmm12,zmm11,150
vpternlogq zmm4,zmm12,zmm11,150
vpternlogq zmm2,zmm12,zmm11,150
vpternlogq zmm8,zmm12,zmm11,150
vprorq zmm12,zmm10,63
vprorq zmm10,zmm19,19
vpternlogq zmm21,zmm14,zmm12,150
vprorq zmm11,zmm17,20
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm2,zmm2,61
vpternlogq zmm16,zmm14,zmm12,150
vprorq zmm21,zmm3,3
vpternlogq zmm22,zmm14,zmm12,150
vmovdqa64 zmm3,zmm10
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm26,zmm14,zmm12,150
vpternlogq zmm7,zmm13,zmm31,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vprorq zmm4,zmm4,46
vpternlogq zmm1,zmm13,zmm31,150
vpternlogq zmm5,zmm13,zmm31,150
vprorq zmm16,zmm1,21
vpternlogq zmm28,zmm14,zmm12,150
vprorq zmm14,zmm27,54
vprorq zmm6,zmm6,28
vpternlogq zmm9,zmm13,zmm31,150
vprorq zmm13,zmm23,63
vmovdqa64 zmm1,zmm11
vprorq zmm23,zmm24,39
vprorq zmm8,zmm8,23
vpternlogq zmm1,zmm16,zmm17,0xd2
vprorq zmm24,zmm22,56
vprorq zmm22,zmm5,58
vprorq zmm12,zmm29,62
vprorq zmm29,zmm30,9
vmovdqa64 zmm31,zmm21
vprorq zmm30,zmm28,25
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm12
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vmovdqa64 zmm5,zmm16
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm11,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vpternlogq zmm0,zmm11,zmm5,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vmovdqa64 zmm5,zmm13
vpternlogq zmm5,zmm22,zmm23,0xd2
vpternlogq zmm2,zmm10,zmm31,0xd2
vmovdqa64 zmm10,zmm22
vprorq zmm27,zmm25,8
vprorq zmm25,zmm26,37
vprorq zmm26,zmm7,49
vmovdqa64 zmm7,zmm14
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vpternlogq zmm24,zmm4,zmm13,0xd2
vmovdqa64 zmm31,zmm26
vmovdqa64 zmm11,zmm28
vpternlogq zmm26,zmm27,zmm25,0xd2
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm4,zmm13,zmm10,0xd2
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm6,zmm14,zmm31,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm30,zmm8,zmm12,0xd2
vpternlogq zmm8,zmm12,zmm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a15w8
a15w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm31,zmm0
vmovdqa64 zmm13,zmm1
vpternlogq zmm31,zmm19,zmm5,150
vpternlogq zmm31,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vmovdqa64 zmm12,zmm18
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm14,zmm3,zmm24,150
vpternlogq zmm14,zmm26,zmm8,150
vmovdqa64 zmm11,zmm16
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm10,zmm11,63
vpternlogq zmm20,zmm31,zmm10,150
vpternlogq zmm1,zmm31,zmm10,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm31,zmm10,150
vpternlogq zmm22,zmm31,zmm10,150
vpternlogq zmm6,zmm31,zmm10,150
vprorq zmm10,zmm31,63
vprorq zmm31,zmm12,63
vpternlogq zmm3,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm21,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm27,zmm14,zmm10,150
vpternlogq zmm18,zmm14,zmm10,150
vprorq zmm10,zmm14,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm2,zmm13,zmm10,150
vprorq zmm14,zmm13,63
vpternlogq zmm28,zmm12,zmm14,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm7,zmm13,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm0,zmm12,zmm14,150
vprorq zmm31,zmm20,20
vpternlogq zmm16,zmm13,zmm10,150
vpternlogq zmm23,zmm13,zmm10,150
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vprorq zmm9,zmm23,21
vmovdqa64 zmm23,zmm31
vpternlogq zmm30,zmm13,zmm10,150
vprorq zmm10,zmm6,19
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm21,zmm30,3
vpternlogq zmm5,zmm12,zmm14,150
vprorq zmm5,zmm5,61
vprorq zmm13,zmm1,63
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm25,zmm12,zmm14,150
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vpternlogq zmm19,zmm12,zmm14,150
vprorq zmm14,zmm22,54
vmovdqa64 zmm11,zmm9
vpternlogq zmm23,zmm9,zmm20,0xd2
vprorq zmm22,zmm8,8
vprorq zmm8,zmm18,37
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm2,zmm13
vpternlogq zmm2,zmm27,zmm1,0xd2
vmovdqa64 zmm12,zmm21
vpternlogq zmm26,zmm0,zmm31,0xd2
vpternlogq zmm0,zmm31,zmm11,0xd2
vpxorq zmm0,zmm0,zmm15
vmovdqa64 zmm30,zmm10
vprorq zmm28,zmm28,46
vprorq zmm31,zmm29,62
vprorq zmm18,zmm7,49
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vprorq zmm29,zmm3,9
vpternlogq zmm6,zmm17,zmm5,0xd2
vmovdqa64 zmm7,zmm27
vprorq zmm19,zmm19,28
vprorq zmm3,zmm4,25
vprorq zmm4,zmm16,2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm17,zmm5,zmm10,0xd2
vmovdqa64 zmm11,zmm18
vpternlogq zmm24,zmm28,zmm13,0xd2
vpternlogq zmm28,zmm13,zmm7,0xd2
vmovdqa64 zmm13,zmm23
vmovdqa64 zmm16,zmm31
vpternlogq zmm5,zmm10,zmm12,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm10,zmm6,zmm2,150
vmovdqa64 zmm7,zmm14
vpternlogq zmm13,zmm17,zmm27,150
vmovdqa64 zmm12,zmm4
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm14,0xd2
vpternlogq zmm19,zmm14,zmm11,0xd2
vmovdqa64 zmm14,zmm20
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm4,zmm29,zmm3,0xd2
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm31,0xd2
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm14,zmm30,zmm24,150
vpternlogq zmm25,zmm31,zmm12,0xd2
vpternlogq zmm13,zmm19,zmm29,150
vmovdqa64 zmm12,zmm26
vmovdqa64 zmm11,zmm9
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm11,zmm5,zmm1,150
vpternlogq zmm11,zmm7,zmm3,150
vprorq zmm31,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm17,zmm10,zmm31,150
vpternlogq zmm27,zmm10,zmm31,150
vpternlogq zmm19,zmm10,zmm31,150
vpternlogq zmm23,zmm10,zmm31,150
vpternlogq zmm29,zmm10,zmm31,150
vprorq zmm31,zmm12,63
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm14,63
vprorq zmm11,zmm13,63
vpternlogq zmm3,zmm13,zmm31,150
vpternlogq zmm6,zmm12,zmm11,150
vpternlogq zmm0,zmm12,zmm11,150
vpternlogq zmm4,zmm12,zmm11,150
vpternlogq zmm2,zmm12,zmm11,150
vpternlogq zmm8,zmm12,zmm11,150
vprorq zmm12,zmm10,63
vprorq zmm10,zmm19,19
vpternlogq zmm21,zmm14,zmm12,150
vprorq zmm11,zmm17,20
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm2,zmm2,61
vpternlogq zmm16,zmm14,zmm12,150
vprorq zmm21,zmm3,3
vpternlogq zmm22,zmm14,zmm12,150
vmovdqa64 zmm3,zmm10
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm26,zmm14,zmm12,150
vpternlogq zmm7,zmm13,zmm31,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vprorq zmm4,zmm4,46
vpternlogq zmm1,zmm13,zmm31,150
vpternlogq zmm5,zmm13,zmm31,150
vprorq zmm16,zmm1,21
vpternlogq zmm28,zmm14,zmm12,150
vprorq zmm14,zmm27,54
vprorq zmm6,zmm6,28
vpternlogq zmm9,zmm13,zmm31,150
vprorq zmm13,zmm23,63
vmovdqa64 zmm1,zmm11
vprorq zmm23,zmm24,39
vprorq zmm8,zmm8,23
vpternlogq zmm1,zmm16,zmm17,0xd2
vprorq zmm24,zmm22,56
vprorq zmm22,zmm5,58
vprorq zmm12,zmm29,62
vprorq zmm29,zmm30,9
vmovdqa64 zmm31,zmm21
vprorq zmm30,zmm28,25
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm12
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vmovdqa64 zmm5,zmm16
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm11,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vpternlogq zmm0,zmm11,zmm5,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vmovdqa64 zmm5,zmm13
vpternlogq zmm5,zmm22,zmm23,0xd2
vpternlogq zmm2,zmm10,zmm31,0xd2
vmovdqa64 zmm10,zmm22
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vprorq zmm27,zmm25,8
vprorq zmm25,zmm26,37
vprorq zmm26,zmm7,49
vmovdqa64 zmm7,zmm14
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vpternlogq zmm24,zmm4,zmm13,0xd2
vmovdqa64 zmm31,zmm26
vmovdqa64 zmm11,zmm28
vpternlogq zmm26,zmm27,zmm25,0xd2
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm4,zmm13,zmm10,0xd2
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm6,zmm14,zmm31,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm30,zmm8,zmm12,0xd2
vpternlogq zmm8,zmm12,zmm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a30w8
a30w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm31,zmm0
vmovdqa64 zmm13,zmm1
vpternlogq zmm31,zmm19,zmm5,150
vpternlogq zmm31,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vmovdqa64 zmm12,zmm18
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm14,zmm3,zmm24,150
vpternlogq zmm14,zmm26,zmm8,150
vmovdqa64 zmm11,zmm16
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm10,zmm11,63
vpternlogq zmm20,zmm31,zmm10,150
vpternlogq zmm1,zmm31,zmm10,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm31,zmm10,150
vpternlogq zmm22,zmm31,zmm10,150
vpternlogq zmm6,zmm31,zmm10,150
vprorq zmm10,zmm31,63
vprorq zmm31,zmm12,63
vpternlogq zmm3,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm21,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm27,zmm14,zmm10,150
vpternlogq zmm18,zmm14,zmm10,150
vprorq zmm10,zmm14,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm2,zmm13,zmm10,150
vprorq zmm14,zmm13,63
vpternlogq zmm28,zmm12,zmm14,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm7,zmm13,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm0,zmm12,zmm14,150
vprorq zmm31,zmm20,20
vpternlogq zmm16,zmm13,zmm10,150
vpternlogq zmm23,zmm13,zmm10,150
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vprorq zmm9,zmm23,21
vmovdqa64 zmm23,zmm31
vpternlogq zmm30,zmm13,zmm10,150
vprorq zmm10,zmm6,19
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm21,zmm30,3
vpternlogq zmm5,zmm12,zmm14,150
vprorq zmm5,zmm5,61
vprorq zmm13,zmm1,63
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm25,zmm12,zmm14,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vpternlogq zmm19,zmm12,zmm14,150
vprorq zmm14,zmm22,54
vmovdqa64 zmm11,zmm9
vpternlogq zmm23,zmm9,zmm20,0xd2
vprorq zmm22,zmm8,8
vprorq zmm8,zmm18,37
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm2,zmm13
vpternlogq zmm2,zmm27,zmm1,0xd2
vmovdqa64 zmm12,zmm21
vpternlogq zmm26,zmm0,zmm31,0xd2
vpternlogq zmm0,zmm31,zmm11,0xd2
vpxorq zmm0,zmm0,zmm15
vmovdqa64 zmm30,zmm10
vprorq zmm28,zmm28,46
vprorq zmm31,zmm29,62
vprorq zmm18,zmm7,49
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vprorq zmm29,zmm3,9
vpternlogq zmm6,zmm17,zmm5,0xd2
vmovdqa64 zmm7,zmm27
vprorq zmm19,zmm19,28
vprorq zmm3,zmm4,25
vprorq zmm4,zmm16,2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm17,zmm5,zmm10,0xd2
vmovdqa64 zmm11,zmm18
vpternlogq zmm24,zmm28,zmm13,0xd2
vpternlogq zmm28,zmm13,zmm7,0xd2
vmovdqa64 zmm13,zmm23
vmovdqa64 zmm16,zmm31
vpternlogq zmm5,zmm10,zmm12,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm10,zmm6,zmm2,150
vmovdqa64 zmm7,zmm14
vpternlogq zmm13,zmm17,zmm27,150
vmovdqa64 zmm12,zmm4
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm14,0xd2
vpternlogq zmm19,zmm14,zmm11,0xd2
vmovdqa64 zmm14,zmm20
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm4,zmm29,zmm3,0xd2
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm31,0xd2
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm14,zmm30,zmm24,150
vpternlogq zmm25,zmm31,zmm12,0xd2
vpternlogq zmm13,zmm19,zmm29,150
vmovdqa64 zmm12,zmm26
vmovdqa64 zmm11,zmm9
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm11,zmm5,zmm1,150
vpternlogq zmm11,zmm7,zmm3,150
vprorq zmm31,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm17,zmm10,zmm31,150
vpternlogq zmm27,zmm10,zmm31,150
vpternlogq zmm19,zmm10,zmm31,150
vpternlogq zmm23,zmm10,zmm31,150
vpternlogq zmm29,zmm10,zmm31,150
vprorq zmm31,zmm12,63
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm14,63
vprorq zmm11,zmm13,63
vpternlogq zmm3,zmm13,zmm31,150
vpternlogq zmm6,zmm12,zmm11,150
vpternlogq zmm0,zmm12,zmm11,150
vpternlogq zmm4,zmm12,zmm11,150
vpternlogq zmm2,zmm12,zmm11,150
vpternlogq zmm8,zmm12,zmm11,150
vprorq zmm12,zmm10,63
vprorq zmm10,zmm19,19
vpternlogq zmm21,zmm14,zmm12,150
vprorq zmm11,zmm17,20
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm2,zmm2,61
vpternlogq zmm16,zmm14,zmm12,150
vprorq zmm21,zmm3,3
vpternlogq zmm22,zmm14,zmm12,150
vmovdqa64 zmm3,zmm10
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm26,zmm14,zmm12,150
vpternlogq zmm7,zmm13,zmm31,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vprorq zmm4,zmm4,46
vpternlogq zmm1,zmm13,zmm31,150
vpternlogq zmm5,zmm13,zmm31,150
vprorq zmm16,zmm1,21
vpternlogq zmm28,zmm14,zmm12,150
vprorq zmm14,zmm27,54
vprorq zmm6,zmm6,28
vpternlogq zmm9,zmm13,zmm31,150
vprorq zmm13,zmm23,63
vmovdqa64 zmm1,zmm11
vprorq zmm23,zmm24,39
vprorq zmm8,zmm8,23
vpternlogq zmm1,zmm16,zmm17,0xd2
vprorq zmm24,zmm22,56
vprorq zmm22,zmm5,58
vprorq zmm12,zmm29,62
vprorq zmm29,zmm30,9
vmovdqa64 zmm31,zmm21
vprorq zmm30,zmm28,25
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm12
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vmovdqa64 zmm5,zmm16
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm11,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vpternlogq zmm0,zmm11,zmm5,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vmovdqa64 zmm5,zmm13
vpternlogq zmm5,zmm22,zmm23,0xd2
vpternlogq zmm2,zmm10,zmm31,0xd2
vmovdqa64 zmm10,zmm22
vprorq zmm27,zmm25,8
vprorq zmm25,zmm26,37
vprorq zmm26,zmm7,49
vmovdqa64 zmm7,zmm14
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vpternlogq zmm24,zmm4,zmm13,0xd2
vmovdqa64 zmm31,zmm26
vmovdqa64 zmm11,zmm28
vpternlogq zmm26,zmm27,zmm25,0xd2
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm4,zmm13,zmm10,0xd2
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm6,zmm14,zmm31,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm30,zmm8,zmm12,0xd2
vpternlogq zmm8,zmm12,zmm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b0w8
b0w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm10,zmm0
vmovdqa64 zmm12,zmm18
vpternlogq zmm14,zmm3,zmm24,150
vmovdqa64 zmm11,zmm16
vmovdqa64 zmm13,zmm1
vpternlogq zmm10,zmm19,zmm5,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm10,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm31,zmm11,63
vpternlogq zmm22,zmm10,zmm31,150
vpternlogq zmm14,zmm26,zmm8,150
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm10,zmm31,150
vpternlogq zmm1,zmm10,zmm31,150
vpternlogq zmm20,zmm10,zmm31,150
vpternlogq zmm6,zmm10,zmm31,150
vprorq zmm10,zmm10,63
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm27,zmm14,zmm10,150
vprorq zmm31,zmm12,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm3,zmm11,zmm31,150
vprorq zmm31,zmm13,63
vpternlogq zmm5,zmm12,zmm31,150
vpternlogq zmm28,zmm12,zmm31,150
vprorq zmm11,zmm14,63
vpternlogq zmm19,zmm12,zmm31,150
vpternlogq zmm30,zmm13,zmm11,150
vpternlogq zmm0,zmm12,zmm31,150
vpternlogq zmm25,zmm12,zmm31,150
vprorq zmm12,zmm20,20
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vpternlogq zmm23,zmm13,zmm11,150
vprorq zmm31,zmm22,54
vprorq zmm22,zmm6,19
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm9,zmm23,21
vprorq zmm28,zmm28,46
vprorq zmm5,zmm5,61
vpternlogq zmm18,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vprorq zmm14,zmm1,63
vprorq zmm21,zmm30,3
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm2,zmm13,zmm11,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vmovdqa64 zmm30,zmm22
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm16,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vprorq zmm13,zmm29,62
vmovdqa64 zmm2,zmm9
vmovdqa64 zmm23,zmm12
vprorq zmm29,zmm3,9
vpternlogq zmm23,zmm9,zmm20,0xd2
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm11,zmm21
vpternlogq zmm26,zmm0,zmm12,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vpternlogq zmm6,zmm17,zmm5,0xd2
vpternlogq zmm17,zmm5,zmm22,0xd2
vpternlogq zmm5,zmm22,zmm11,0xd2
vprorq zmm22,zmm8,8
vmovdqa64 zmm10,zmm27
vprorq zmm8,zmm18,37
vmovdqa64 zmm11,zmm9
vprorq zmm18,zmm7,49
vmovdqa64 zmm7,zmm31
vprorq zmm3,zmm4,25
vpternlogq zmm0,zmm12,zmm2,0xd2
vmovdqa64 zmm2,zmm14
vpternlogq zmm2,zmm27,zmm1,0xd2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm24,zmm28,zmm14,0xd2
vprorq zmm4,zmm16,2
vmovdqa64 zmm16,zmm13
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm11,zmm5,zmm1,150
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm28,zmm14,zmm10,0xd2
vmovdqa64 zmm10,zmm18
vprorq zmm19,zmm19,28
vmovdqa64 zmm12,zmm26
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm31,0xd2
vpternlogq zmm19,zmm31,zmm10,0xd2
vmovdqa64 zmm14,zmm4
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm4,zmm29,zmm3,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm13,0xd2
vpternlogq zmm25,zmm13,zmm14,0xd2
vmovdqa64 zmm13,zmm23
vpternlogq zmm11,zmm7,zmm3,150
vpternlogq zmm10,zmm6,zmm2,150
vprorq zmm14,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm13,zmm17,zmm27,150
vprorq zmm31,zmm12,63
vpternlogq zmm13,zmm19,zmm29,150
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm23,zmm10,zmm14,150
vpternlogq zmm27,zmm10,zmm14,150
vpternlogq zmm29,zmm10,zmm14,150
vpternlogq zmm19,zmm10,zmm14,150
vpternlogq zmm17,zmm10,zmm14,150
vmovdqa64 zmm14,zmm20
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm14,zmm30,zmm24,150
vprorq zmm10,zmm10,63
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm16,zmm14,zmm10,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm29,62
vprorq zmm29,zmm13,63
vpternlogq zmm26,zmm14,zmm10,150
vpternlogq zmm0,zmm12,zmm29,150
vprorq zmm11,zmm14,63
vpternlogq zmm2,zmm12,zmm29,150
vprorq zmm2,zmm2,61
vpternlogq zmm3,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vpternlogq zmm8,zmm12,zmm29,150
vpternlogq zmm4,zmm12,zmm29,150
vpternlogq zmm6,zmm12,zmm29,150
vprorq zmm29,zmm17,20
vpternlogq zmm28,zmm14,zmm10,150
vprorq zmm12,zmm23,63
vpternlogq zmm22,zmm14,zmm10,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vpternlogq zmm1,zmm13,zmm11,150
vprorq zmm16,zmm1,21
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm14,zmm27,54
vprorq zmm27,zmm25,8
vprorq zmm10,zmm19,19
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm25,zmm26,37
vprorq zmm21,zmm3,3
vprorq zmm26,zmm7,49
vprorq zmm23,zmm24,39
vpternlogq zmm9,zmm13,zmm11,150
vprorq zmm24,zmm22,56
vpternlogq zmm5,zmm13,zmm11,150
vprorq zmm22,zmm5,58
vmovdqa64 zmm5,zmm16
vmovdqa64 zmm13,zmm21
vmovdqa64 zmm3,zmm10
vprorq zmm4,zmm4,46
vmovdqa64 zmm1,zmm29
vmovdqa64 zmm11,zmm22
vpternlogq zmm1,zmm16,zmm17,0xd2
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm29,0xd2
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vpternlogq zmm0,zmm29,zmm5,0xd2
vprorq zmm29,zmm30,9
vprorq zmm30,zmm28,25
vmovdqa64 zmm5,zmm12
vpternlogq zmm5,zmm22,zmm23,0xd2
vprorq zmm8,zmm8,23
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm31
vpternlogq zmm24,zmm4,zmm12,0xd2
vmovdqa64 zmm7,zmm14
vpternlogq zmm4,zmm12,zmm11,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vmovdqa64 zmm11,zmm26
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm26,zmm27,zmm25,0xd2
vmovdqa64 zmm12,zmm28
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm2,zmm10,zmm13,0xd2
vpternlogq zmm30,zmm8,zmm31,0xd2
vpternlogq zmm8,zmm31,zmm12,0xd2
vprorq zmm6,zmm6,28
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpternlogq zmm6,zmm14,zmm11,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vpxorq zmm0,zmm0,zmm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b3w8
b3w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm10,zmm0
vmovdqa64 zmm12,zmm18
vpternlogq zmm14,zmm3,zmm24,150
vmovdqa64 zmm11,zmm16
vmovdqa64 zmm13,zmm1
vpternlogq zmm10,zmm19,zmm5,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm10,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm31,zmm11,63
vpternlogq zmm22,zmm10,zmm31,150
vpternlogq zmm14,zmm26,zmm8,150
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm10,zmm31,150
vpternlogq zmm1,zmm10,zmm31,150
vpternlogq zmm20,zmm10,zmm31,150
vpternlogq zmm6,zmm10,zmm31,150
vprorq zmm10,zmm10,63
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm27,zmm14,zmm10,150
vprorq zmm31,zmm12,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm3,zmm11,zmm31,150
vprorq zmm31,zmm13,63
vpternlogq zmm5,zmm12,zmm31,150
vpternlogq zmm28,zmm12,zmm31,150
vprorq zmm11,zmm14,63
vpternlogq zmm19,zmm12,zmm31,150
vpternlogq zmm30,zmm13,zmm11,150
vpternlogq zmm0,zmm12,zmm31,150
vpternlogq zmm25,zmm12,zmm31,150
vprorq zmm12,zmm20,20
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vpternlogq zmm23,zmm13,zmm11,150
vprorq zmm31,zmm22,54
vprorq zmm22,zmm6,19
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm9,zmm23,21
vprorq zmm28,zmm28,46
vprorq zmm5,zmm5,61
vpternlogq zmm18,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vprorq zmm14,zmm1,63
vprorq zmm21,zmm30,3
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm2,zmm13,zmm11,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vmovdqa64 zmm30,zmm22
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm16,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vprorq zmm13,zmm29,62
vmovdqa64 zmm2,zmm9
vmovdqa64 zmm23,zmm12
vprorq zmm29,zmm3,9
vpternlogq zmm23,zmm9,zmm20,0xd2
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm11,zmm21
vpternlogq zmm26,zmm0,zmm12,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vpternlogq zmm6,zmm17,zmm5,0xd2
vpternlogq zmm17,zmm5,zmm22,0xd2
vpternlogq zmm5,zmm22,zmm11,0xd2
vprorq zmm22,zmm8,8
vmovdqa64 zmm10,zmm27
vprorq zmm8,zmm18,37
vmovdqa64 zmm11,zmm9
vprorq zmm18,zmm7,49
vmovdqa64 zmm7,zmm31
vprorq zmm3,zmm4,25
vpternlogq zmm0,zmm12,zmm2,0xd2
vmovdqa64 zmm2,zmm14
vpternlogq zmm2,zmm27,zmm1,0xd2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm24,zmm28,zmm14,0xd2
vprorq zmm4,zmm16,2
vmovdqa64 zmm16,zmm13
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm11,zmm5,zmm1,150
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm28,zmm14,zmm10,0xd2
vmovdqa64 zmm10,zmm18
vprorq zmm19,zmm19,28
vmovdqa64 zmm12,zmm26
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm31,0xd2
vpternlogq zmm19,zmm31,zmm10,0xd2
vmovdqa64 zmm14,zmm4
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm4,zmm29,zmm3,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm13,0xd2
vpternlogq zmm25,zmm13,zmm14,0xd2
vmovdqa64 zmm13,zmm23
vpternlogq zmm11,zmm7,zmm3,150
vpternlogq zmm10,zmm6,zmm2,150
vprorq zmm14,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm13,zmm17,zmm27,150
vprorq zmm31,zmm12,63
vpternlogq zmm13,zmm19,zmm29,150
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm23,zmm10,zmm14,150
vpternlogq zmm27,zmm10,zmm14,150
vpternlogq zmm29,zmm10,zmm14,150
vpternlogq zmm19,zmm10,zmm14,150
vpternlogq zmm17,zmm10,zmm14,150
vmovdqa64 zmm14,zmm20
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm14,zmm30,zmm24,150
vprorq zmm10,zmm10,63
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm16,zmm14,zmm10,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm29,62
vprorq zmm29,zmm13,63
vpternlogq zmm26,zmm14,zmm10,150
vpternlogq zmm0,zmm12,zmm29,150
vprorq zmm11,zmm14,63
vpternlogq zmm2,zmm12,zmm29,150
vprorq zmm2,zmm2,61
vpternlogq zmm3,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vpternlogq zmm8,zmm12,zmm29,150
vpternlogq zmm4,zmm12,zmm29,150
vpternlogq zmm6,zmm12,zmm29,150
vprorq zmm29,zmm17,20
vpternlogq zmm28,zmm14,zmm10,150
vprorq zmm12,zmm23,63
vpternlogq zmm22,zmm14,zmm10,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vpternlogq zmm1,zmm13,zmm11,150
vprorq zmm16,zmm1,21
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm14,zmm27,54
vprorq zmm27,zmm25,8
vprorq zmm10,zmm19,19
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm25,zmm26,37
vprorq zmm21,zmm3,3
vprorq zmm26,zmm7,49
vprorq zmm23,zmm24,39
vpternlogq zmm9,zmm13,zmm11,150
vprorq zmm24,zmm22,56
vpternlogq zmm5,zmm13,zmm11,150
vprorq zmm22,zmm5,58
vmovdqa64 zmm5,zmm16
vmovdqa64 zmm13,zmm21
vmovdqa64 zmm3,zmm10
vprorq zmm4,zmm4,46
vmovdqa64 zmm1,zmm29
vmovdqa64 zmm11,zmm22
vpternlogq zmm1,zmm16,zmm17,0xd2
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm29,0xd2
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vpternlogq zmm0,zmm29,zmm5,0xd2
vprorq zmm29,zmm30,9
vprorq zmm30,zmm28,25
vmovdqa64 zmm5,zmm12
vpternlogq zmm5,zmm22,zmm23,0xd2
vprorq zmm8,zmm8,23
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm31
vpternlogq zmm24,zmm4,zmm12,0xd2
vmovdqa64 zmm7,zmm14
vpternlogq zmm4,zmm12,zmm11,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vmovdqa64 zmm11,zmm26
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm26,zmm27,zmm25,0xd2
vmovdqa64 zmm12,zmm28
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm2,zmm10,zmm13,0xd2
vpternlogq zmm30,zmm8,zmm31,0xd2
vpternlogq zmm8,zmm31,zmm12,0xd2
vprorq zmm6,zmm6,28
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpternlogq zmm6,zmm14,zmm11,0xd2
vpxorq zmm0,zmm0,zmm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b8w8
b8w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm10,zmm0
vmovdqa64 zmm12,zmm18
vpternlogq zmm14,zmm3,zmm24,150
vmovdqa64 zmm11,zmm16
vmovdqa64 zmm13,zmm1
vpternlogq zmm10,zmm19,zmm5,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm10,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm31,zmm11,63
vpternlogq zmm22,zmm10,zmm31,150
vpternlogq zmm14,zmm26,zmm8,150
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm10,zmm31,150
vpternlogq zmm1,zmm10,zmm31,150
vpternlogq zmm20,zmm10,zmm31,150
vpternlogq zmm6,zmm10,zmm31,150
vprorq zmm10,zmm10,63
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm27,zmm14,zmm10,150
vprorq zmm31,zmm12,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm3,zmm11,zmm31,150
vprorq zmm31,zmm13,63
vpternlogq zmm5,zmm12,zmm31,150
vpternlogq zmm28,zmm12,zmm31,150
vprorq zmm11,zmm14,63
vpternlogq zmm19,zmm12,zmm31,150
vpternlogq zmm30,zmm13,zmm11,150
vpternlogq zmm0,zmm12,zmm31,150
vpternlogq zmm25,zmm12,zmm31,150
vprorq zmm12,zmm20,20
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vpternlogq zmm23,zmm13,zmm11,150
vprorq zmm31,zmm22,54
vprorq zmm22,zmm6,19
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm9,zmm23,21
vprorq zmm28,zmm28,46
vprorq zmm5,zmm5,61
vpternlogq zmm18,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vprorq zmm14,zmm1,63
vprorq zmm21,zmm30,3
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm2,zmm13,zmm11,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vmovdqa64 zmm30,zmm22
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm16,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vprorq zmm13,zmm29,62
vmovdqa64 zmm2,zmm9
vmovdqa64 zmm23,zmm12
vprorq zmm29,zmm3,9
vpternlogq zmm23,zmm9,zmm20,0xd2
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm11,zmm21
vpternlogq zmm26,zmm0,zmm12,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vpternlogq zmm6,zmm17,zmm5,0xd2
vpternlogq zmm17,zmm5,zmm22,0xd2
vpternlogq zmm5,zmm22,zmm11,0xd2
vprorq zmm22,zmm8,8
vmovdqa64 zmm10,zmm27
vprorq zmm8,zmm18,37
vmovdqa64 zmm11,zmm9
vprorq zmm18,zmm7,49
vmovdqa64 zmm7,zmm31
vprorq zmm3,zmm4,25
vpternlogq zmm0,zmm12,zmm2,0xd2
vmovdqa64 zmm2,zmm14
vpternlogq zmm2,zmm27,zmm1,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm24,zmm28,zmm14,0xd2
vprorq zmm4,zmm16,2
vmovdqa64 zmm16,zmm13
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm11,zmm5,zmm1,150
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm28,zmm14,zmm10,0xd2
vmovdqa64 zmm10,zmm18
vprorq zmm19,zmm19,28
vmovdqa64 zmm12,zmm26
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm31,0xd2
vpternlogq zmm19,zmm31,zmm10,0xd2
vmovdqa64 zmm14,zmm4
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm4,zmm29,zmm3,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm13,0xd2
vpternlogq zmm25,zmm13,zmm14,0xd2
vmovdqa64 zmm13,zmm23
vpternlogq zmm11,zmm7,zmm3,150
vpternlogq zmm10,zmm6,zmm2,150
vprorq zmm14,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm13,zmm17,zmm27,150
vprorq zmm31,zmm12,63
vpternlogq zmm13,zmm19,zmm29,150
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm23,zmm10,zmm14,150
vpternlogq zmm27,zmm10,zmm14,150
vpternlogq zmm29,zmm10,zmm14,150
vpternlogq zmm19,zmm10,zmm14,150
vpternlogq zmm17,zmm10,zmm14,150
vmovdqa64 zmm14,zmm20
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm14,zmm30,zmm24,150
vprorq zmm10,zmm10,63
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm16,zmm14,zmm10,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm29,62
vprorq zmm29,zmm13,63
vpternlogq zmm26,zmm14,zmm10,150
vpternlogq zmm0,zmm12,zmm29,150
vprorq zmm11,zmm14,63
vpternlogq zmm2,zmm12,zmm29,150
vprorq zmm2,zmm2,61
vpternlogq zmm3,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vpternlogq zmm8,zmm12,zmm29,150
vpternlogq zmm4,zmm12,zmm29,150
vpternlogq zmm6,zmm12,zmm29,150
vprorq zmm29,zmm17,20
vpternlogq zmm28,zmm14,zmm10,150
vprorq zmm12,zmm23,63
vpternlogq zmm22,zmm14,zmm10,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vpternlogq zmm1,zmm13,zmm11,150
vprorq zmm16,zmm1,21
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm14,zmm27,54
vprorq zmm27,zmm25,8
vprorq zmm10,zmm19,19
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm25,zmm26,37
vprorq zmm21,zmm3,3
vprorq zmm26,zmm7,49
vprorq zmm23,zmm24,39
vpternlogq zmm9,zmm13,zmm11,150
vprorq zmm24,zmm22,56
vpternlogq zmm5,zmm13,zmm11,150
vprorq zmm22,zmm5,58
vmovdqa64 zmm5,zmm16
vmovdqa64 zmm13,zmm21
vmovdqa64 zmm3,zmm10
vprorq zmm4,zmm4,46
vmovdqa64 zmm1,zmm29
vmovdqa64 zmm11,zmm22
vpternlogq zmm1,zmm16,zmm17,0xd2
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm29,0xd2
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vpternlogq zmm0,zmm29,zmm5,0xd2
vprorq zmm29,zmm30,9
vprorq zmm30,zmm28,25
vmovdqa64 zmm5,zmm12
vpternlogq zmm5,zmm22,zmm23,0xd2
vprorq zmm8,zmm8,23
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm31
vpternlogq zmm24,zmm4,zmm12,0xd2
vmovdqa64 zmm7,zmm14
vpternlogq zmm4,zmm12,zmm11,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vmovdqa64 zmm11,zmm26
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm26,zmm27,zmm25,0xd2
vmovdqa64 zmm12,zmm28
vpternlogq zmm28,zmm29,zmm30,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm2,zmm10,zmm13,0xd2
vpternlogq zmm30,zmm8,zmm31,0xd2
vpternlogq zmm8,zmm31,zmm12,0xd2
vprorq zmm6,zmm6,28
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpternlogq zmm6,zmm14,zmm11,0xd2
vpxorq zmm0,zmm0,zmm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b15w8
b15w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm10,zmm0
vmovdqa64 zmm12,zmm18
vpternlogq zmm14,zmm3,zmm24,150
vmovdqa64 zmm11,zmm16
vmovdqa64 zmm13,zmm1
vpternlogq zmm10,zmm19,zmm5,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm10,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm31,zmm11,63
vpternlogq zmm22,zmm10,zmm31,150
vpternlogq zmm14,zmm26,zmm8,150
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm10,zmm31,150
vpternlogq zmm1,zmm10,zmm31,150
vpternlogq zmm20,zmm10,zmm31,150
vpternlogq zmm6,zmm10,zmm31,150
vprorq zmm10,zmm10,63
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm27,zmm14,zmm10,150
vprorq zmm31,zmm12,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm3,zmm11,zmm31,150
vprorq zmm31,zmm13,63
vpternlogq zmm5,zmm12,zmm31,150
vpternlogq zmm28,zmm12,zmm31,150
vprorq zmm11,zmm14,63
vpternlogq zmm19,zmm12,zmm31,150
vpternlogq zmm30,zmm13,zmm11,150
vpternlogq zmm0,zmm12,zmm31,150
vpternlogq zmm25,zmm12,zmm31,150
vprorq zmm12,zmm20,20
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vpternlogq zmm23,zmm13,zmm11,150
vprorq zmm31,zmm22,54
vprorq zmm22,zmm6,19
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm9,zmm23,21
vprorq zmm28,zmm28,46
vprorq zmm5,zmm5,61
vpternlogq zmm18,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vprorq zmm14,zmm1,63
vprorq zmm21,zmm30,3
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm2,zmm13,zmm11,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vmovdqa64 zmm30,zmm22
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm16,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vprorq zmm13,zmm29,62
vmovdqa64 zmm2,zmm9
vmovdqa64 zmm23,zmm12
vprorq zmm29,zmm3,9
vpternlogq zmm23,zmm9,zmm20,0xd2
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm11,zmm21
vpternlogq zmm26,zmm0,zmm12,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vpternlogq zmm6,zmm17,zmm5,0xd2
vpternlogq zmm17,zmm5,zmm22,0xd2
vpternlogq zmm5,zmm22,zmm11,0xd2
vprorq zmm22,zmm8,8
vmovdqa64 zmm10,zmm27
vprorq zmm8,zmm18,37
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vmovdqa64 zmm11,zmm9
vprorq zmm18,zmm7,49
vmovdqa64 zmm7,zmm31
vprorq zmm3,zmm4,25
vpternlogq zmm0,zmm12,zmm2,0xd2
vmovdqa64 zmm2,zmm14
vpternlogq zmm2,zmm27,zmm1,0xd2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm24,zmm28,zmm14,0xd2
vprorq zmm4,zmm16,2
vmovdqa64 zmm16,zmm13
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm11,zmm5,zmm1,150
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm28,zmm14,zmm10,0xd2
vmovdqa64 zmm10,zmm18
vprorq zmm19,zmm19,28
vmovdqa64 zmm12,zmm26
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm31,0xd2
vpternlogq zmm19,zmm31,zmm10,0xd2
vmovdqa64 zmm14,zmm4
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm4,zmm29,zmm3,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm13,0xd2
vpternlogq zmm25,zmm13,zmm14,0xd2
vmovdqa64 zmm13,zmm23
vpternlogq zmm11,zmm7,zmm3,150
vpternlogq zmm10,zmm6,zmm2,150
vprorq zmm14,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm13,zmm17,zmm27,150
vprorq zmm31,zmm12,63
vpternlogq zmm13,zmm19,zmm29,150
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm23,zmm10,zmm14,150
vpternlogq zmm27,zmm10,zmm14,150
vpternlogq zmm29,zmm10,zmm14,150
vpternlogq zmm19,zmm10,zmm14,150
vpternlogq zmm17,zmm10,zmm14,150
vmovdqa64 zmm14,zmm20
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm14,zmm30,zmm24,150
vprorq zmm10,zmm10,63
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm16,zmm14,zmm10,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm29,62
vprorq zmm29,zmm13,63
vpternlogq zmm26,zmm14,zmm10,150
vpternlogq zmm0,zmm12,zmm29,150
vprorq zmm11,zmm14,63
vpternlogq zmm2,zmm12,zmm29,150
vprorq zmm2,zmm2,61
vpternlogq zmm3,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vpternlogq zmm8,zmm12,zmm29,150
vpternlogq zmm4,zmm12,zmm29,150
vpternlogq zmm6,zmm12,zmm29,150
vprorq zmm29,zmm17,20
vpternlogq zmm28,zmm14,zmm10,150
vprorq zmm12,zmm23,63
vpternlogq zmm22,zmm14,zmm10,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vpternlogq zmm1,zmm13,zmm11,150
vprorq zmm16,zmm1,21
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm14,zmm27,54
vprorq zmm27,zmm25,8
vprorq zmm10,zmm19,19
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm25,zmm26,37
vprorq zmm21,zmm3,3
vprorq zmm26,zmm7,49
vprorq zmm23,zmm24,39
vpternlogq zmm9,zmm13,zmm11,150
vprorq zmm24,zmm22,56
vpternlogq zmm5,zmm13,zmm11,150
vprorq zmm22,zmm5,58
vmovdqa64 zmm5,zmm16
vmovdqa64 zmm13,zmm21
vmovdqa64 zmm3,zmm10
vprorq zmm4,zmm4,46
vmovdqa64 zmm1,zmm29
vmovdqa64 zmm11,zmm22
vpternlogq zmm1,zmm16,zmm17,0xd2
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm29,0xd2
vpternlogq zmm3,zmm21,zmm19,0xd2
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vpternlogq zmm0,zmm29,zmm5,0xd2
vprorq zmm29,zmm30,9
vprorq zmm30,zmm28,25
vmovdqa64 zmm5,zmm12
vpternlogq zmm5,zmm22,zmm23,0xd2
vprorq zmm8,zmm8,23
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm31
vpternlogq zmm24,zmm4,zmm12,0xd2
vmovdqa64 zmm7,zmm14
vpternlogq zmm4,zmm12,zmm11,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vpternlogq zmm20,zmm2,zmm10,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vmovdqa64 zmm11,zmm26
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm26,zmm27,zmm25,0xd2
vmovdqa64 zmm12,zmm28
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm2,zmm10,zmm13,0xd2
vpternlogq zmm30,zmm8,zmm31,0xd2
vpternlogq zmm8,zmm31,zmm12,0xd2
vprorq zmm6,zmm6,28
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpternlogq zmm6,zmm14,zmm11,0xd2
vpxorq zmm0,zmm0,zmm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b30w8
b30w8:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 zmm14,zmm17
vmovdqa64 zmm10,zmm0
vmovdqa64 zmm12,zmm18
vpternlogq zmm14,zmm3,zmm24,150
vmovdqa64 zmm11,zmm16
vmovdqa64 zmm13,zmm1
vpternlogq zmm10,zmm19,zmm5,150
vpternlogq zmm11,zmm2,zmm23,150
vpternlogq zmm10,zmm25,zmm28,150
vpternlogq zmm13,zmm20,zmm22,150
vpternlogq zmm11,zmm7,zmm30,150
vprorq zmm31,zmm11,63
vpternlogq zmm22,zmm10,zmm31,150
vpternlogq zmm14,zmm26,zmm8,150
vpternlogq zmm12,zmm21,zmm4,150
vpternlogq zmm13,zmm6,zmm29,150
vpternlogq zmm29,zmm10,zmm31,150
vpternlogq zmm1,zmm10,zmm31,150
vpternlogq zmm20,zmm10,zmm31,150
vpternlogq zmm6,zmm10,zmm31,150
vprorq zmm10,zmm10,63
vpternlogq zmm12,zmm27,zmm9,150
vpternlogq zmm27,zmm14,zmm10,150
vprorq zmm31,zmm12,63
vpternlogq zmm8,zmm11,zmm31,150
vpternlogq zmm26,zmm11,zmm31,150
vpternlogq zmm9,zmm14,zmm10,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm17,zmm11,zmm31,150
vpternlogq zmm3,zmm11,zmm31,150
vprorq zmm31,zmm13,63
vpternlogq zmm5,zmm12,zmm31,150
vpternlogq zmm28,zmm12,zmm31,150
vprorq zmm11,zmm14,63
vpternlogq zmm19,zmm12,zmm31,150
vpternlogq zmm30,zmm13,zmm11,150
vpternlogq zmm0,zmm12,zmm31,150
vpternlogq zmm25,zmm12,zmm31,150
vprorq zmm12,zmm20,20
vprorq zmm20,zmm26,43
vprorq zmm26,zmm9,50
vpternlogq zmm23,zmm13,zmm11,150
vprorq zmm31,zmm22,54
vprorq zmm22,zmm6,19
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm6,zmm17,36
vprorq zmm17,zmm21,44
vprorq zmm9,zmm23,21
vprorq zmm28,zmm28,46
vprorq zmm5,zmm5,61
vpternlogq zmm18,zmm14,zmm10,150
vpternlogq zmm4,zmm14,zmm10,150
vprorq zmm14,zmm1,63
vprorq zmm21,zmm30,3
vprorq zmm1,zmm24,39
vprorq zmm24,zmm27,56
vpternlogq zmm2,zmm13,zmm11,150
vprorq zmm25,zmm25,23
vprorq zmm27,zmm2,58
vmovdqa64 zmm30,zmm22
vpternlogq zmm30,zmm21,zmm6,0xd2
vpternlogq zmm16,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vprorq zmm13,zmm29,62
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+0]
vmovdqa64 zmm2,zmm9
vmovdqa64 zmm23,zmm12
vprorq zmm29,zmm3,9
vpternlogq zmm23,zmm9,zmm20,0xd2
vpternlogq zmm9,zmm20,zmm26,0xd2
vpternlogq zmm20,zmm26,zmm0,0xd2
vmovdqa64 zmm11,zmm21
vpternlogq zmm26,zmm0,zmm12,0xd2
vpternlogq zmm21,zmm6,zmm17,0xd2
vpternlogq zmm6,zmm17,zmm5,0xd2
vpternlogq zmm17,zmm5,zmm22,0xd2
vpternlogq zmm5,zmm22,zmm11,0xd2
vprorq zmm22,zmm8,8
vmovdqa64 zmm10,zmm27
vprorq zmm8,zmm18,37
vmovdqa64 zmm11,zmm9
vprorq zmm18,zmm7,49
vmovdqa64 zmm7,zmm31
vprorq zmm3,zmm4,25
vpternlogq zmm0,zmm12,zmm2,0xd2
vmovdqa64 zmm2,zmm14
vpternlogq zmm2,zmm27,zmm1,0xd2
vpternlogq zmm27,zmm1,zmm24,0xd2
vpternlogq zmm1,zmm24,zmm28,0xd2
vpternlogq zmm24,zmm28,zmm14,0xd2
vprorq zmm4,zmm16,2
vmovdqa64 zmm16,zmm13
vpternlogq zmm16,zmm4,zmm29,0xd2
vpternlogq zmm7,zmm18,zmm22,0xd2
vpternlogq zmm11,zmm5,zmm1,150
vpxorq zmm0,zmm0,zmm15
vpternlogq zmm28,zmm14,zmm10,0xd2
vmovdqa64 zmm10,zmm18
vprorq zmm19,zmm19,28
vmovdqa64 zmm12,zmm26
vpternlogq zmm18,zmm22,zmm8,0xd2
vpternlogq zmm22,zmm8,zmm19,0xd2
vpternlogq zmm8,zmm19,zmm31,0xd2
vpternlogq zmm19,zmm31,zmm10,0xd2
vmovdqa64 zmm14,zmm4
vpternlogq zmm12,zmm21,zmm28,150
vpternlogq zmm4,zmm29,zmm3,0xd2
vmovdqa64 zmm10,zmm0
vpternlogq zmm29,zmm3,zmm25,0xd2
vpternlogq zmm3,zmm25,zmm13,0xd2
vpternlogq zmm25,zmm13,zmm14,0xd2
vmovdqa64 zmm13,zmm23
vpternlogq zmm11,zmm7,zmm3,150
vpternlogq zmm10,zmm6,zmm2,150
vprorq zmm14,zmm11,63
vpternlogq zmm12,zmm22,zmm16,150
vpternlogq zmm13,zmm17,zmm27,150
vprorq zmm31,zmm12,63
vpternlogq zmm13,zmm19,zmm29,150
vpternlogq zmm10,zmm8,zmm4,150
vpternlogq zmm23,zmm10,zmm14,150
vpternlogq zmm27,zmm10,zmm14,150
vpternlogq zmm29,zmm10,zmm14,150
vpternlogq zmm19,zmm10,zmm14,150
vpternlogq zmm17,zmm10,zmm14,150
vmovdqa64 zmm14,zmm20
vpternlogq zmm20,zmm11,zmm31,150
vpternlogq zmm14,zmm30,zmm24,150
vprorq zmm10,zmm10,63
vpternlogq zmm14,zmm18,zmm25,150
vpternlogq zmm18,zmm11,zmm31,150
vpternlogq zmm16,zmm14,zmm10,150
vpternlogq zmm25,zmm11,zmm31,150
vpternlogq zmm24,zmm11,zmm31,150
vpternlogq zmm30,zmm11,zmm31,150
vprorq zmm31,zmm29,62
vprorq zmm29,zmm13,63
vpternlogq zmm26,zmm14,zmm10,150
vpternlogq zmm0,zmm12,zmm29,150
vprorq zmm11,zmm14,63
vpternlogq zmm2,zmm12,zmm29,150
vprorq zmm2,zmm2,61
vpternlogq zmm3,zmm13,zmm11,150
vpternlogq zmm7,zmm13,zmm11,150
vpternlogq zmm8,zmm12,zmm29,150
vpternlogq zmm4,zmm12,zmm29,150
vpternlogq zmm6,zmm12,zmm29,150
vprorq zmm29,zmm17,20
vpternlogq zmm28,zmm14,zmm10,150
vprorq zmm12,zmm23,63
vpternlogq zmm22,zmm14,zmm10,150
vprorq zmm17,zmm18,43
vprorq zmm18,zmm16,50
vpternlogq zmm1,zmm13,zmm11,150
vprorq zmm16,zmm1,21
vpternlogq zmm21,zmm14,zmm10,150
vprorq zmm14,zmm27,54
vprorq zmm27,zmm25,8
vprorq zmm10,zmm19,19
vprorq zmm19,zmm20,36
vprorq zmm20,zmm21,44
vprorq zmm25,zmm26,37
vprorq zmm21,zmm3,3
vprorq zmm26,zmm7,49
vprorq zmm23,zmm24,39
vpternlogq zmm9,zmm13,zmm11,150
vprorq zmm24,zmm22,56
vpternlogq zmm5,zmm13,zmm11,150
vprorq zmm22,zmm5,58
vmovdqa64 zmm5,zmm16
vmovdqa64 zmm13,zmm21
vmovdqa64 zmm3,zmm10
vprorq zmm4,zmm4,46
vmovdqa64 zmm1,zmm29
vmovdqa64 zmm11,zmm22
vpternlogq zmm1,zmm16,zmm17,0xd2
vpternlogq zmm16,zmm17,zmm18,0xd2
vpternlogq zmm17,zmm18,zmm0,0xd2
vpternlogq zmm18,zmm0,zmm29,0xd2
vpternlogq zmm3,zmm21,zmm19,0xd2
vbroadcasti32x4 zmm15,XMMWORD PTR [rdx+32]
vpternlogq zmm21,zmm19,zmm20,0xd2
vpternlogq zmm19,zmm20,zmm2,0xd2
vpternlogq zmm0,zmm29,zmm5,0xd2
vprorq zmm29,zmm30,9
vprorq zmm30,zmm28,25
vmovdqa64 zmm5,zmm12
vpternlogq zmm5,zmm22,zmm23,0xd2
vprorq zmm8,zmm8,23
vpternlogq zmm22,zmm23,zmm24,0xd2
vpternlogq zmm23,zmm24,zmm4,0xd2
vprorq zmm28,zmm9,2
vmovdqa64 zmm9,zmm31
vpternlogq zmm24,zmm4,zmm12,0xd2
vmovdqa64 zmm7,zmm14
vpternlogq zmm4,zmm12,zmm11,0xd2
vpternlogq zmm20,zmm2,zmm10,0xd2
vpternlogq zmm9,zmm28,zmm29,0xd2
vmovdqa64 zmm11,zmm26
vpternlogq zmm7,zmm26,zmm27,0xd2
vpternlogq zmm26,zmm27,zmm25,0xd2
vmovdqa64 zmm12,zmm28
vpternlogq zmm28,zmm29,zmm30,0xd2
vpternlogq zmm29,zmm30,zmm8,0xd2
vpternlogq zmm2,zmm10,zmm13,0xd2
vpternlogq zmm30,zmm8,zmm31,0xd2
vpternlogq zmm8,zmm31,zmm12,0xd2
vprorq zmm6,zmm6,28
vpternlogq zmm27,zmm25,zmm6,0xd2
vpternlogq zmm25,zmm6,zmm14,0xd2
vpternlogq zmm6,zmm14,zmm11,0xd2
vpxorq zmm0,zmm0,zmm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a0w4
a0w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm31,ymm0
vmovdqa64 ymm13,ymm1
vpternlogq ymm31,ymm19,ymm5,150
vpternlogq ymm31,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vmovdqa64 ymm12,ymm18
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm14,ymm3,ymm24,150
vpternlogq ymm14,ymm26,ymm8,150
vmovdqa64 ymm11,ymm16
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm10,ymm11,63
vpternlogq ymm20,ymm31,ymm10,150
vpternlogq ymm1,ymm31,ymm10,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm31,ymm10,150
vpternlogq ymm22,ymm31,ymm10,150
vpternlogq ymm6,ymm31,ymm10,150
vprorq ymm10,ymm31,63
vprorq ymm31,ymm12,63
vpternlogq ymm3,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm21,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm27,ymm14,ymm10,150
vpternlogq ymm18,ymm14,ymm10,150
vprorq ymm10,ymm14,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm2,ymm13,ymm10,150
vprorq ymm14,ymm13,63
vpternlogq ymm28,ymm12,ymm14,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm7,ymm13,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm0,ymm12,ymm14,150
vprorq ymm31,ymm20,20
vpternlogq ymm16,ymm13,ymm10,150
vpternlogq ymm23,ymm13,ymm10,150
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vprorq ymm9,ymm23,21
vmovdqa64 ymm23,ymm31
vpternlogq ymm30,ymm13,ymm10,150
vprorq ymm10,ymm6,19
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm21,ymm30,3
vpternlogq ymm5,ymm12,ymm14,150
vprorq ymm5,ymm5,61
vprorq ymm13,ymm1,63
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm25,ymm12,ymm14,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vpternlogq ymm19,ymm12,ymm14,150
vprorq ymm14,ymm22,54
vmovdqa64 ymm11,ymm9
vpternlogq ymm23,ymm9,ymm20,0xd2
vprorq ymm22,ymm8,8
vprorq ymm8,ymm18,37
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm2,ymm13
vpternlogq ymm2,ymm27,ymm1,0xd2
vmovdqa64 ymm12,ymm21
vpternlogq ymm26,ymm0,ymm31,0xd2
vpternlogq ymm0,ymm31,ymm11,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vpxorq ymm0,ymm0,ymm15
vmovdqa64 ymm30,ymm10
vprorq ymm28,ymm28,46
vprorq ymm31,ymm29,62
vprorq ymm18,ymm7,49
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vprorq ymm29,ymm3,9
vpternlogq ymm6,ymm17,ymm5,0xd2
vmovdqa64 ymm7,ymm27
vprorq ymm19,ymm19,28
vprorq ymm3,ymm4,25
vprorq ymm4,ymm16,2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm17,ymm5,ymm10,0xd2
vmovdqa64 ymm11,ymm18
vpternlogq ymm24,ymm28,ymm13,0xd2
vpternlogq ymm28,ymm13,ymm7,0xd2
vmovdqa64 ymm13,ymm23
vmovdqa64 ymm16,ymm31
vpternlogq ymm5,ymm10,ymm12,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm10,ymm6,ymm2,150
vmovdqa64 ymm7,ymm14
vpternlogq ymm13,ymm17,ymm27,150
vmovdqa64 ymm12,ymm4
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm14,0xd2
vpternlogq ymm19,ymm14,ymm11,0xd2
vmovdqa64 ymm14,ymm20
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm4,ymm29,ymm3,0xd2
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm31,0xd2
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm14,ymm30,ymm24,150
vpternlogq ymm25,ymm31,ymm12,0xd2
vpternlogq ymm13,ymm19,ymm29,150
vmovdqa64 ymm12,ymm26
vmovdqa64 ymm11,ymm9
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm11,ymm5,ymm1,150
vpternlogq ymm11,ymm7,ymm3,150
vprorq ymm31,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm17,ymm10,ymm31,150
vpternlogq ymm27,ymm10,ymm31,150
vpternlogq ymm19,ymm10,ymm31,150
vpternlogq ymm23,ymm10,ymm31,150
vpternlogq ymm29,ymm10,ymm31,150
vprorq ymm31,ymm12,63
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm14,63
vprorq ymm11,ymm13,63
vpternlogq ymm3,ymm13,ymm31,150
vpternlogq ymm6,ymm12,ymm11,150
vpternlogq ymm0,ymm12,ymm11,150
vpternlogq ymm4,ymm12,ymm11,150
vpternlogq ymm2,ymm12,ymm11,150
vpternlogq ymm8,ymm12,ymm11,150
vprorq ymm12,ymm10,63
vprorq ymm10,ymm19,19
vpternlogq ymm21,ymm14,ymm12,150
vprorq ymm11,ymm17,20
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm2,ymm2,61
vpternlogq ymm16,ymm14,ymm12,150
vprorq ymm21,ymm3,3
vpternlogq ymm22,ymm14,ymm12,150
vmovdqa64 ymm3,ymm10
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm26,ymm14,ymm12,150
vpternlogq ymm7,ymm13,ymm31,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vprorq ymm4,ymm4,46
vpternlogq ymm1,ymm13,ymm31,150
vpternlogq ymm5,ymm13,ymm31,150
vprorq ymm16,ymm1,21
vpternlogq ymm28,ymm14,ymm12,150
vprorq ymm14,ymm27,54
vprorq ymm6,ymm6,28
vpternlogq ymm9,ymm13,ymm31,150
vprorq ymm13,ymm23,63
vmovdqa64 ymm1,ymm11
vprorq ymm23,ymm24,39
vprorq ymm8,ymm8,23
vpternlogq ymm1,ymm16,ymm17,0xd2
vprorq ymm24,ymm22,56
vprorq ymm22,ymm5,58
vprorq ymm12,ymm29,62
vprorq ymm29,ymm30,9
vmovdqa64 ymm31,ymm21
vprorq ymm30,ymm28,25
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm12
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vmovdqa64 ymm5,ymm16
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm11,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vpternlogq ymm0,ymm11,ymm5,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vmovdqa64 ymm5,ymm13
vpternlogq ymm5,ymm22,ymm23,0xd2
vpternlogq ymm2,ymm10,ymm31,0xd2
vmovdqa64 ymm10,ymm22
vprorq ymm27,ymm25,8
vprorq ymm25,ymm26,37
vprorq ymm26,ymm7,49
vmovdqa64 ymm7,ymm14
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vpternlogq ymm24,ymm4,ymm13,0xd2
vmovdqa64 ymm31,ymm26
vmovdqa64 ymm11,ymm28
vpternlogq ymm26,ymm27,ymm25,0xd2
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm4,ymm13,ymm10,0xd2
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm6,ymm14,ymm31,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm30,ymm8,ymm12,0xd2
vpternlogq ymm8,ymm12,ymm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a3w4
a3w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm31,ymm0
vmovdqa64 ymm13,ymm1
vpternlogq ymm31,ymm19,ymm5,150
vpternlogq ymm31,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vmovdqa64 ymm12,ymm18
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm14,ymm3,ymm24,150
vpternlogq ymm14,ymm26,ymm8,150
vmovdqa64 ymm11,ymm16
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm10,ymm11,63
vpternlogq ymm20,ymm31,ymm10,150
vpternlogq ymm1,ymm31,ymm10,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm31,ymm10,150
vpternlogq ymm22,ymm31,ymm10,150
vpternlogq ymm6,ymm31,ymm10,150
vprorq ymm10,ymm31,63
vprorq ymm31,ymm12,63
vpternlogq ymm3,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm21,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm27,ymm14,ymm10,150
vpternlogq ymm18,ymm14,ymm10,150
vprorq ymm10,ymm14,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm2,ymm13,ymm10,150
vprorq ymm14,ymm13,63
vpternlogq ymm28,ymm12,ymm14,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm7,ymm13,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm0,ymm12,ymm14,150
vprorq ymm31,ymm20,20
vpternlogq ymm16,ymm13,ymm10,150
vpternlogq ymm23,ymm13,ymm10,150
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vprorq ymm9,ymm23,21
vmovdqa64 ymm23,ymm31
vpternlogq ymm30,ymm13,ymm10,150
vprorq ymm10,ymm6,19
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm21,ymm30,3
vpternlogq ymm5,ymm12,ymm14,150
vprorq ymm5,ymm5,61
vprorq ymm13,ymm1,63
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm25,ymm12,ymm14,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vpternlogq ymm19,ymm12,ymm14,150
vprorq ymm14,ymm22,54
vmovdqa64 ymm11,ymm9
vpternlogq ymm23,ymm9,ymm20,0xd2
vprorq ymm22,ymm8,8
vprorq ymm8,ymm18,37
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm2,ymm13
vpternlogq ymm2,ymm27,ymm1,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vmovdqa64 ymm12,ymm21
vpternlogq ymm26,ymm0,ymm31,0xd2
vpternlogq ymm0,ymm31,ymm11,0xd2
vpxorq ymm0,ymm0,ymm15
vmovdqa64 ymm30,ymm10
vprorq ymm28,ymm28,46
vprorq ymm31,ymm29,62
vprorq ymm18,ymm7,49
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vprorq ymm29,ymm3,9
vpternlogq ymm6,ymm17,ymm5,0xd2
vmovdqa64 ymm7,ymm27
vprorq ymm19,ymm19,28
vprorq ymm3,ymm4,25
vprorq ymm4,ymm16,2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm17,ymm5,ymm10,0xd2
vmovdqa64 ymm11,ymm18
vpternlogq ymm24,ymm28,ymm13,0xd2
vpternlogq ymm28,ymm13,ymm7,0xd2
vmovdqa64 ymm13,ymm23
vmovdqa64 ymm16,ymm31
vpternlogq ymm5,ymm10,ymm12,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm10,ymm6,ymm2,150
vmovdqa64 ymm7,ymm14
vpternlogq ymm13,ymm17,ymm27,150
vmovdqa64 ymm12,ymm4
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm14,0xd2
vpternlogq ymm19,ymm14,ymm11,0xd2
vmovdqa64 ymm14,ymm20
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm4,ymm29,ymm3,0xd2
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm31,0xd2
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm14,ymm30,ymm24,150
vpternlogq ymm25,ymm31,ymm12,0xd2
vpternlogq ymm13,ymm19,ymm29,150
vmovdqa64 ymm12,ymm26
vmovdqa64 ymm11,ymm9
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm11,ymm5,ymm1,150
vpternlogq ymm11,ymm7,ymm3,150
vprorq ymm31,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm17,ymm10,ymm31,150
vpternlogq ymm27,ymm10,ymm31,150
vpternlogq ymm19,ymm10,ymm31,150
vpternlogq ymm23,ymm10,ymm31,150
vpternlogq ymm29,ymm10,ymm31,150
vprorq ymm31,ymm12,63
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm14,63
vprorq ymm11,ymm13,63
vpternlogq ymm3,ymm13,ymm31,150
vpternlogq ymm6,ymm12,ymm11,150
vpternlogq ymm0,ymm12,ymm11,150
vpternlogq ymm4,ymm12,ymm11,150
vpternlogq ymm2,ymm12,ymm11,150
vpternlogq ymm8,ymm12,ymm11,150
vprorq ymm12,ymm10,63
vprorq ymm10,ymm19,19
vpternlogq ymm21,ymm14,ymm12,150
vprorq ymm11,ymm17,20
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm2,ymm2,61
vpternlogq ymm16,ymm14,ymm12,150
vprorq ymm21,ymm3,3
vpternlogq ymm22,ymm14,ymm12,150
vmovdqa64 ymm3,ymm10
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm26,ymm14,ymm12,150
vpternlogq ymm7,ymm13,ymm31,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vprorq ymm4,ymm4,46
vpternlogq ymm1,ymm13,ymm31,150
vpternlogq ymm5,ymm13,ymm31,150
vprorq ymm16,ymm1,21
vpternlogq ymm28,ymm14,ymm12,150
vprorq ymm14,ymm27,54
vprorq ymm6,ymm6,28
vpternlogq ymm9,ymm13,ymm31,150
vprorq ymm13,ymm23,63
vmovdqa64 ymm1,ymm11
vprorq ymm23,ymm24,39
vprorq ymm8,ymm8,23
vpternlogq ymm1,ymm16,ymm17,0xd2
vprorq ymm24,ymm22,56
vprorq ymm22,ymm5,58
vprorq ymm12,ymm29,62
vprorq ymm29,ymm30,9
vmovdqa64 ymm31,ymm21
vprorq ymm30,ymm28,25
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm12
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vmovdqa64 ymm5,ymm16
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm11,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vpternlogq ymm0,ymm11,ymm5,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vmovdqa64 ymm5,ymm13
vpternlogq ymm5,ymm22,ymm23,0xd2
vpternlogq ymm2,ymm10,ymm31,0xd2
vmovdqa64 ymm10,ymm22
vprorq ymm27,ymm25,8
vprorq ymm25,ymm26,37
vprorq ymm26,ymm7,49
vmovdqa64 ymm7,ymm14
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vpternlogq ymm24,ymm4,ymm13,0xd2
vmovdqa64 ymm31,ymm26
vmovdqa64 ymm11,ymm28
vpternlogq ymm26,ymm27,ymm25,0xd2
vpternlogq ymm27,ymm25,ymm6,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vpternlogq ymm4,ymm13,ymm10,0xd2
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm6,ymm14,ymm31,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm30,ymm8,ymm12,0xd2
vpternlogq ymm8,ymm12,ymm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a8w4
a8w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm31,ymm0
vmovdqa64 ymm13,ymm1
vpternlogq ymm31,ymm19,ymm5,150
vpternlogq ymm31,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vmovdqa64 ymm12,ymm18
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm14,ymm3,ymm24,150
vpternlogq ymm14,ymm26,ymm8,150
vmovdqa64 ymm11,ymm16
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm10,ymm11,63
vpternlogq ymm20,ymm31,ymm10,150
vpternlogq ymm1,ymm31,ymm10,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm31,ymm10,150
vpternlogq ymm22,ymm31,ymm10,150
vpternlogq ymm6,ymm31,ymm10,150
vprorq ymm10,ymm31,63
vprorq ymm31,ymm12,63
vpternlogq ymm3,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm21,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm27,ymm14,ymm10,150
vpternlogq ymm18,ymm14,ymm10,150
vprorq ymm10,ymm14,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm2,ymm13,ymm10,150
vprorq ymm14,ymm13,63
vpternlogq ymm28,ymm12,ymm14,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm7,ymm13,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm0,ymm12,ymm14,150
vprorq ymm31,ymm20,20
vpternlogq ymm16,ymm13,ymm10,150
vpternlogq ymm23,ymm13,ymm10,150
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vprorq ymm9,ymm23,21
vmovdqa64 ymm23,ymm31
vpternlogq ymm30,ymm13,ymm10,150
vprorq ymm10,ymm6,19
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm21,ymm30,3
vpternlogq ymm5,ymm12,ymm14,150
vprorq ymm5,ymm5,61
vprorq ymm13,ymm1,63
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm25,ymm12,ymm14,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vpternlogq ymm19,ymm12,ymm14,150
vprorq ymm14,ymm22,54
vmovdqa64 ymm11,ymm9
vpternlogq ymm23,ymm9,ymm20,0xd2
vprorq ymm22,ymm8,8
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vprorq ymm8,ymm18,37
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm2,ymm13
vpternlogq ymm2,ymm27,ymm1,0xd2
vmovdqa64 ymm12,ymm21
vpternlogq ymm26,ymm0,ymm31,0xd2
vpternlogq ymm0,ymm31,ymm11,0xd2
vpxorq ymm0,ymm0,ymm15
vmovdqa64 ymm30,ymm10
vprorq ymm28,ymm28,46
vprorq ymm31,ymm29,62
vprorq ymm18,ymm7,49
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vprorq ymm29,ymm3,9
vpternlogq ymm6,ymm17,ymm5,0xd2
vmovdqa64 ymm7,ymm27
vprorq ymm19,ymm19,28
vprorq ymm3,ymm4,25
vprorq ymm4,ymm16,2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm17,ymm5,ymm10,0xd2
vmovdqa64 ymm11,ymm18
vpternlogq ymm24,ymm28,ymm13,0xd2
vpternlogq ymm28,ymm13,ymm7,0xd2
vmovdqa64 ymm13,ymm23
vmovdqa64 ymm16,ymm31
vpternlogq ymm5,ymm10,ymm12,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm10,ymm6,ymm2,150
vmovdqa64 ymm7,ymm14
vpternlogq ymm13,ymm17,ymm27,150
vmovdqa64 ymm12,ymm4
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm14,0xd2
vpternlogq ymm19,ymm14,ymm11,0xd2
vmovdqa64 ymm14,ymm20
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm4,ymm29,ymm3,0xd2
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm31,0xd2
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm14,ymm30,ymm24,150
vpternlogq ymm25,ymm31,ymm12,0xd2
vpternlogq ymm13,ymm19,ymm29,150
vmovdqa64 ymm12,ymm26
vmovdqa64 ymm11,ymm9
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm11,ymm5,ymm1,150
vpternlogq ymm11,ymm7,ymm3,150
vprorq ymm31,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm17,ymm10,ymm31,150
vpternlogq ymm27,ymm10,ymm31,150
vpternlogq ymm19,ymm10,ymm31,150
vpternlogq ymm23,ymm10,ymm31,150
vpternlogq ymm29,ymm10,ymm31,150
vprorq ymm31,ymm12,63
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm14,63
vprorq ymm11,ymm13,63
vpternlogq ymm3,ymm13,ymm31,150
vpternlogq ymm6,ymm12,ymm11,150
vpternlogq ymm0,ymm12,ymm11,150
vpternlogq ymm4,ymm12,ymm11,150
vpternlogq ymm2,ymm12,ymm11,150
vpternlogq ymm8,ymm12,ymm11,150
vprorq ymm12,ymm10,63
vprorq ymm10,ymm19,19
vpternlogq ymm21,ymm14,ymm12,150
vprorq ymm11,ymm17,20
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm2,ymm2,61
vpternlogq ymm16,ymm14,ymm12,150
vprorq ymm21,ymm3,3
vpternlogq ymm22,ymm14,ymm12,150
vmovdqa64 ymm3,ymm10
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm26,ymm14,ymm12,150
vpternlogq ymm7,ymm13,ymm31,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vprorq ymm4,ymm4,46
vpternlogq ymm1,ymm13,ymm31,150
vpternlogq ymm5,ymm13,ymm31,150
vprorq ymm16,ymm1,21
vpternlogq ymm28,ymm14,ymm12,150
vprorq ymm14,ymm27,54
vprorq ymm6,ymm6,28
vpternlogq ymm9,ymm13,ymm31,150
vprorq ymm13,ymm23,63
vmovdqa64 ymm1,ymm11
vprorq ymm23,ymm24,39
vprorq ymm8,ymm8,23
vpternlogq ymm1,ymm16,ymm17,0xd2
vprorq ymm24,ymm22,56
vprorq ymm22,ymm5,58
vprorq ymm12,ymm29,62
vprorq ymm29,ymm30,9
vmovdqa64 ymm31,ymm21
vprorq ymm30,ymm28,25
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm12
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vmovdqa64 ymm5,ymm16
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm11,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vpternlogq ymm0,ymm11,ymm5,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vmovdqa64 ymm5,ymm13
vpternlogq ymm5,ymm22,ymm23,0xd2
vpternlogq ymm2,ymm10,ymm31,0xd2
vmovdqa64 ymm10,ymm22
vprorq ymm27,ymm25,8
vprorq ymm25,ymm26,37
vprorq ymm26,ymm7,49
vmovdqa64 ymm7,ymm14
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vpternlogq ymm24,ymm4,ymm13,0xd2
vmovdqa64 ymm31,ymm26
vmovdqa64 ymm11,ymm28
vpternlogq ymm26,ymm27,ymm25,0xd2
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm4,ymm13,ymm10,0xd2
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm6,ymm14,ymm31,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm30,ymm8,ymm12,0xd2
vpternlogq ymm8,ymm12,ymm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a15w4
a15w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm31,ymm0
vmovdqa64 ymm13,ymm1
vpternlogq ymm31,ymm19,ymm5,150
vpternlogq ymm31,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vmovdqa64 ymm12,ymm18
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm14,ymm3,ymm24,150
vpternlogq ymm14,ymm26,ymm8,150
vmovdqa64 ymm11,ymm16
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm10,ymm11,63
vpternlogq ymm20,ymm31,ymm10,150
vpternlogq ymm1,ymm31,ymm10,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm31,ymm10,150
vpternlogq ymm22,ymm31,ymm10,150
vpternlogq ymm6,ymm31,ymm10,150
vprorq ymm10,ymm31,63
vprorq ymm31,ymm12,63
vpternlogq ymm3,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm21,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm27,ymm14,ymm10,150
vpternlogq ymm18,ymm14,ymm10,150
vprorq ymm10,ymm14,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm2,ymm13,ymm10,150
vprorq ymm14,ymm13,63
vpternlogq ymm28,ymm12,ymm14,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm7,ymm13,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm0,ymm12,ymm14,150
vprorq ymm31,ymm20,20
vpternlogq ymm16,ymm13,ymm10,150
vpternlogq ymm23,ymm13,ymm10,150
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vprorq ymm9,ymm23,21
vmovdqa64 ymm23,ymm31
vpternlogq ymm30,ymm13,ymm10,150
vprorq ymm10,ymm6,19
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm21,ymm30,3
vpternlogq ymm5,ymm12,ymm14,150
vprorq ymm5,ymm5,61
vprorq ymm13,ymm1,63
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm25,ymm12,ymm14,150
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vpternlogq ymm19,ymm12,ymm14,150
vprorq ymm14,ymm22,54
vmovdqa64 ymm11,ymm9
vpternlogq ymm23,ymm9,ymm20,0xd2
vprorq ymm22,ymm8,8
vprorq ymm8,ymm18,37
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm2,ymm13
vpternlogq ymm2,ymm27,ymm1,0xd2
vmovdqa64 ymm12,ymm21
vpternlogq ymm26,ymm0,ymm31,0xd2
vpternlogq ymm0,ymm31,ymm11,0xd2
vpxorq ymm0,ymm0,ymm15
vmovdqa64 ymm30,ymm10
vprorq ymm28,ymm28,46
vprorq ymm31,ymm29,62
vprorq ymm18,ymm7,49
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vprorq ymm29,ymm3,9
vpternlogq ymm6,ymm17,ymm5,0xd2
vmovdqa64 ymm7,ymm27
vprorq ymm19,ymm19,28
vprorq ymm3,ymm4,25
vprorq ymm4,ymm16,2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm17,ymm5,ymm10,0xd2
vmovdqa64 ymm11,ymm18
vpternlogq ymm24,ymm28,ymm13,0xd2
vpternlogq ymm28,ymm13,ymm7,0xd2
vmovdqa64 ymm13,ymm23
vmovdqa64 ymm16,ymm31
vpternlogq ymm5,ymm10,ymm12,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm10,ymm6,ymm2,150
vmovdqa64 ymm7,ymm14
vpternlogq ymm13,ymm17,ymm27,150
vmovdqa64 ymm12,ymm4
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm14,0xd2
vpternlogq ymm19,ymm14,ymm11,0xd2
vmovdqa64 ymm14,ymm20
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm4,ymm29,ymm3,0xd2
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm31,0xd2
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm14,ymm30,ymm24,150
vpternlogq ymm25,ymm31,ymm12,0xd2
vpternlogq ymm13,ymm19,ymm29,150
vmovdqa64 ymm12,ymm26
vmovdqa64 ymm11,ymm9
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm11,ymm5,ymm1,150
vpternlogq ymm11,ymm7,ymm3,150
vprorq ymm31,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm17,ymm10,ymm31,150
vpternlogq ymm27,ymm10,ymm31,150
vpternlogq ymm19,ymm10,ymm31,150
vpternlogq ymm23,ymm10,ymm31,150
vpternlogq ymm29,ymm10,ymm31,150
vprorq ymm31,ymm12,63
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm14,63
vprorq ymm11,ymm13,63
vpternlogq ymm3,ymm13,ymm31,150
vpternlogq ymm6,ymm12,ymm11,150
vpternlogq ymm0,ymm12,ymm11,150
vpternlogq ymm4,ymm12,ymm11,150
vpternlogq ymm2,ymm12,ymm11,150
vpternlogq ymm8,ymm12,ymm11,150
vprorq ymm12,ymm10,63
vprorq ymm10,ymm19,19
vpternlogq ymm21,ymm14,ymm12,150
vprorq ymm11,ymm17,20
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm2,ymm2,61
vpternlogq ymm16,ymm14,ymm12,150
vprorq ymm21,ymm3,3
vpternlogq ymm22,ymm14,ymm12,150
vmovdqa64 ymm3,ymm10
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm26,ymm14,ymm12,150
vpternlogq ymm7,ymm13,ymm31,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vprorq ymm4,ymm4,46
vpternlogq ymm1,ymm13,ymm31,150
vpternlogq ymm5,ymm13,ymm31,150
vprorq ymm16,ymm1,21
vpternlogq ymm28,ymm14,ymm12,150
vprorq ymm14,ymm27,54
vprorq ymm6,ymm6,28
vpternlogq ymm9,ymm13,ymm31,150
vprorq ymm13,ymm23,63
vmovdqa64 ymm1,ymm11
vprorq ymm23,ymm24,39
vprorq ymm8,ymm8,23
vpternlogq ymm1,ymm16,ymm17,0xd2
vprorq ymm24,ymm22,56
vprorq ymm22,ymm5,58
vprorq ymm12,ymm29,62
vprorq ymm29,ymm30,9
vmovdqa64 ymm31,ymm21
vprorq ymm30,ymm28,25
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm12
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vmovdqa64 ymm5,ymm16
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm11,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vpternlogq ymm0,ymm11,ymm5,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vmovdqa64 ymm5,ymm13
vpternlogq ymm5,ymm22,ymm23,0xd2
vpternlogq ymm2,ymm10,ymm31,0xd2
vmovdqa64 ymm10,ymm22
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vprorq ymm27,ymm25,8
vprorq ymm25,ymm26,37
vprorq ymm26,ymm7,49
vmovdqa64 ymm7,ymm14
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vpternlogq ymm24,ymm4,ymm13,0xd2
vmovdqa64 ymm31,ymm26
vmovdqa64 ymm11,ymm28
vpternlogq ymm26,ymm27,ymm25,0xd2
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm4,ymm13,ymm10,0xd2
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm6,ymm14,ymm31,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm30,ymm8,ymm12,0xd2
vpternlogq ymm8,ymm12,ymm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl a30w4
a30w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm31,ymm0
vmovdqa64 ymm13,ymm1
vpternlogq ymm31,ymm19,ymm5,150
vpternlogq ymm31,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vmovdqa64 ymm12,ymm18
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm14,ymm3,ymm24,150
vpternlogq ymm14,ymm26,ymm8,150
vmovdqa64 ymm11,ymm16
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm10,ymm11,63
vpternlogq ymm20,ymm31,ymm10,150
vpternlogq ymm1,ymm31,ymm10,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm31,ymm10,150
vpternlogq ymm22,ymm31,ymm10,150
vpternlogq ymm6,ymm31,ymm10,150
vprorq ymm10,ymm31,63
vprorq ymm31,ymm12,63
vpternlogq ymm3,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm21,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm27,ymm14,ymm10,150
vpternlogq ymm18,ymm14,ymm10,150
vprorq ymm10,ymm14,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm2,ymm13,ymm10,150
vprorq ymm14,ymm13,63
vpternlogq ymm28,ymm12,ymm14,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm7,ymm13,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm0,ymm12,ymm14,150
vprorq ymm31,ymm20,20
vpternlogq ymm16,ymm13,ymm10,150
vpternlogq ymm23,ymm13,ymm10,150
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vprorq ymm9,ymm23,21
vmovdqa64 ymm23,ymm31
vpternlogq ymm30,ymm13,ymm10,150
vprorq ymm10,ymm6,19
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm21,ymm30,3
vpternlogq ymm5,ymm12,ymm14,150
vprorq ymm5,ymm5,61
vprorq ymm13,ymm1,63
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm25,ymm12,ymm14,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vpternlogq ymm19,ymm12,ymm14,150
vprorq ymm14,ymm22,54
vmovdqa64 ymm11,ymm9
vpternlogq ymm23,ymm9,ymm20,0xd2
vprorq ymm22,ymm8,8
vprorq ymm8,ymm18,37
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm2,ymm13
vpternlogq ymm2,ymm27,ymm1,0xd2
vmovdqa64 ymm12,ymm21
vpternlogq ymm26,ymm0,ymm31,0xd2
vpternlogq ymm0,ymm31,ymm11,0xd2
vpxorq ymm0,ymm0,ymm15
vmovdqa64 ymm30,ymm10
vprorq ymm28,ymm28,46
vprorq ymm31,ymm29,62
vprorq ymm18,ymm7,49
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vprorq ymm29,ymm3,9
vpternlogq ymm6,ymm17,ymm5,0xd2
vmovdqa64 ymm7,ymm27
vprorq ymm19,ymm19,28
vprorq ymm3,ymm4,25
vprorq ymm4,ymm16,2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm17,ymm5,ymm10,0xd2
vmovdqa64 ymm11,ymm18
vpternlogq ymm24,ymm28,ymm13,0xd2
vpternlogq ymm28,ymm13,ymm7,0xd2
vmovdqa64 ymm13,ymm23
vmovdqa64 ymm16,ymm31
vpternlogq ymm5,ymm10,ymm12,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm10,ymm6,ymm2,150
vmovdqa64 ymm7,ymm14
vpternlogq ymm13,ymm17,ymm27,150
vmovdqa64 ymm12,ymm4
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm14,0xd2
vpternlogq ymm19,ymm14,ymm11,0xd2
vmovdqa64 ymm14,ymm20
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm4,ymm29,ymm3,0xd2
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm31,0xd2
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm14,ymm30,ymm24,150
vpternlogq ymm25,ymm31,ymm12,0xd2
vpternlogq ymm13,ymm19,ymm29,150
vmovdqa64 ymm12,ymm26
vmovdqa64 ymm11,ymm9
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm11,ymm5,ymm1,150
vpternlogq ymm11,ymm7,ymm3,150
vprorq ymm31,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm17,ymm10,ymm31,150
vpternlogq ymm27,ymm10,ymm31,150
vpternlogq ymm19,ymm10,ymm31,150
vpternlogq ymm23,ymm10,ymm31,150
vpternlogq ymm29,ymm10,ymm31,150
vprorq ymm31,ymm12,63
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm14,63
vprorq ymm11,ymm13,63
vpternlogq ymm3,ymm13,ymm31,150
vpternlogq ymm6,ymm12,ymm11,150
vpternlogq ymm0,ymm12,ymm11,150
vpternlogq ymm4,ymm12,ymm11,150
vpternlogq ymm2,ymm12,ymm11,150
vpternlogq ymm8,ymm12,ymm11,150
vprorq ymm12,ymm10,63
vprorq ymm10,ymm19,19
vpternlogq ymm21,ymm14,ymm12,150
vprorq ymm11,ymm17,20
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm2,ymm2,61
vpternlogq ymm16,ymm14,ymm12,150
vprorq ymm21,ymm3,3
vpternlogq ymm22,ymm14,ymm12,150
vmovdqa64 ymm3,ymm10
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm26,ymm14,ymm12,150
vpternlogq ymm7,ymm13,ymm31,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vprorq ymm4,ymm4,46
vpternlogq ymm1,ymm13,ymm31,150
vpternlogq ymm5,ymm13,ymm31,150
vprorq ymm16,ymm1,21
vpternlogq ymm28,ymm14,ymm12,150
vprorq ymm14,ymm27,54
vprorq ymm6,ymm6,28
vpternlogq ymm9,ymm13,ymm31,150
vprorq ymm13,ymm23,63
vmovdqa64 ymm1,ymm11
vprorq ymm23,ymm24,39
vprorq ymm8,ymm8,23
vpternlogq ymm1,ymm16,ymm17,0xd2
vprorq ymm24,ymm22,56
vprorq ymm22,ymm5,58
vprorq ymm12,ymm29,62
vprorq ymm29,ymm30,9
vmovdqa64 ymm31,ymm21
vprorq ymm30,ymm28,25
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm12
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vmovdqa64 ymm5,ymm16
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm11,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vpternlogq ymm0,ymm11,ymm5,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vmovdqa64 ymm5,ymm13
vpternlogq ymm5,ymm22,ymm23,0xd2
vpternlogq ymm2,ymm10,ymm31,0xd2
vmovdqa64 ymm10,ymm22
vprorq ymm27,ymm25,8
vprorq ymm25,ymm26,37
vprorq ymm26,ymm7,49
vmovdqa64 ymm7,ymm14
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vpternlogq ymm24,ymm4,ymm13,0xd2
vmovdqa64 ymm31,ymm26
vmovdqa64 ymm11,ymm28
vpternlogq ymm26,ymm27,ymm25,0xd2
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm4,ymm13,ymm10,0xd2
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm6,ymm14,ymm31,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm30,ymm8,ymm12,0xd2
vpternlogq ymm8,ymm12,ymm11,0xd2
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b0w4
b0w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm10,ymm0
vmovdqa64 ymm12,ymm18
vpternlogq ymm14,ymm3,ymm24,150
vmovdqa64 ymm11,ymm16
vmovdqa64 ymm13,ymm1
vpternlogq ymm10,ymm19,ymm5,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm10,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm31,ymm11,63
vpternlogq ymm22,ymm10,ymm31,150
vpternlogq ymm14,ymm26,ymm8,150
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm10,ymm31,150
vpternlogq ymm1,ymm10,ymm31,150
vpternlogq ymm20,ymm10,ymm31,150
vpternlogq ymm6,ymm10,ymm31,150
vprorq ymm10,ymm10,63
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm27,ymm14,ymm10,150
vprorq ymm31,ymm12,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm3,ymm11,ymm31,150
vprorq ymm31,ymm13,63
vpternlogq ymm5,ymm12,ymm31,150
vpternlogq ymm28,ymm12,ymm31,150
vprorq ymm11,ymm14,63
vpternlogq ymm19,ymm12,ymm31,150
vpternlogq ymm30,ymm13,ymm11,150
vpternlogq ymm0,ymm12,ymm31,150
vpternlogq ymm25,ymm12,ymm31,150
vprorq ymm12,ymm20,20
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vpternlogq ymm23,ymm13,ymm11,150
vprorq ymm31,ymm22,54
vprorq ymm22,ymm6,19
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm9,ymm23,21
vprorq ymm28,ymm28,46
vprorq ymm5,ymm5,61
vpternlogq ymm18,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vprorq ymm14,ymm1,63
vprorq ymm21,ymm30,3
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm2,ymm13,ymm11,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vmovdqa64 ymm30,ymm22
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm16,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vprorq ymm13,ymm29,62
vmovdqa64 ymm2,ymm9
vmovdqa64 ymm23,ymm12
vprorq ymm29,ymm3,9
vpternlogq ymm23,ymm9,ymm20,0xd2
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm11,ymm21
vpternlogq ymm26,ymm0,ymm12,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vpternlogq ymm6,ymm17,ymm5,0xd2
vpternlogq ymm17,ymm5,ymm22,0xd2
vpternlogq ymm5,ymm22,ymm11,0xd2
vprorq ymm22,ymm8,8
vmovdqa64 ymm10,ymm27
vprorq ymm8,ymm18,37
vmovdqa64 ymm11,ymm9
vprorq ymm18,ymm7,49
vmovdqa64 ymm7,ymm31
vprorq ymm3,ymm4,25
vpternlogq ymm0,ymm12,ymm2,0xd2
vmovdqa64 ymm2,ymm14
vpternlogq ymm2,ymm27,ymm1,0xd2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm24,ymm28,ymm14,0xd2
vprorq ymm4,ymm16,2
vmovdqa64 ymm16,ymm13
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm11,ymm5,ymm1,150
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm28,ymm14,ymm10,0xd2
vmovdqa64 ymm10,ymm18
vprorq ymm19,ymm19,28
vmovdqa64 ymm12,ymm26
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm31,0xd2
vpternlogq ymm19,ymm31,ymm10,0xd2
vmovdqa64 ymm14,ymm4
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm4,ymm29,ymm3,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm13,0xd2
vpternlogq ymm25,ymm13,ymm14,0xd2
vmovdqa64 ymm13,ymm23
vpternlogq ymm11,ymm7,ymm3,150
vpternlogq ymm10,ymm6,ymm2,150
vprorq ymm14,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm13,ymm17,ymm27,150
vprorq ymm31,ymm12,63
vpternlogq ymm13,ymm19,ymm29,150
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm23,ymm10,ymm14,150
vpternlogq ymm27,ymm10,ymm14,150
vpternlogq ymm29,ymm10,ymm14,150
vpternlogq ymm19,ymm10,ymm14,150
vpternlogq ymm17,ymm10,ymm14,150
vmovdqa64 ymm14,ymm20
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm14,ymm30,ymm24,150
vprorq ymm10,ymm10,63
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm16,ymm14,ymm10,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm29,62
vprorq ymm29,ymm13,63
vpternlogq ymm26,ymm14,ymm10,150
vpternlogq ymm0,ymm12,ymm29,150
vprorq ymm11,ymm14,63
vpternlogq ymm2,ymm12,ymm29,150
vprorq ymm2,ymm2,61
vpternlogq ymm3,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vpternlogq ymm8,ymm12,ymm29,150
vpternlogq ymm4,ymm12,ymm29,150
vpternlogq ymm6,ymm12,ymm29,150
vprorq ymm29,ymm17,20
vpternlogq ymm28,ymm14,ymm10,150
vprorq ymm12,ymm23,63
vpternlogq ymm22,ymm14,ymm10,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vpternlogq ymm1,ymm13,ymm11,150
vprorq ymm16,ymm1,21
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm14,ymm27,54
vprorq ymm27,ymm25,8
vprorq ymm10,ymm19,19
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm25,ymm26,37
vprorq ymm21,ymm3,3
vprorq ymm26,ymm7,49
vprorq ymm23,ymm24,39
vpternlogq ymm9,ymm13,ymm11,150
vprorq ymm24,ymm22,56
vpternlogq ymm5,ymm13,ymm11,150
vprorq ymm22,ymm5,58
vmovdqa64 ymm5,ymm16
vmovdqa64 ymm13,ymm21
vmovdqa64 ymm3,ymm10
vprorq ymm4,ymm4,46
vmovdqa64 ymm1,ymm29
vmovdqa64 ymm11,ymm22
vpternlogq ymm1,ymm16,ymm17,0xd2
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm29,0xd2
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vpternlogq ymm0,ymm29,ymm5,0xd2
vprorq ymm29,ymm30,9
vprorq ymm30,ymm28,25
vmovdqa64 ymm5,ymm12
vpternlogq ymm5,ymm22,ymm23,0xd2
vprorq ymm8,ymm8,23
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm31
vpternlogq ymm24,ymm4,ymm12,0xd2
vmovdqa64 ymm7,ymm14
vpternlogq ymm4,ymm12,ymm11,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vmovdqa64 ymm11,ymm26
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm26,ymm27,ymm25,0xd2
vmovdqa64 ymm12,ymm28
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm2,ymm10,ymm13,0xd2
vpternlogq ymm30,ymm8,ymm31,0xd2
vpternlogq ymm8,ymm31,ymm12,0xd2
vprorq ymm6,ymm6,28
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpternlogq ymm6,ymm14,ymm11,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vpxorq ymm0,ymm0,ymm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b3w4
b3w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm10,ymm0
vmovdqa64 ymm12,ymm18
vpternlogq ymm14,ymm3,ymm24,150
vmovdqa64 ymm11,ymm16
vmovdqa64 ymm13,ymm1
vpternlogq ymm10,ymm19,ymm5,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm10,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm31,ymm11,63
vpternlogq ymm22,ymm10,ymm31,150
vpternlogq ymm14,ymm26,ymm8,150
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm10,ymm31,150
vpternlogq ymm1,ymm10,ymm31,150
vpternlogq ymm20,ymm10,ymm31,150
vpternlogq ymm6,ymm10,ymm31,150
vprorq ymm10,ymm10,63
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm27,ymm14,ymm10,150
vprorq ymm31,ymm12,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm3,ymm11,ymm31,150
vprorq ymm31,ymm13,63
vpternlogq ymm5,ymm12,ymm31,150
vpternlogq ymm28,ymm12,ymm31,150
vprorq ymm11,ymm14,63
vpternlogq ymm19,ymm12,ymm31,150
vpternlogq ymm30,ymm13,ymm11,150
vpternlogq ymm0,ymm12,ymm31,150
vpternlogq ymm25,ymm12,ymm31,150
vprorq ymm12,ymm20,20
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vpternlogq ymm23,ymm13,ymm11,150
vprorq ymm31,ymm22,54
vprorq ymm22,ymm6,19
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm9,ymm23,21
vprorq ymm28,ymm28,46
vprorq ymm5,ymm5,61
vpternlogq ymm18,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vprorq ymm14,ymm1,63
vprorq ymm21,ymm30,3
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm2,ymm13,ymm11,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vmovdqa64 ymm30,ymm22
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm16,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vprorq ymm13,ymm29,62
vmovdqa64 ymm2,ymm9
vmovdqa64 ymm23,ymm12
vprorq ymm29,ymm3,9
vpternlogq ymm23,ymm9,ymm20,0xd2
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm11,ymm21
vpternlogq ymm26,ymm0,ymm12,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vpternlogq ymm6,ymm17,ymm5,0xd2
vpternlogq ymm17,ymm5,ymm22,0xd2
vpternlogq ymm5,ymm22,ymm11,0xd2
vprorq ymm22,ymm8,8
vmovdqa64 ymm10,ymm27
vprorq ymm8,ymm18,37
vmovdqa64 ymm11,ymm9
vprorq ymm18,ymm7,49
vmovdqa64 ymm7,ymm31
vprorq ymm3,ymm4,25
vpternlogq ymm0,ymm12,ymm2,0xd2
vmovdqa64 ymm2,ymm14
vpternlogq ymm2,ymm27,ymm1,0xd2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm24,ymm28,ymm14,0xd2
vprorq ymm4,ymm16,2
vmovdqa64 ymm16,ymm13
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm11,ymm5,ymm1,150
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm28,ymm14,ymm10,0xd2
vmovdqa64 ymm10,ymm18
vprorq ymm19,ymm19,28
vmovdqa64 ymm12,ymm26
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm31,0xd2
vpternlogq ymm19,ymm31,ymm10,0xd2
vmovdqa64 ymm14,ymm4
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm4,ymm29,ymm3,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm13,0xd2
vpternlogq ymm25,ymm13,ymm14,0xd2
vmovdqa64 ymm13,ymm23
vpternlogq ymm11,ymm7,ymm3,150
vpternlogq ymm10,ymm6,ymm2,150
vprorq ymm14,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm13,ymm17,ymm27,150
vprorq ymm31,ymm12,63
vpternlogq ymm13,ymm19,ymm29,150
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm23,ymm10,ymm14,150
vpternlogq ymm27,ymm10,ymm14,150
vpternlogq ymm29,ymm10,ymm14,150
vpternlogq ymm19,ymm10,ymm14,150
vpternlogq ymm17,ymm10,ymm14,150
vmovdqa64 ymm14,ymm20
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm14,ymm30,ymm24,150
vprorq ymm10,ymm10,63
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm16,ymm14,ymm10,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm29,62
vprorq ymm29,ymm13,63
vpternlogq ymm26,ymm14,ymm10,150
vpternlogq ymm0,ymm12,ymm29,150
vprorq ymm11,ymm14,63
vpternlogq ymm2,ymm12,ymm29,150
vprorq ymm2,ymm2,61
vpternlogq ymm3,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vpternlogq ymm8,ymm12,ymm29,150
vpternlogq ymm4,ymm12,ymm29,150
vpternlogq ymm6,ymm12,ymm29,150
vprorq ymm29,ymm17,20
vpternlogq ymm28,ymm14,ymm10,150
vprorq ymm12,ymm23,63
vpternlogq ymm22,ymm14,ymm10,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vpternlogq ymm1,ymm13,ymm11,150
vprorq ymm16,ymm1,21
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm14,ymm27,54
vprorq ymm27,ymm25,8
vprorq ymm10,ymm19,19
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm25,ymm26,37
vprorq ymm21,ymm3,3
vprorq ymm26,ymm7,49
vprorq ymm23,ymm24,39
vpternlogq ymm9,ymm13,ymm11,150
vprorq ymm24,ymm22,56
vpternlogq ymm5,ymm13,ymm11,150
vprorq ymm22,ymm5,58
vmovdqa64 ymm5,ymm16
vmovdqa64 ymm13,ymm21
vmovdqa64 ymm3,ymm10
vprorq ymm4,ymm4,46
vmovdqa64 ymm1,ymm29
vmovdqa64 ymm11,ymm22
vpternlogq ymm1,ymm16,ymm17,0xd2
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm29,0xd2
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vpternlogq ymm0,ymm29,ymm5,0xd2
vprorq ymm29,ymm30,9
vprorq ymm30,ymm28,25
vmovdqa64 ymm5,ymm12
vpternlogq ymm5,ymm22,ymm23,0xd2
vprorq ymm8,ymm8,23
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm31
vpternlogq ymm24,ymm4,ymm12,0xd2
vmovdqa64 ymm7,ymm14
vpternlogq ymm4,ymm12,ymm11,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vmovdqa64 ymm11,ymm26
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm26,ymm27,ymm25,0xd2
vmovdqa64 ymm12,ymm28
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm2,ymm10,ymm13,0xd2
vpternlogq ymm30,ymm8,ymm31,0xd2
vpternlogq ymm8,ymm31,ymm12,0xd2
vprorq ymm6,ymm6,28
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpternlogq ymm6,ymm14,ymm11,0xd2
vpxorq ymm0,ymm0,ymm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b8w4
b8w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm10,ymm0
vmovdqa64 ymm12,ymm18
vpternlogq ymm14,ymm3,ymm24,150
vmovdqa64 ymm11,ymm16
vmovdqa64 ymm13,ymm1
vpternlogq ymm10,ymm19,ymm5,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm10,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm31,ymm11,63
vpternlogq ymm22,ymm10,ymm31,150
vpternlogq ymm14,ymm26,ymm8,150
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm10,ymm31,150
vpternlogq ymm1,ymm10,ymm31,150
vpternlogq ymm20,ymm10,ymm31,150
vpternlogq ymm6,ymm10,ymm31,150
vprorq ymm10,ymm10,63
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm27,ymm14,ymm10,150
vprorq ymm31,ymm12,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm3,ymm11,ymm31,150
vprorq ymm31,ymm13,63
vpternlogq ymm5,ymm12,ymm31,150
vpternlogq ymm28,ymm12,ymm31,150
vprorq ymm11,ymm14,63
vpternlogq ymm19,ymm12,ymm31,150
vpternlogq ymm30,ymm13,ymm11,150
vpternlogq ymm0,ymm12,ymm31,150
vpternlogq ymm25,ymm12,ymm31,150
vprorq ymm12,ymm20,20
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vpternlogq ymm23,ymm13,ymm11,150
vprorq ymm31,ymm22,54
vprorq ymm22,ymm6,19
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm9,ymm23,21
vprorq ymm28,ymm28,46
vprorq ymm5,ymm5,61
vpternlogq ymm18,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vprorq ymm14,ymm1,63
vprorq ymm21,ymm30,3
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm2,ymm13,ymm11,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vmovdqa64 ymm30,ymm22
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm16,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vprorq ymm13,ymm29,62
vmovdqa64 ymm2,ymm9
vmovdqa64 ymm23,ymm12
vprorq ymm29,ymm3,9
vpternlogq ymm23,ymm9,ymm20,0xd2
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm11,ymm21
vpternlogq ymm26,ymm0,ymm12,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vpternlogq ymm6,ymm17,ymm5,0xd2
vpternlogq ymm17,ymm5,ymm22,0xd2
vpternlogq ymm5,ymm22,ymm11,0xd2
vprorq ymm22,ymm8,8
vmovdqa64 ymm10,ymm27
vprorq ymm8,ymm18,37
vmovdqa64 ymm11,ymm9
vprorq ymm18,ymm7,49
vmovdqa64 ymm7,ymm31
vprorq ymm3,ymm4,25
vpternlogq ymm0,ymm12,ymm2,0xd2
vmovdqa64 ymm2,ymm14
vpternlogq ymm2,ymm27,ymm1,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm24,ymm28,ymm14,0xd2
vprorq ymm4,ymm16,2
vmovdqa64 ymm16,ymm13
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm11,ymm5,ymm1,150
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm28,ymm14,ymm10,0xd2
vmovdqa64 ymm10,ymm18
vprorq ymm19,ymm19,28
vmovdqa64 ymm12,ymm26
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm31,0xd2
vpternlogq ymm19,ymm31,ymm10,0xd2
vmovdqa64 ymm14,ymm4
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm4,ymm29,ymm3,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm13,0xd2
vpternlogq ymm25,ymm13,ymm14,0xd2
vmovdqa64 ymm13,ymm23
vpternlogq ymm11,ymm7,ymm3,150
vpternlogq ymm10,ymm6,ymm2,150
vprorq ymm14,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm13,ymm17,ymm27,150
vprorq ymm31,ymm12,63
vpternlogq ymm13,ymm19,ymm29,150
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm23,ymm10,ymm14,150
vpternlogq ymm27,ymm10,ymm14,150
vpternlogq ymm29,ymm10,ymm14,150
vpternlogq ymm19,ymm10,ymm14,150
vpternlogq ymm17,ymm10,ymm14,150
vmovdqa64 ymm14,ymm20
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm14,ymm30,ymm24,150
vprorq ymm10,ymm10,63
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm16,ymm14,ymm10,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm29,62
vprorq ymm29,ymm13,63
vpternlogq ymm26,ymm14,ymm10,150
vpternlogq ymm0,ymm12,ymm29,150
vprorq ymm11,ymm14,63
vpternlogq ymm2,ymm12,ymm29,150
vprorq ymm2,ymm2,61
vpternlogq ymm3,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vpternlogq ymm8,ymm12,ymm29,150
vpternlogq ymm4,ymm12,ymm29,150
vpternlogq ymm6,ymm12,ymm29,150
vprorq ymm29,ymm17,20
vpternlogq ymm28,ymm14,ymm10,150
vprorq ymm12,ymm23,63
vpternlogq ymm22,ymm14,ymm10,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vpternlogq ymm1,ymm13,ymm11,150
vprorq ymm16,ymm1,21
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm14,ymm27,54
vprorq ymm27,ymm25,8
vprorq ymm10,ymm19,19
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm25,ymm26,37
vprorq ymm21,ymm3,3
vprorq ymm26,ymm7,49
vprorq ymm23,ymm24,39
vpternlogq ymm9,ymm13,ymm11,150
vprorq ymm24,ymm22,56
vpternlogq ymm5,ymm13,ymm11,150
vprorq ymm22,ymm5,58
vmovdqa64 ymm5,ymm16
vmovdqa64 ymm13,ymm21
vmovdqa64 ymm3,ymm10
vprorq ymm4,ymm4,46
vmovdqa64 ymm1,ymm29
vmovdqa64 ymm11,ymm22
vpternlogq ymm1,ymm16,ymm17,0xd2
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm29,0xd2
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vpternlogq ymm0,ymm29,ymm5,0xd2
vprorq ymm29,ymm30,9
vprorq ymm30,ymm28,25
vmovdqa64 ymm5,ymm12
vpternlogq ymm5,ymm22,ymm23,0xd2
vprorq ymm8,ymm8,23
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm31
vpternlogq ymm24,ymm4,ymm12,0xd2
vmovdqa64 ymm7,ymm14
vpternlogq ymm4,ymm12,ymm11,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vmovdqa64 ymm11,ymm26
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm26,ymm27,ymm25,0xd2
vmovdqa64 ymm12,ymm28
vpternlogq ymm28,ymm29,ymm30,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm2,ymm10,ymm13,0xd2
vpternlogq ymm30,ymm8,ymm31,0xd2
vpternlogq ymm8,ymm31,ymm12,0xd2
vprorq ymm6,ymm6,28
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpternlogq ymm6,ymm14,ymm11,0xd2
vpxorq ymm0,ymm0,ymm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b15w4
b15w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm10,ymm0
vmovdqa64 ymm12,ymm18
vpternlogq ymm14,ymm3,ymm24,150
vmovdqa64 ymm11,ymm16
vmovdqa64 ymm13,ymm1
vpternlogq ymm10,ymm19,ymm5,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm10,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm31,ymm11,63
vpternlogq ymm22,ymm10,ymm31,150
vpternlogq ymm14,ymm26,ymm8,150
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm10,ymm31,150
vpternlogq ymm1,ymm10,ymm31,150
vpternlogq ymm20,ymm10,ymm31,150
vpternlogq ymm6,ymm10,ymm31,150
vprorq ymm10,ymm10,63
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm27,ymm14,ymm10,150
vprorq ymm31,ymm12,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm3,ymm11,ymm31,150
vprorq ymm31,ymm13,63
vpternlogq ymm5,ymm12,ymm31,150
vpternlogq ymm28,ymm12,ymm31,150
vprorq ymm11,ymm14,63
vpternlogq ymm19,ymm12,ymm31,150
vpternlogq ymm30,ymm13,ymm11,150
vpternlogq ymm0,ymm12,ymm31,150
vpternlogq ymm25,ymm12,ymm31,150
vprorq ymm12,ymm20,20
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vpternlogq ymm23,ymm13,ymm11,150
vprorq ymm31,ymm22,54
vprorq ymm22,ymm6,19
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm9,ymm23,21
vprorq ymm28,ymm28,46
vprorq ymm5,ymm5,61
vpternlogq ymm18,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vprorq ymm14,ymm1,63
vprorq ymm21,ymm30,3
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm2,ymm13,ymm11,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vmovdqa64 ymm30,ymm22
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm16,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vprorq ymm13,ymm29,62
vmovdqa64 ymm2,ymm9
vmovdqa64 ymm23,ymm12
vprorq ymm29,ymm3,9
vpternlogq ymm23,ymm9,ymm20,0xd2
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm11,ymm21
vpternlogq ymm26,ymm0,ymm12,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vpternlogq ymm6,ymm17,ymm5,0xd2
vpternlogq ymm17,ymm5,ymm22,0xd2
vpternlogq ymm5,ymm22,ymm11,0xd2
vprorq ymm22,ymm8,8
vmovdqa64 ymm10,ymm27
vprorq ymm8,ymm18,37
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vmovdqa64 ymm11,ymm9
vprorq ymm18,ymm7,49
vmovdqa64 ymm7,ymm31
vprorq ymm3,ymm4,25
vpternlogq ymm0,ymm12,ymm2,0xd2
vmovdqa64 ymm2,ymm14
vpternlogq ymm2,ymm27,ymm1,0xd2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm24,ymm28,ymm14,0xd2
vprorq ymm4,ymm16,2
vmovdqa64 ymm16,ymm13
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm11,ymm5,ymm1,150
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm28,ymm14,ymm10,0xd2
vmovdqa64 ymm10,ymm18
vprorq ymm19,ymm19,28
vmovdqa64 ymm12,ymm26
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm31,0xd2
vpternlogq ymm19,ymm31,ymm10,0xd2
vmovdqa64 ymm14,ymm4
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm4,ymm29,ymm3,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm13,0xd2
vpternlogq ymm25,ymm13,ymm14,0xd2
vmovdqa64 ymm13,ymm23
vpternlogq ymm11,ymm7,ymm3,150
vpternlogq ymm10,ymm6,ymm2,150
vprorq ymm14,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm13,ymm17,ymm27,150
vprorq ymm31,ymm12,63
vpternlogq ymm13,ymm19,ymm29,150
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm23,ymm10,ymm14,150
vpternlogq ymm27,ymm10,ymm14,150
vpternlogq ymm29,ymm10,ymm14,150
vpternlogq ymm19,ymm10,ymm14,150
vpternlogq ymm17,ymm10,ymm14,150
vmovdqa64 ymm14,ymm20
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm14,ymm30,ymm24,150
vprorq ymm10,ymm10,63
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm16,ymm14,ymm10,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm29,62
vprorq ymm29,ymm13,63
vpternlogq ymm26,ymm14,ymm10,150
vpternlogq ymm0,ymm12,ymm29,150
vprorq ymm11,ymm14,63
vpternlogq ymm2,ymm12,ymm29,150
vprorq ymm2,ymm2,61
vpternlogq ymm3,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vpternlogq ymm8,ymm12,ymm29,150
vpternlogq ymm4,ymm12,ymm29,150
vpternlogq ymm6,ymm12,ymm29,150
vprorq ymm29,ymm17,20
vpternlogq ymm28,ymm14,ymm10,150
vprorq ymm12,ymm23,63
vpternlogq ymm22,ymm14,ymm10,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vpternlogq ymm1,ymm13,ymm11,150
vprorq ymm16,ymm1,21
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm14,ymm27,54
vprorq ymm27,ymm25,8
vprorq ymm10,ymm19,19
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm25,ymm26,37
vprorq ymm21,ymm3,3
vprorq ymm26,ymm7,49
vprorq ymm23,ymm24,39
vpternlogq ymm9,ymm13,ymm11,150
vprorq ymm24,ymm22,56
vpternlogq ymm5,ymm13,ymm11,150
vprorq ymm22,ymm5,58
vmovdqa64 ymm5,ymm16
vmovdqa64 ymm13,ymm21
vmovdqa64 ymm3,ymm10
vprorq ymm4,ymm4,46
vmovdqa64 ymm1,ymm29
vmovdqa64 ymm11,ymm22
vpternlogq ymm1,ymm16,ymm17,0xd2
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm29,0xd2
vpternlogq ymm3,ymm21,ymm19,0xd2
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vpternlogq ymm0,ymm29,ymm5,0xd2
vprorq ymm29,ymm30,9
vprorq ymm30,ymm28,25
vmovdqa64 ymm5,ymm12
vpternlogq ymm5,ymm22,ymm23,0xd2
vprorq ymm8,ymm8,23
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm31
vpternlogq ymm24,ymm4,ymm12,0xd2
vmovdqa64 ymm7,ymm14
vpternlogq ymm4,ymm12,ymm11,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vpternlogq ymm20,ymm2,ymm10,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vmovdqa64 ymm11,ymm26
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm26,ymm27,ymm25,0xd2
vmovdqa64 ymm12,ymm28
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm2,ymm10,ymm13,0xd2
vpternlogq ymm30,ymm8,ymm31,0xd2
vpternlogq ymm8,ymm31,ymm12,0xd2
vprorq ymm6,ymm6,28
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpternlogq ymm6,ymm14,ymm11,0xd2
vpxorq ymm0,ymm0,ymm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.p2align 6
.globl b30w4
b30w4:
lea rdx,[rip+myrc]
lea rcx,[rip+myrc+768]
.p2align 5
21:
vmovdqa64 ymm14,ymm17
vmovdqa64 ymm10,ymm0
vmovdqa64 ymm12,ymm18
vpternlogq ymm14,ymm3,ymm24,150
vmovdqa64 ymm11,ymm16
vmovdqa64 ymm13,ymm1
vpternlogq ymm10,ymm19,ymm5,150
vpternlogq ymm11,ymm2,ymm23,150
vpternlogq ymm10,ymm25,ymm28,150
vpternlogq ymm13,ymm20,ymm22,150
vpternlogq ymm11,ymm7,ymm30,150
vprorq ymm31,ymm11,63
vpternlogq ymm22,ymm10,ymm31,150
vpternlogq ymm14,ymm26,ymm8,150
vpternlogq ymm12,ymm21,ymm4,150
vpternlogq ymm13,ymm6,ymm29,150
vpternlogq ymm29,ymm10,ymm31,150
vpternlogq ymm1,ymm10,ymm31,150
vpternlogq ymm20,ymm10,ymm31,150
vpternlogq ymm6,ymm10,ymm31,150
vprorq ymm10,ymm10,63
vpternlogq ymm12,ymm27,ymm9,150
vpternlogq ymm27,ymm14,ymm10,150
vprorq ymm31,ymm12,63
vpternlogq ymm8,ymm11,ymm31,150
vpternlogq ymm26,ymm11,ymm31,150
vpternlogq ymm9,ymm14,ymm10,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm17,ymm11,ymm31,150
vpternlogq ymm3,ymm11,ymm31,150
vprorq ymm31,ymm13,63
vpternlogq ymm5,ymm12,ymm31,150
vpternlogq ymm28,ymm12,ymm31,150
vprorq ymm11,ymm14,63
vpternlogq ymm19,ymm12,ymm31,150
vpternlogq ymm30,ymm13,ymm11,150
vpternlogq ymm0,ymm12,ymm31,150
vpternlogq ymm25,ymm12,ymm31,150
vprorq ymm12,ymm20,20
vprorq ymm20,ymm26,43
vprorq ymm26,ymm9,50
vpternlogq ymm23,ymm13,ymm11,150
vprorq ymm31,ymm22,54
vprorq ymm22,ymm6,19
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm6,ymm17,36
vprorq ymm17,ymm21,44
vprorq ymm9,ymm23,21
vprorq ymm28,ymm28,46
vprorq ymm5,ymm5,61
vpternlogq ymm18,ymm14,ymm10,150
vpternlogq ymm4,ymm14,ymm10,150
vprorq ymm14,ymm1,63
vprorq ymm21,ymm30,3
vprorq ymm1,ymm24,39
vprorq ymm24,ymm27,56
vpternlogq ymm2,ymm13,ymm11,150
vprorq ymm25,ymm25,23
vprorq ymm27,ymm2,58
vmovdqa64 ymm30,ymm22
vpternlogq ymm30,ymm21,ymm6,0xd2
vpternlogq ymm16,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vprorq ymm13,ymm29,62
vmovdqu64 ymm15,YMMWORD PTR [rdx+0]
vmovdqa64 ymm2,ymm9
vmovdqa64 ymm23,ymm12
vprorq ymm29,ymm3,9
vpternlogq ymm23,ymm9,ymm20,0xd2
vpternlogq ymm9,ymm20,ymm26,0xd2
vpternlogq ymm20,ymm26,ymm0,0xd2
vmovdqa64 ymm11,ymm21
vpternlogq ymm26,ymm0,ymm12,0xd2
vpternlogq ymm21,ymm6,ymm17,0xd2
vpternlogq ymm6,ymm17,ymm5,0xd2
vpternlogq ymm17,ymm5,ymm22,0xd2
vpternlogq ymm5,ymm22,ymm11,0xd2
vprorq ymm22,ymm8,8
vmovdqa64 ymm10,ymm27
vprorq ymm8,ymm18,37
vmovdqa64 ymm11,ymm9
vprorq ymm18,ymm7,49
vmovdqa64 ymm7,ymm31
vprorq ymm3,ymm4,25
vpternlogq ymm0,ymm12,ymm2,0xd2
vmovdqa64 ymm2,ymm14
vpternlogq ymm2,ymm27,ymm1,0xd2
vpternlogq ymm27,ymm1,ymm24,0xd2
vpternlogq ymm1,ymm24,ymm28,0xd2
vpternlogq ymm24,ymm28,ymm14,0xd2
vprorq ymm4,ymm16,2
vmovdqa64 ymm16,ymm13
vpternlogq ymm16,ymm4,ymm29,0xd2
vpternlogq ymm7,ymm18,ymm22,0xd2
vpternlogq ymm11,ymm5,ymm1,150
vpxorq ymm0,ymm0,ymm15
vpternlogq ymm28,ymm14,ymm10,0xd2
vmovdqa64 ymm10,ymm18
vprorq ymm19,ymm19,28
vmovdqa64 ymm12,ymm26
vpternlogq ymm18,ymm22,ymm8,0xd2
vpternlogq ymm22,ymm8,ymm19,0xd2
vpternlogq ymm8,ymm19,ymm31,0xd2
vpternlogq ymm19,ymm31,ymm10,0xd2
vmovdqa64 ymm14,ymm4
vpternlogq ymm12,ymm21,ymm28,150
vpternlogq ymm4,ymm29,ymm3,0xd2
vmovdqa64 ymm10,ymm0
vpternlogq ymm29,ymm3,ymm25,0xd2
vpternlogq ymm3,ymm25,ymm13,0xd2
vpternlogq ymm25,ymm13,ymm14,0xd2
vmovdqa64 ymm13,ymm23
vpternlogq ymm11,ymm7,ymm3,150
vpternlogq ymm10,ymm6,ymm2,150
vprorq ymm14,ymm11,63
vpternlogq ymm12,ymm22,ymm16,150
vpternlogq ymm13,ymm17,ymm27,150
vprorq ymm31,ymm12,63
vpternlogq ymm13,ymm19,ymm29,150
vpternlogq ymm10,ymm8,ymm4,150
vpternlogq ymm23,ymm10,ymm14,150
vpternlogq ymm27,ymm10,ymm14,150
vpternlogq ymm29,ymm10,ymm14,150
vpternlogq ymm19,ymm10,ymm14,150
vpternlogq ymm17,ymm10,ymm14,150
vmovdqa64 ymm14,ymm20
vpternlogq ymm20,ymm11,ymm31,150
vpternlogq ymm14,ymm30,ymm24,150
vprorq ymm10,ymm10,63
vpternlogq ymm14,ymm18,ymm25,150
vpternlogq ymm18,ymm11,ymm31,150
vpternlogq ymm16,ymm14,ymm10,150
vpternlogq ymm25,ymm11,ymm31,150
vpternlogq ymm24,ymm11,ymm31,150
vpternlogq ymm30,ymm11,ymm31,150
vprorq ymm31,ymm29,62
vprorq ymm29,ymm13,63
vpternlogq ymm26,ymm14,ymm10,150
vpternlogq ymm0,ymm12,ymm29,150
vprorq ymm11,ymm14,63
vpternlogq ymm2,ymm12,ymm29,150
vprorq ymm2,ymm2,61
vpternlogq ymm3,ymm13,ymm11,150
vpternlogq ymm7,ymm13,ymm11,150
vpternlogq ymm8,ymm12,ymm29,150
vpternlogq ymm4,ymm12,ymm29,150
vpternlogq ymm6,ymm12,ymm29,150
vprorq ymm29,ymm17,20
vpternlogq ymm28,ymm14,ymm10,150
vprorq ymm12,ymm23,63
vpternlogq ymm22,ymm14,ymm10,150
vprorq ymm17,ymm18,43
vprorq ymm18,ymm16,50
vpternlogq ymm1,ymm13,ymm11,150
vprorq ymm16,ymm1,21
vpternlogq ymm21,ymm14,ymm10,150
vprorq ymm14,ymm27,54
vprorq ymm27,ymm25,8
vprorq ymm10,ymm19,19
vprorq ymm19,ymm20,36
vprorq ymm20,ymm21,44
vprorq ymm25,ymm26,37
vprorq ymm21,ymm3,3
vprorq ymm26,ymm7,49
vprorq ymm23,ymm24,39
vpternlogq ymm9,ymm13,ymm11,150
vprorq ymm24,ymm22,56
vpternlogq ymm5,ymm13,ymm11,150
vprorq ymm22,ymm5,58
vmovdqa64 ymm5,ymm16
vmovdqa64 ymm13,ymm21
vmovdqa64 ymm3,ymm10
vprorq ymm4,ymm4,46
vmovdqa64 ymm1,ymm29
vmovdqa64 ymm11,ymm22
vpternlogq ymm1,ymm16,ymm17,0xd2
vpternlogq ymm16,ymm17,ymm18,0xd2
vpternlogq ymm17,ymm18,ymm0,0xd2
vpternlogq ymm18,ymm0,ymm29,0xd2
vpternlogq ymm3,ymm21,ymm19,0xd2
vmovdqu64 ymm15,YMMWORD PTR [rdx+32]
vpternlogq ymm21,ymm19,ymm20,0xd2
vpternlogq ymm19,ymm20,ymm2,0xd2
vpternlogq ymm0,ymm29,ymm5,0xd2
vprorq ymm29,ymm30,9
vprorq ymm30,ymm28,25
vmovdqa64 ymm5,ymm12
vpternlogq ymm5,ymm22,ymm23,0xd2
vprorq ymm8,ymm8,23
vpternlogq ymm22,ymm23,ymm24,0xd2
vpternlogq ymm23,ymm24,ymm4,0xd2
vprorq ymm28,ymm9,2
vmovdqa64 ymm9,ymm31
vpternlogq ymm24,ymm4,ymm12,0xd2
vmovdqa64 ymm7,ymm14
vpternlogq ymm4,ymm12,ymm11,0xd2
vpternlogq ymm20,ymm2,ymm10,0xd2
vpternlogq ymm9,ymm28,ymm29,0xd2
vmovdqa64 ymm11,ymm26
vpternlogq ymm7,ymm26,ymm27,0xd2
vpternlogq ymm26,ymm27,ymm25,0xd2
vmovdqa64 ymm12,ymm28
vpternlogq ymm28,ymm29,ymm30,0xd2
vpternlogq ymm29,ymm30,ymm8,0xd2
vpternlogq ymm2,ymm10,ymm13,0xd2
vpternlogq ymm30,ymm8,ymm31,0xd2
vpternlogq ymm8,ymm31,ymm12,0xd2
vprorq ymm6,ymm6,28
vpternlogq ymm27,ymm25,ymm6,0xd2
vpternlogq ymm25,ymm6,ymm14,0xd2
vpternlogq ymm6,ymm14,ymm11,0xd2
vpxorq ymm0,ymm0,ymm15
add rdx,64
cmp rdx,rcx
jne 21b
ret
.att_syntax
