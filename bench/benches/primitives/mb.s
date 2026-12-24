.text
.globl kF_20_7
.p2align 4
kF_20_7:

vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm3, %ymm14
vpsrlq $63, %ymm4, %ymm11
vpaddq %ymm2, %ymm2, %ymm13
vpaddq %ymm3, %ymm3, %ymm10
vpxor %ymm1, %ymm14, %ymm12
vpxor %ymm2, %ymm11, %ymm15
vpsrlq $63, %ymm2, %ymm11
vpsrlq $63, %ymm1, %ymm14
vpxor %ymm10, %ymm12, %ymm12
vpxor %ymm0, %ymm11, %ymm10
vpaddq %ymm1, %ymm1, %ymm11
vpxor %ymm4, %ymm14, %ymm14
vpxor %ymm13, %ymm10, %ymm10
vpxor %ymm11, %ymm14, %ymm13
vpaddq %ymm4, %ymm4, %ymm14
vpxor 384(%rdi), %ymm12, %ymm11
vpxor %ymm14, %ymm15, %ymm15
vpxor 192(%rdi), %ymm10, %ymm14
vpxor 0(%rdi), %ymm13, %ymm1
vpsrlq $63, %ymm0, %ymm4
vpxor %ymm3, %ymm4, %ymm2
vpaddq %ymm0, %ymm0, %ymm4
vpxor 576(%rdi), %ymm15, %ymm3
vpxor %ymm4, %ymm2, %ymm0
vpxor %ymm9, %ymm0, %ymm4
vpsllq $14, %ymm4, %ymm9
vpsllq $44, %ymm14, %ymm2
vpsrlq $20, %ymm14, %ymm14
vpor %ymm2, %ymm14, %ymm14
vpsllq $43, %ymm11, %ymm2
vpsrlq $21, %ymm11, %ymm11
vpor %ymm2, %ymm11, %ymm11
vpsllq $21, %ymm3, %ymm2
vpsrlq $43, %ymm3, %ymm3
vpor %ymm2, %ymm3, %ymm3
vpsrlq $50, %ymm4, %ymm4
vpor %ymm9, %ymm4, %ymm9
vmovdqu (%rdx), %ymm2
vpandn %ymm3, %ymm11, %ymm4
vpxor %ymm14, %ymm4, %ymm4
vmovdqu %ymm4, 32(%rsi)
vpandn %ymm9, %ymm3, %ymm4
vpxor %ymm11, %ymm4, %ymm4
vmovdqu %ymm4, 64(%rsi)
vpandn %ymm1, %ymm9, %ymm4
vpxor %ymm3, %ymm4, %ymm4
vmovdqu %ymm4, 96(%rsi)
vpandn %ymm11, %ymm14, %ymm11
vpandn %ymm14, %ymm1, %ymm14
vpxor 96(%rdi), %ymm15, %ymm4
vpxor %ymm1, %ymm11, %ymm11
vpxor %ymm9, %ymm14, %ymm14
vpxor 320(%rdi), %ymm13, %ymm9
vpxor 288(%rdi), %ymm0, %ymm3
vpxor %ymm2, %ymm11, %ymm11
vmovdqu %ymm14, 128(%rsi)
vpxor 512(%rdi), %ymm10, %ymm14
vpxor %ymm7, %ymm12, %ymm2
vmovdqu %ymm11, 0(%rsi)
vpsllq $61, %ymm2, %ymm11
vpsrlq $3, %ymm2, %ymm2
vpor %ymm11, %ymm2, %ymm11
vpsllq $28, %ymm4, %ymm1
vpsrlq $36, %ymm4, %ymm4
vpor %ymm1, %ymm4, %ymm4
vpsllq $20, %ymm3, %ymm2
vpsrlq $44, %ymm3, %ymm3
vpor %ymm2, %ymm3, %ymm7
vpsllq $45, %ymm14, %ymm1
vpsrlq $19, %ymm14, %ymm14
vpor %ymm1, %ymm14, %ymm14
vpsllq $3, %ymm9, %ymm1
vpsrlq $61, %ymm9, %ymm3
vpandn %ymm4, %ymm11, %ymm2
vpor %ymm1, %ymm3, %ymm9
vpxor %ymm14, %ymm2, %ymm3
vpandn %ymm11, %ymm14, %ymm2
vmovdqu %ymm3, 256(%rsi)
vpxor %ymm9, %ymm2, %ymm3
vpandn %ymm14, %ymm9, %ymm14
vpandn %ymm9, %ymm7, %ymm2
vpxor 32(%rdi), %ymm10, %ymm9
vmovdqu %ymm3, 224(%rsi)
vpxor %ymm4, %ymm2, %ymm3
vpandn %ymm7, %ymm4, %ymm4
vpxor %ymm7, %ymm14, %ymm14
vpxor 224(%rdi), %ymm12, %ymm7
vmovdqu %ymm3, 160(%rsi)
vpxor %ymm11, %ymm4, %ymm11
vpxor 416(%rdi), %ymm15, %ymm1
vmovdqu %ymm11, 288(%rsi)
vmovdqu %ymm14, 192(%rsi)
vpxor 608(%rdi), %ymm0, %ymm14
vpxor %ymm5, %ymm13, %ymm11
vpsllq $18, %ymm11, %ymm3
vpsrlq $46, %ymm11, %ymm11
vpor %ymm3, %ymm11, %ymm11
vpaddq %ymm9, %ymm9, %ymm5
vpsrlq $63, %ymm9, %ymm9
vpor %ymm5, %ymm9, %ymm3
vpsrlq $58, %ymm7, %ymm9
vpsllq $6, %ymm7, %ymm7
vpor %ymm7, %ymm9, %ymm2
vpsrlq $39, %ymm1, %ymm4
vpsllq $25, %ymm1, %ymm5
vpandn %ymm3, %ymm11, %ymm7
vpor %ymm5, %ymm4, %ymm9
vpandn %ymm2, %ymm3, %ymm1
vpsllq $8, %ymm14, %ymm4
vpsrlq $56, %ymm14, %ymm14
vpor %ymm4, %ymm14, %ymm14
vpxor 128(%rdi), %ymm0, %ymm5
vpandn %ymm9, %ymm2, %ymm4
vpxor %ymm3, %ymm4, %ymm3
vmovdqu %ymm3, 320(%rsi)
vpxor 160(%rdi), %ymm13, %ymm4
vpandn %ymm14, %ymm9, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vmovdqu %ymm3, 352(%rsi)
vpxor 352(%rdi), %ymm10, %ymm3
vpandn %ymm11, %ymm14, %ymm2
vpxor %ymm14, %ymm7, %ymm14
vpxor %ymm11, %ymm1, %ymm11
vmovdqu %ymm14, 416(%rsi)
vpxor %ymm9, %ymm2, %ymm14
vpxor 544(%rdi), %ymm12, %ymm2
vmovdqu %ymm14, 384(%rsi)
vpxor %ymm8, %ymm15, %ymm14
vpsrlq $8, %ymm14, %ymm8
vpsllq $56, %ymm14, %ymm14
vmovdqu %ymm11, 448(%rsi)
vpor %ymm14, %ymm8, %ymm14
vpsrlq $37, %ymm5, %ymm11
vpsllq $27, %ymm5, %ymm7
vpor %ymm7, %ymm11, %ymm11
vpsllq $36, %ymm4, %ymm9
vpsrlq $28, %ymm4, %ymm4
vpor %ymm9, %ymm4, %ymm1
vpsllq $10, %ymm3, %ymm9
vpsrlq $54, %ymm3, %ymm7
vpandn %ymm11, %ymm14, %ymm3
vpor %ymm9, %ymm7, %ymm4
vpsllq $15, %ymm2, %ymm5
vpsrlq $49, %ymm2, %ymm7
vpandn %ymm1, %ymm11, %ymm9
vpor %ymm5, %ymm7, %ymm2
vpxor %ymm14, %ymm9, %ymm5
vpandn %ymm4, %ymm1, %ymm8
vpxor %ymm11, %ymm8, %ymm11
vpandn %ymm14, %ymm2, %ymm14
vpxor %ymm2, %ymm3, %ymm8
vpandn %ymm2, %ymm4, %ymm9
vmovdqu %ymm5, 608(%rsi)
vpxor %ymm4, %ymm14, %ymm14
vpxor %ymm1, %ymm9, %ymm1
vpxor 128(%rsi), %ymm5, %ymm2
vpxor 0(%rsi), %ymm11, %ymm7
vmovdqu %ymm8, 576(%rsi)
vpxor 96(%rsi), %ymm8, %ymm8
vpxor 64(%rsi), %ymm14, %ymm9
vmovdqu %ymm14, 544(%rsi)
vpxor 32(%rsi), %ymm1, %ymm14
vmovdqu %ymm1, 512(%rsi)
vmovdqu %ymm11, 480(%rsi)
vpxor 64(%rdi), %ymm12, %ymm12
vpxor 256(%rdi), %ymm15, %ymm11
vpxor 448(%rdi), %ymm0, %ymm15
vpxor 288(%rsi), %ymm2, %ymm4
vpxor 160(%rsi), %ymm7, %ymm7
vpxor 224(%rsi), %ymm9, %ymm2
vpxor 256(%rsi), %ymm8, %ymm5
vpxor 192(%rsi), %ymm14, %ymm14
vpxor 480(%rdi), %ymm13, %ymm13
vpsrlq $2, %ymm12, %ymm8
vpsllq $62, %ymm12, %ymm12
vpor %ymm12, %ymm8, %ymm12
vpsrlq $9, %ymm11, %ymm8
vpsllq $55, %ymm11, %ymm11
vpor %ymm11, %ymm8, %ymm11
vpsrlq $25, %ymm15, %ymm9
vpsllq $39, %ymm15, %ymm15
vpor %ymm15, %ymm9, %ymm15
vpxor 448(%rsi), %ymm4, %ymm4
vpxor 320(%rsi), %ymm7, %ymm7
vpxor 384(%rsi), %ymm2, %ymm3
vpxor 416(%rsi), %ymm5, %ymm1
vpxor 352(%rsi), %ymm14, %ymm14
vpsllq $41, %ymm13, %ymm8
vpxor %ymm6, %ymm10, %ymm10
vpsrlq $23, %ymm13, %ymm13
vpsrlq $62, %ymm10, %ymm9
vpor %ymm8, %ymm13, %ymm13
vpsllq $2, %ymm10, %ymm10
vpandn %ymm11, %ymm12, %ymm2
vpor %ymm10, %ymm9, %ymm10
vpandn %ymm15, %ymm11, %ymm5
vpandn %ymm13, %ymm15, %ymm8
vpxor %ymm11, %ymm8, %ymm11
vpxor %ymm10, %ymm2, %ymm6
vpxor %ymm12, %ymm5, %ymm0
vpandn %ymm12, %ymm10, %ymm12
vpandn %ymm10, %ymm13, %ymm10
vpxor %ymm13, %ymm12, %ymm12
vpxor %ymm15, %ymm10, %ymm15
vpxor %ymm0, %ymm7, %ymm13
vpxor %ymm6, %ymm4, %ymm10
vpxor %ymm12, %ymm1, %ymm1
vpxor %ymm15, %ymm3, %ymm3
vpsrlq $63, %ymm10, %ymm7
vpaddq %ymm10, %ymm10, %ymm4
vpxor %ymm11, %ymm14, %ymm14
vpxor %ymm3, %ymm7, %ymm8
vpsrlq $63, %ymm3, %ymm9
vpaddq %ymm3, %ymm3, %ymm5
vpxor %ymm4, %ymm8, %ymm7
vpxor %ymm13, %ymm9, %ymm4
vpaddq %ymm1, %ymm1, %ymm2
vpsrlq $63, %ymm1, %ymm8
vpxor %ymm5, %ymm4, %ymm4
vpxor %ymm14, %ymm8, %ymm3
vpsrlq $63, %ymm14, %ymm8
vpaddq %ymm14, %ymm14, %ymm14
vpxor %ymm2, %ymm3, %ymm5
vpxor %ymm10, %ymm8, %ymm10
vpxor 192(%rsi), %ymm4, %ymm8
vpsrlq $63, %ymm13, %ymm2
vpxor %ymm14, %ymm10, %ymm14
vpxor %ymm1, %ymm2, %ymm10
vpxor 384(%rsi), %ymm5, %ymm9
vpaddq %ymm13, %ymm13, %ymm13
vpxor %ymm13, %ymm10, %ymm10
vpxor 576(%rsi), %ymm7, %ymm13
vpxor 0(%rsi), %ymm14, %ymm1
vpxor %ymm6, %ymm10, %ymm2
vpsllq $14, %ymm2, %ymm3
vpsllq $44, %ymm8, %ymm6
vpsrlq $20, %ymm8, %ymm8
vpor %ymm6, %ymm8, %ymm6
vpsllq $43, %ymm9, %ymm8
vpsrlq $21, %ymm9, %ymm9
vpor %ymm8, %ymm9, %ymm9
vpsllq $21, %ymm13, %ymm8
vpsrlq $43, %ymm13, %ymm13
vpor %ymm8, %ymm13, %ymm13
vpsrlq $50, %ymm2, %ymm8
vpor %ymm3, %ymm8, %ymm2
vmovdqu 32(%rdx), %ymm3
vpandn %ymm13, %ymm9, %ymm8
vpxor %ymm6, %ymm8, %ymm8
vmovdqu %ymm8, 32(%rdi)
vpandn %ymm2, %ymm13, %ymm8
vpxor %ymm9, %ymm8, %ymm8
vmovdqu %ymm8, 64(%rdi)
vpandn %ymm1, %ymm2, %ymm8
vpxor %ymm13, %ymm8, %ymm13
vmovdqu %ymm13, 96(%rdi)
vpandn %ymm9, %ymm6, %ymm13
vpandn %ymm6, %ymm1, %ymm9
vpxor 512(%rsi), %ymm4, %ymm6
vpxor %ymm1, %ymm13, %ymm13
vpxor %ymm2, %ymm9, %ymm8
vpxor 288(%rsi), %ymm10, %ymm9
vpxor 320(%rsi), %ymm14, %ymm2
vpxor %ymm3, %ymm13, %ymm13
vmovdqu %ymm8, 128(%rdi)
vpxor 96(%rsi), %ymm7, %ymm3
vpxor %ymm15, %ymm5, %ymm15
vmovdqu %ymm13, 0(%rdi)
vpsrlq $3, %ymm15, %ymm13
vpsllq $61, %ymm15, %ymm15
vpor %ymm15, %ymm13, %ymm15
vpsllq $45, %ymm6, %ymm13
vpsrlq $19, %ymm6, %ymm8
vpor %ymm13, %ymm8, %ymm13
vpsrlq $61, %ymm2, %ymm1
vpsllq $3, %ymm2, %ymm2
vpor %ymm2, %ymm1, %ymm8
vpsllq $28, %ymm3, %ymm6
vpsrlq $36, %ymm3, %ymm2
vpor %ymm6, %ymm2, %ymm6
vpsrlq $44, %ymm9, %ymm3
vpsllq $20, %ymm9, %ymm1
vpandn %ymm15, %ymm13, %ymm2
vpor %ymm1, %ymm3, %ymm9
vpxor %ymm8, %ymm2, %ymm1
vpxor 224(%rsi), %ymm5, %ymm2
vmovdqu %ymm1, 224(%rdi)
vpxor 32(%rsi), %ymm4, %ymm1
vpandn %ymm8, %ymm9, %ymm3
vpxor %ymm6, %ymm3, %ymm3
vmovdqu %ymm3, 160(%rdi)
vpandn %ymm13, %ymm8, %ymm8
vpxor %ymm9, %ymm8, %ymm8
vmovdqu %ymm8, 192(%rdi)
vpandn %ymm9, %ymm6, %ymm9
vpandn %ymm6, %ymm15, %ymm6
vpxor 416(%rsi), %ymm7, %ymm3
vpxor %ymm13, %ymm6, %ymm13
vpxor %ymm15, %ymm9, %ymm15
vpxor 608(%rsi), %ymm10, %ymm6
vmovdqu %ymm13, 256(%rdi)
vpxor %ymm0, %ymm14, %ymm13
vmovdqu %ymm15, 288(%rdi)
vpsrlq $58, %ymm2, %ymm15
vpsllq $6, %ymm2, %ymm0
vpor %ymm0, %ymm15, %ymm15
vpsrlq $46, %ymm13, %ymm8
vpsllq $18, %ymm13, %ymm13
vpaddq %ymm1, %ymm1, %ymm0
vpor %ymm13, %ymm8, %ymm13
vpsrlq $63, %ymm1, %ymm9
vpor %ymm0, %ymm9, %ymm8
vpsllq $25, %ymm3, %ymm9
vpsrlq $39, %ymm3, %ymm0
vpandn %ymm8, %ymm13, %ymm2
vpor %ymm9, %ymm0, %ymm9
vpsrlq $56, %ymm6, %ymm0
vpsllq $8, %ymm6, %ymm1
vpandn %ymm15, %ymm8, %ymm3
vpor %ymm1, %ymm0, %ymm6
vpxor 128(%rsi), %ymm10, %ymm1
vpandn %ymm9, %ymm15, %ymm0
vpxor %ymm8, %ymm0, %ymm0
vmovdqu %ymm0, 320(%rdi)
vpxor 160(%rsi), %ymm14, %ymm8
vpandn %ymm6, %ymm9, %ymm0
vpxor %ymm15, %ymm0, %ymm15
vmovdqu %ymm15, 352(%rdi)
vpxor 352(%rsi), %ymm4, %ymm15
vpandn %ymm13, %ymm6, %ymm0
vpxor %ymm6, %ymm2, %ymm6
vpxor %ymm13, %ymm3, %ymm13
vpxor %ymm9, %ymm0, %ymm3
vpxor 544(%rsi), %ymm5, %ymm0
vmovdqu %ymm6, 416(%rdi)
vmovdqu %ymm3, 384(%rdi)
vpxor %ymm12, %ymm7, %ymm12
vpsrlq $8, %ymm12, %ymm3
vpsllq $56, %ymm12, %ymm12
vmovdqu %ymm13, 448(%rdi)
vpor %ymm12, %ymm3, %ymm12
vpsllq $27, %ymm1, %ymm13
vpsrlq $37, %ymm1, %ymm6
vpor %ymm13, %ymm6, %ymm13
vpsrlq $28, %ymm8, %ymm1
vpsllq $36, %ymm8, %ymm3
vpor %ymm3, %ymm1, %ymm9
vpsllq $10, %ymm15, %ymm2
vpsrlq $54, %ymm15, %ymm15
vpandn %ymm13, %ymm12, %ymm8
vpor %ymm2, %ymm15, %ymm15
vpsllq $15, %ymm0, %ymm2
vpsrlq $49, %ymm0, %ymm6
vpandn %ymm9, %ymm13, %ymm1
vpor %ymm2, %ymm6, %ymm0
vpxor %ymm12, %ymm1, %ymm3
vpandn %ymm15, %ymm9, %ymm2
vpxor %ymm13, %ymm2, %ymm13
vpandn %ymm12, %ymm0, %ymm12
vpxor %ymm0, %ymm8, %ymm6
vpandn %ymm0, %ymm15, %ymm0
vmovdqu %ymm3, 608(%rdi)
vpxor %ymm15, %ymm12, %ymm12
vpxor %ymm9, %ymm0, %ymm15
vpxor 96(%rdi), %ymm6, %ymm9
vpxor 128(%rdi), %ymm3, %ymm8
vmovdqu %ymm6, 576(%rdi)
vpxor 64(%rdi), %ymm12, %ymm1
vpxor 0(%rdi), %ymm13, %ymm2
vmovdqu %ymm13, 480(%rdi)
vpxor 32(%rdi), %ymm15, %ymm13
vmovdqu %ymm12, 544(%rdi)
vmovdqu %ymm15, 512(%rdi)
vpxor 256(%rsi), %ymm7, %ymm15
vpxor 448(%rsi), %ymm10, %ymm12
vpxor 64(%rsi), %ymm5, %ymm10
vpxor 288(%rdi), %ymm8, %ymm0
vpxor 256(%rdi), %ymm9, %ymm5
vpxor 160(%rdi), %ymm2, %ymm8
vpxor 224(%rdi), %ymm1, %ymm7
vpxor 192(%rdi), %ymm13, %ymm13
vpxor 480(%rsi), %ymm14, %ymm14
vpsrlq $9, %ymm15, %ymm2
vpsllq $55, %ymm15, %ymm15
vpor %ymm15, %ymm2, %ymm15
vpsllq $62, %ymm10, %ymm6
vpsrlq $2, %ymm10, %ymm10
vpor %ymm6, %ymm10, %ymm10
vpsrlq $25, %ymm12, %ymm6
vpsllq $39, %ymm12, %ymm12
vpor %ymm12, %ymm6, %ymm12
vpxor 416(%rdi), %ymm5, %ymm3
vpxor 448(%rdi), %ymm0, %ymm2
vpxor 320(%rdi), %ymm8, %ymm0
vpxor 384(%rdi), %ymm7, %ymm1
vpxor 352(%rdi), %ymm13, %ymm13
vpsllq $41, %ymm14, %ymm9
vpxor %ymm11, %ymm4, %ymm11
vpsrlq $23, %ymm14, %ymm14
vpsrlq $62, %ymm11, %ymm8
vpor %ymm9, %ymm14, %ymm14
vpsllq $2, %ymm11, %ymm11
vpandn %ymm15, %ymm10, %ymm5
vpor %ymm11, %ymm8, %ymm11
vpandn %ymm12, %ymm15, %ymm7
vpandn %ymm14, %ymm12, %ymm4
vpxor %ymm15, %ymm4, %ymm6
vpxor %ymm11, %ymm5, %ymm9
vpxor %ymm10, %ymm7, %ymm5
vpandn %ymm10, %ymm11, %ymm15
vpandn %ymm11, %ymm14, %ymm10
vpxor %ymm14, %ymm15, %ymm8
vpxor %ymm12, %ymm10, %ymm7
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm9, %ymm2, %ymm4
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm7, %ymm1, %ymm2
vpxor %ymm6, %ymm13, %ymm1
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kF_30_7
.p2align 4
kF_30_7:

vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm3, %ymm12
vpsrlq $63, %ymm2, %ymm14
vpaddq %ymm3, %ymm3, %ymm13
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm0, %ymm14, %ymm14
vpxor %ymm1, %ymm12, %ymm12
vpaddq %ymm2, %ymm2, %ymm11
vpsrlq $63, %ymm1, %ymm10
vpxor %ymm13, %ymm12, %ymm12
vpxor %ymm11, %ymm14, %ymm14
vpxor %ymm4, %ymm10, %ymm13
vpsrlq $63, %ymm4, %ymm10
vpxor %ymm2, %ymm10, %ymm11
vpaddq %ymm1, %ymm1, %ymm10
vpxor 192(%rdi), %ymm14, %ymm1
vpsrlq $63, %ymm0, %ymm4
vpxor %ymm15, %ymm11, %ymm11
vpxor %ymm3, %ymm4, %ymm15
vpxor %ymm10, %ymm13, %ymm13
vpxor 384(%rdi), %ymm12, %ymm10
vpaddq %ymm0, %ymm0, %ymm0
vpxor 576(%rdi), %ymm11, %ymm4
vpxor 0(%rdi), %ymm13, %ymm2
vpxor %ymm0, %ymm15, %ymm15
vmovdqu (%rdx), %ymm0
vpsllq $44, %ymm1, %ymm3
vpsrlq $20, %ymm1, %ymm1
vpor %ymm3, %ymm1, %ymm1
vpsllq $43, %ymm10, %ymm3
vpsrlq $21, %ymm10, %ymm10
vpor %ymm3, %ymm10, %ymm10
vpsllq $21, %ymm4, %ymm3
vpsrlq $43, %ymm4, %ymm4
vpor %ymm3, %ymm4, %ymm4
vpxor %ymm9, %ymm15, %ymm3
vpsllq $14, %ymm3, %ymm9
vpsrlq $50, %ymm3, %ymm3
vpor %ymm9, %ymm3, %ymm3
vpandn %ymm4, %ymm10, %ymm9
vpxor %ymm1, %ymm9, %ymm9
vmovdqu %ymm9, 32(%rsi)
vpandn %ymm3, %ymm4, %ymm9
vpxor %ymm10, %ymm9, %ymm9
vmovdqu %ymm9, 64(%rsi)
vpandn %ymm2, %ymm3, %ymm9
vpxor %ymm4, %ymm9, %ymm4
vmovdqu %ymm4, 96(%rsi)
vpandn %ymm10, %ymm1, %ymm10
vpandn %ymm1, %ymm2, %ymm9
vpxor %ymm7, %ymm12, %ymm7
vpxor 512(%rdi), %ymm14, %ymm1
vpxor %ymm3, %ymm9, %ymm4
vpxor %ymm2, %ymm10, %ymm10
vpxor 96(%rdi), %ymm11, %ymm2
vpxor 320(%rdi), %ymm13, %ymm3
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm4, 128(%rsi)
vpxor 288(%rdi), %ymm15, %ymm0
vpsllq $61, %ymm7, %ymm4
vmovdqu %ymm10, 0(%rsi)
vpsrlq $3, %ymm7, %ymm10
vpor %ymm4, %ymm10, %ymm10
vpsrlq $19, %ymm1, %ymm7
vpsllq $45, %ymm1, %ymm9
vpor %ymm9, %ymm7, %ymm7
vpsllq $3, %ymm3, %ymm9
vpsrlq $61, %ymm3, %ymm1
vpor %ymm9, %ymm1, %ymm3
vpsrlq $36, %ymm2, %ymm4
vpsllq $28, %ymm2, %ymm2
vpandn %ymm10, %ymm7, %ymm1
vpor %ymm2, %ymm4, %ymm2
vpxor %ymm3, %ymm1, %ymm1
vpsllq $20, %ymm0, %ymm9
vpsrlq $44, %ymm0, %ymm4
vpor %ymm9, %ymm4, %ymm4
vmovdqu %ymm1, 224(%rsi)
vpxor 608(%rdi), %ymm15, %ymm0
vpxor 32(%rdi), %ymm14, %ymm9
vpandn %ymm3, %ymm4, %ymm1
vpxor %ymm2, %ymm1, %ymm1
vmovdqu %ymm1, 160(%rsi)
vpandn %ymm7, %ymm3, %ymm3
vpxor %ymm4, %ymm3, %ymm3
vmovdqu %ymm3, 192(%rsi)
vpandn %ymm4, %ymm2, %ymm4
vpandn %ymm2, %ymm10, %ymm3
vpxor %ymm5, %ymm13, %ymm1
vpxor 416(%rdi), %ymm11, %ymm2
vpxor %ymm7, %ymm3, %ymm3
vpxor %ymm10, %ymm4, %ymm10
vpxor 224(%rdi), %ymm12, %ymm5
vpsrlq $46, %ymm1, %ymm7
vmovdqu %ymm3, 256(%rsi)
vpsllq $18, %ymm1, %ymm3
vmovdqu %ymm10, 288(%rsi)
vpor %ymm3, %ymm7, %ymm10
vpsrlq $56, %ymm0, %ymm4
vpsllq $8, %ymm0, %ymm7
vpaddq %ymm9, %ymm9, %ymm1
vpor %ymm7, %ymm4, %ymm7
vpsrlq $63, %ymm9, %ymm4
vpor %ymm1, %ymm4, %ymm9
vpandn %ymm10, %ymm7, %ymm1
vpandn %ymm9, %ymm10, %ymm4
vpxor %ymm7, %ymm4, %ymm3
vmovdqu %ymm3, 416(%rsi)
vpsrlq $39, %ymm2, %ymm0
vpsllq $25, %ymm2, %ymm3
vpor %ymm3, %ymm0, %ymm2
vpsrlq $58, %ymm5, %ymm0
vpsllq $6, %ymm5, %ymm4
vpxor 128(%rdi), %ymm15, %ymm3
vpor %ymm4, %ymm0, %ymm5
vpxor 544(%rdi), %ymm12, %ymm0
vpandn %ymm2, %ymm5, %ymm4
vpxor %ymm9, %ymm4, %ymm4
vmovdqu %ymm4, 320(%rsi)
vpandn %ymm7, %ymm2, %ymm7
vpxor %ymm2, %ymm1, %ymm1
vpxor %ymm8, %ymm11, %ymm2
vpxor 160(%rdi), %ymm13, %ymm4
vmovdqu %ymm1, 384(%rsi)
vpxor 352(%rdi), %ymm14, %ymm8
vpxor %ymm5, %ymm7, %ymm1
vpandn %ymm5, %ymm9, %ymm7
vpsllq $56, %ymm2, %ymm5
vpxor %ymm10, %ymm7, %ymm10
vpsrlq $8, %ymm2, %ymm2
vmovdqu %ymm1, 352(%rsi)
vpor %ymm5, %ymm2, %ymm9
vmovdqu %ymm10, 448(%rsi)
vpsllq $27, %ymm3, %ymm10
vpsrlq $37, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm10
vpsrlq $49, %ymm0, %ymm1
vpsllq $15, %ymm0, %ymm0
vpor %ymm0, %ymm1, %ymm2
vpandn %ymm10, %ymm9, %ymm3
vpandn %ymm9, %ymm2, %ymm1
vpxor %ymm2, %ymm3, %ymm0
vpsrlq $28, %ymm4, %ymm7
vpsllq $36, %ymm4, %ymm4
vmovdqu %ymm0, 576(%rsi)
vpor %ymm4, %ymm7, %ymm3
vpxor 96(%rsi), %ymm0, %ymm0
vpsllq $10, %ymm8, %ymm4
vpsrlq $54, %ymm8, %ymm8
vpor %ymm4, %ymm8, %ymm7
vpandn %ymm3, %ymm10, %ymm4
vpxor %ymm9, %ymm4, %ymm9
vpandn %ymm2, %ymm7, %ymm4
vpxor %ymm7, %ymm1, %ymm8
vpandn %ymm7, %ymm3, %ymm5
vpxor %ymm3, %ymm4, %ymm7
vpxor %ymm10, %ymm5, %ymm10
vpxor 128(%rsi), %ymm9, %ymm2
vpxor 64(%rsi), %ymm8, %ymm3
vmovdqu %ymm8, 544(%rsi)
vpxor 0(%rsi), %ymm10, %ymm8
vpxor 32(%rsi), %ymm7, %ymm5
vmovdqu %ymm7, 512(%rsi)
vpxor 64(%rdi), %ymm12, %ymm12
vmovdqu %ymm9, 608(%rsi)
vmovdqu %ymm10, 480(%rsi)
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 256(%rdi), %ymm11, %ymm11
vpxor %ymm6, %ymm14, %ymm10
vpxor 480(%rdi), %ymm13, %ymm14
vpsllq $2, %ymm10, %ymm13
vpsrlq $62, %ymm10, %ymm10
vpxor 256(%rsi), %ymm0, %ymm6
vpor %ymm13, %ymm10, %ymm10
vpxor 224(%rsi), %ymm3, %ymm13
vpxor 288(%rsi), %ymm2, %ymm9
vpxor 192(%rsi), %ymm5, %ymm1
vpxor 160(%rsi), %ymm8, %ymm4
vpsrlq $2, %ymm12, %ymm8
vpsllq $62, %ymm12, %ymm12
vpsrlq $9, %ymm11, %ymm5
vpor %ymm12, %ymm8, %ymm12
vpsllq $39, %ymm15, %ymm3
vpsllq $55, %ymm11, %ymm11
vpsrlq $25, %ymm15, %ymm15
vpxor 416(%rsi), %ymm6, %ymm6
vpor %ymm3, %ymm15, %ymm15
vpsrlq $23, %ymm14, %ymm7
vpor %ymm11, %ymm5, %ymm11
vpsllq $41, %ymm14, %ymm0
vpandn %ymm15, %ymm11, %ymm14
vpor %ymm0, %ymm7, %ymm8
vpxor %ymm12, %ymm14, %ymm2
vpxor 384(%rsi), %ymm13, %ymm13
vpxor 448(%rsi), %ymm9, %ymm14
vpandn %ymm10, %ymm8, %ymm9
vpandn %ymm8, %ymm15, %ymm5
vpxor 320(%rsi), %ymm4, %ymm7
vpxor %ymm15, %ymm9, %ymm15
vpxor 352(%rsi), %ymm1, %ymm3
vpxor %ymm11, %ymm5, %ymm1
vpandn %ymm11, %ymm12, %ymm11
vpandn %ymm12, %ymm10, %ymm12
vpxor %ymm10, %ymm11, %ymm11
vpxor %ymm8, %ymm12, %ymm12
vpxor %ymm12, %ymm6, %ymm10
vpsrlq $63, %ymm10, %ymm0
vpaddq %ymm10, %ymm10, %ymm8
vpxor %ymm11, %ymm14, %ymm14
vpxor %ymm15, %ymm13, %ymm13
vpxor %ymm2, %ymm7, %ymm7
vpxor %ymm1, %ymm3, %ymm6
vpsrlq $63, %ymm13, %ymm5
vpaddq %ymm13, %ymm13, %ymm9
vpxor %ymm7, %ymm5, %ymm5
vpxor %ymm6, %ymm0, %ymm0
vpsrlq $63, %ymm14, %ymm4
vpsrlq $63, %ymm6, %ymm3
vpxor %ymm8, %ymm0, %ymm8
vpxor %ymm13, %ymm4, %ymm13
vpxor %ymm9, %ymm5, %ymm5
vpxor %ymm14, %ymm3, %ymm9
vpaddq %ymm14, %ymm14, %ymm14
vpaddq %ymm6, %ymm6, %ymm6
vpxor 192(%rsi), %ymm5, %ymm0
vpxor 384(%rsi), %ymm8, %ymm3
vpxor %ymm14, %ymm13, %ymm13
vpxor %ymm6, %ymm9, %ymm14
vpaddq %ymm7, %ymm7, %ymm9
vpsrlq $63, %ymm7, %ymm4
vpxor %ymm10, %ymm4, %ymm10
vpxor 576(%rsi), %ymm13, %ymm7
vpxor 0(%rsi), %ymm14, %ymm6
vpxor %ymm9, %ymm10, %ymm10
vmovdqu 32(%rdx), %ymm4
vpsllq $44, %ymm0, %ymm9
vpsrlq $20, %ymm0, %ymm0
vpor %ymm9, %ymm0, %ymm0
vpsllq $43, %ymm3, %ymm9
vpsrlq $21, %ymm3, %ymm3
vpor %ymm9, %ymm3, %ymm9
vpsllq $21, %ymm7, %ymm3
vpsrlq $43, %ymm7, %ymm7
vpor %ymm3, %ymm7, %ymm7
vpxor %ymm11, %ymm10, %ymm11
vpsllq $14, %ymm11, %ymm3
vpsrlq $50, %ymm11, %ymm11
vpor %ymm3, %ymm11, %ymm11
vpandn %ymm7, %ymm9, %ymm3
vpxor %ymm0, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rdi)
vpandn %ymm11, %ymm7, %ymm3
vpxor %ymm9, %ymm3, %ymm3
vmovdqu %ymm3, 64(%rdi)
vpandn %ymm6, %ymm11, %ymm3
vpxor %ymm7, %ymm3, %ymm3
vmovdqu %ymm3, 96(%rdi)
vpandn %ymm9, %ymm0, %ymm7
vpandn %ymm0, %ymm6, %ymm9
vpxor %ymm15, %ymm8, %ymm15
vpxor 288(%rsi), %ymm10, %ymm3
vpxor %ymm6, %ymm7, %ymm6
vpxor %ymm11, %ymm9, %ymm11
vpxor 96(%rsi), %ymm13, %ymm7
vpxor 320(%rsi), %ymm14, %ymm0
vpxor %ymm4, %ymm6, %ymm4
vmovdqu %ymm11, 128(%rdi)
vpxor 512(%rsi), %ymm5, %ymm11
vpsrlq $3, %ymm15, %ymm6
vmovdqu %ymm4, 0(%rdi)
vpsllq $61, %ymm15, %ymm15
vpor %ymm15, %ymm6, %ymm15
vpsrlq $44, %ymm3, %ymm6
vpsllq $20, %ymm3, %ymm3
vpor %ymm3, %ymm6, %ymm4
vpsrlq $36, %ymm7, %ymm3
vpsllq $28, %ymm7, %ymm9
vpor %ymm9, %ymm3, %ymm3
vpxor 32(%rsi), %ymm5, %ymm7
vpsllq $3, %ymm0, %ymm6
vpsrlq $61, %ymm0, %ymm9
vpor %ymm6, %ymm9, %ymm6
vpsllq $45, %ymm11, %ymm0
vpsrlq $19, %ymm11, %ymm11
vpor %ymm0, %ymm11, %ymm11
vpxor 608(%rsi), %ymm10, %ymm9
vpandn %ymm6, %ymm4, %ymm0
vpxor %ymm3, %ymm0, %ymm0
vmovdqu %ymm0, 160(%rdi)
vpandn %ymm11, %ymm6, %ymm0
vpxor %ymm4, %ymm0, %ymm0
vmovdqu %ymm0, 192(%rdi)
vpandn %ymm15, %ymm11, %ymm0
vpxor %ymm6, %ymm0, %ymm0
vmovdqu %ymm0, 224(%rdi)
vpandn %ymm4, %ymm3, %ymm6
vpandn %ymm3, %ymm15, %ymm3
vpxor %ymm2, %ymm14, %ymm4
vpxor 416(%rsi), %ymm13, %ymm2
vpxor %ymm15, %ymm6, %ymm15
vpxor %ymm11, %ymm3, %ymm11
vpxor 224(%rsi), %ymm8, %ymm3
vpsrlq $63, %ymm7, %ymm6
vmovdqu %ymm15, 288(%rdi)
vpaddq %ymm7, %ymm7, %ymm15
vpsllq $8, %ymm9, %ymm7
vmovdqu %ymm11, 256(%rdi)
vpor %ymm15, %ymm6, %ymm11
vpsrlq $56, %ymm9, %ymm15
vpsrlq $46, %ymm4, %ymm9
vpor %ymm7, %ymm15, %ymm15
vpsllq $18, %ymm4, %ymm4
vpor %ymm4, %ymm9, %ymm6
vpandn %ymm6, %ymm15, %ymm0
vpandn %ymm11, %ymm6, %ymm4
vpxor %ymm15, %ymm4, %ymm7
vmovdqu %ymm7, 416(%rdi)
vpsrlq $39, %ymm2, %ymm4
vpsllq $25, %ymm2, %ymm9
vpor %ymm9, %ymm4, %ymm9
vpsrlq $58, %ymm3, %ymm7
vpsllq $6, %ymm3, %ymm2
vpxor 128(%rsi), %ymm10, %ymm3
vpor %ymm2, %ymm7, %ymm7
vpxor 160(%rsi), %ymm14, %ymm2
vpandn %ymm9, %ymm7, %ymm4
vpxor %ymm11, %ymm4, %ymm4
vmovdqu %ymm4, 320(%rdi)
vpandn %ymm15, %ymm9, %ymm15
vpxor %ymm9, %ymm0, %ymm0
vpxor %ymm12, %ymm13, %ymm12
vpxor 544(%rsi), %ymm8, %ymm4
vmovdqu %ymm0, 384(%rdi)
vpxor 352(%rsi), %ymm5, %ymm0
vpxor %ymm7, %ymm15, %ymm15
vpandn %ymm7, %ymm11, %ymm11
vpsrlq $8, %ymm12, %ymm9
vpxor %ymm6, %ymm11, %ymm11
vpsllq $56, %ymm12, %ymm12
vmovdqu %ymm15, 352(%rdi)
vpor %ymm12, %ymm9, %ymm15
vmovdqu %ymm11, 448(%rdi)
vpsrlq $37, %ymm3, %ymm11
vpsllq $27, %ymm3, %ymm12
vpor %ymm12, %ymm11, %ymm12
vpsrlq $28, %ymm2, %ymm11
vpsllq $36, %ymm2, %ymm2
vpor %ymm2, %ymm11, %ymm11
vpandn %ymm12, %ymm15, %ymm9
vpandn %ymm11, %ymm12, %ymm2
vpxor %ymm15, %ymm2, %ymm2
vpsllq $15, %ymm4, %ymm3
vpsrlq $49, %ymm4, %ymm6
vpor %ymm3, %ymm6, %ymm3
vpsllq $10, %ymm0, %ymm7
vpsrlq $54, %ymm0, %ymm6
vpxor 128(%rdi), %ymm2, %ymm4
vmovdqu %ymm2, 608(%rdi)
vpor %ymm7, %ymm6, %ymm6
vpxor %ymm3, %ymm9, %ymm0
vpandn %ymm15, %ymm3, %ymm15
vpxor %ymm6, %ymm15, %ymm15
vpandn %ymm3, %ymm6, %ymm3
vpandn %ymm6, %ymm11, %ymm6
vpxor 96(%rdi), %ymm0, %ymm9
vmovdqu %ymm0, 576(%rdi)
vpxor %ymm11, %ymm3, %ymm11
vpxor %ymm12, %ymm6, %ymm12
vpxor 64(%rdi), %ymm15, %ymm3
vpxor 64(%rsi), %ymm8, %ymm2
vmovdqu %ymm15, 544(%rdi)
vpxor 0(%rdi), %ymm12, %ymm15
vpxor 32(%rdi), %ymm11, %ymm0
vmovdqu %ymm12, 480(%rdi)
vpxor 256(%rsi), %ymm13, %ymm12
vmovdqu %ymm11, 512(%rdi)
vpxor 480(%rsi), %ymm14, %ymm14
vpxor %ymm1, %ymm5, %ymm13
vpxor 448(%rsi), %ymm10, %ymm10
vpsllq $2, %ymm13, %ymm11
vpsrlq $62, %ymm13, %ymm13
vpor %ymm11, %ymm13, %ymm13
vpxor 288(%rdi), %ymm4, %ymm11
vpxor 256(%rdi), %ymm9, %ymm1
vpxor 224(%rdi), %ymm3, %ymm7
vpsrlq $2, %ymm2, %ymm8
vpsllq $62, %ymm2, %ymm4
vpxor 160(%rdi), %ymm15, %ymm15
vpxor 192(%rdi), %ymm0, %ymm0
vpor %ymm4, %ymm8, %ymm4
vpsllq $41, %ymm14, %ymm3
vpsllq $55, %ymm12, %ymm9
vpsrlq $9, %ymm12, %ymm12
vpsrlq $23, %ymm14, %ymm14
vpor %ymm9, %ymm12, %ymm12
vpsrlq $25, %ymm10, %ymm5
vpor %ymm3, %ymm14, %ymm14
vpsllq $39, %ymm10, %ymm10
vpxor 448(%rdi), %ymm11, %ymm11
vpor %ymm10, %ymm5, %ymm10
vpandn %ymm13, %ymm14, %ymm8
vpandn %ymm14, %ymm10, %ymm2
vpandn %ymm10, %ymm12, %ymm9
vpxor 416(%rdi), %ymm1, %ymm3
vpxor %ymm4, %ymm9, %ymm5
vpxor %ymm12, %ymm2, %ymm6
vpxor 384(%rdi), %ymm7, %ymm1
vpxor 320(%rdi), %ymm15, %ymm15
vpxor 352(%rdi), %ymm0, %ymm0
vpxor %ymm10, %ymm8, %ymm7
vpandn %ymm12, %ymm4, %ymm10
vpxor %ymm13, %ymm10, %ymm9
vpandn %ymm4, %ymm13, %ymm13
vpxor %ymm14, %ymm13, %ymm8
vpxor %ymm9, %ymm11, %ymm4
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm7, %ymm1, %ymm2
vpxor %ymm6, %ymm0, %ymm1
vpxor %ymm5, %ymm15, %ymm0
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kF_20_1
.p2align 4
kF_20_1:

vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm3, %ymm11
vpsrlq $63, %ymm4, %ymm12
vpaddq %ymm2, %ymm2, %ymm14
vpaddq %ymm3, %ymm3, %ymm13
vpxor %ymm1, %ymm11, %ymm11
vpxor %ymm2, %ymm12, %ymm12
vpsrlq $63, %ymm2, %ymm10
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm13, %ymm11, %ymm11
vpxor %ymm15, %ymm12, %ymm12
vpxor %ymm0, %ymm10, %ymm15
vpsrlq $63, %ymm1, %ymm13
vpxor %ymm14, %ymm15, %ymm10
vpxor %ymm4, %ymm13, %ymm15
vpaddq %ymm1, %ymm1, %ymm14
vpsrlq $63, %ymm0, %ymm13
vpxor %ymm3, %ymm13, %ymm13
vpxor %ymm14, %ymm15, %ymm15
vpaddq %ymm0, %ymm0, %ymm14
vpxor 192(%rdi), %ymm10, %ymm0
vpxor %ymm14, %ymm13, %ymm13
vpxor 384(%rdi), %ymm11, %ymm14
vpxor 576(%rdi), %ymm12, %ymm2
vpxor %ymm9, %ymm13, %ymm3
vpsrlq $20, %ymm0, %ymm9
vpsllq $44, %ymm0, %ymm4
vpxor 0(%rdi), %ymm15, %ymm0
vpor %ymm4, %ymm9, %ymm4
vpsllq $43, %ymm14, %ymm1
vpsrlq $21, %ymm14, %ymm14
vpor %ymm1, %ymm14, %ymm14
vpsrlq $43, %ymm2, %ymm1
vpsllq $21, %ymm2, %ymm9
vpor %ymm9, %ymm1, %ymm1
vpsllq $14, %ymm3, %ymm9
vpsrlq $50, %ymm3, %ymm3
vpor %ymm9, %ymm3, %ymm3
vpxor 96(%rdi), %ymm12, %ymm9
vpandn %ymm1, %ymm14, %ymm2
vpxor %ymm4, %ymm2, %ymm2
vmovdqu %ymm2, 32(%rsi)
vpandn %ymm3, %ymm1, %ymm2
vpxor %ymm14, %ymm2, %ymm2
vmovdqu %ymm2, 64(%rsi)
vpandn %ymm0, %ymm3, %ymm2
vpxor %ymm1, %ymm2, %ymm1
vmovdqu %ymm1, 96(%rsi)
vpandn %ymm14, %ymm4, %ymm14
vpandn %ymm4, %ymm0, %ymm2
vpxor 512(%rdi), %ymm10, %ymm1
vpxor %ymm0, %ymm14, %ymm14
vpxor %ymm3, %ymm2, %ymm3
vpxor 288(%rdi), %ymm13, %ymm2
vpxor 320(%rdi), %ymm15, %ymm4
vmovdqu %ymm3, 128(%rsi)
vpxor %ymm7, %ymm11, %ymm3
vpsrlq $19, %ymm1, %ymm7
vmovdqu (%rdx), %ymm0
vpxor %ymm0, %ymm14, %ymm14
vmovdqu %ymm14, 0(%rsi)
vpsllq $45, %ymm1, %ymm14
vpsllq $61, %ymm3, %ymm0
vpor %ymm14, %ymm7, %ymm14
vpsrlq $3, %ymm3, %ymm1
vpsllq $28, %ymm9, %ymm7
vpor %ymm0, %ymm1, %ymm0
vpsrlq $36, %ymm9, %ymm9
vpsrlq $61, %ymm4, %ymm1
vpor %ymm7, %ymm9, %ymm7
vpsllq $3, %ymm4, %ymm3
vpsllq $20, %ymm2, %ymm9
vpor %ymm3, %ymm1, %ymm1
vpsrlq $44, %ymm2, %ymm4
vpandn %ymm0, %ymm14, %ymm2
vpor %ymm9, %ymm4, %ymm9
vpxor %ymm1, %ymm2, %ymm3
vpxor 224(%rdi), %ymm11, %ymm2
vmovdqu %ymm3, 224(%rsi)
vpxor 32(%rdi), %ymm10, %ymm3
vpandn %ymm1, %ymm9, %ymm4
vpxor %ymm7, %ymm4, %ymm4
vmovdqu %ymm4, 160(%rsi)
vpandn %ymm14, %ymm1, %ymm4
vpxor %ymm9, %ymm4, %ymm1
vmovdqu %ymm1, 192(%rsi)
vpandn %ymm9, %ymm7, %ymm4
vpandn %ymm7, %ymm0, %ymm1
vpxor 608(%rdi), %ymm13, %ymm7
vpxor %ymm14, %ymm1, %ymm14
vpxor %ymm0, %ymm4, %ymm4
vpaddq %ymm3, %ymm3, %ymm0
vpsrlq $63, %ymm3, %ymm9
vpor %ymm0, %ymm9, %ymm1
vmovdqu %ymm14, 256(%rsi)
vpxor %ymm5, %ymm15, %ymm14
vpxor 416(%rdi), %ymm12, %ymm3
vpsllq $6, %ymm2, %ymm5
vmovdqu %ymm4, 288(%rsi)
vpsrlq $58, %ymm2, %ymm2
vpsllq $18, %ymm14, %ymm9
vpor %ymm5, %ymm2, %ymm5
vpsrlq $46, %ymm14, %ymm14
vpsllq $25, %ymm3, %ymm0
vpor %ymm9, %ymm14, %ymm14
vpsrlq $39, %ymm3, %ymm3
vpsllq $8, %ymm7, %ymm9
vpor %ymm0, %ymm3, %ymm2
vpsrlq $56, %ymm7, %ymm3
vpandn %ymm5, %ymm1, %ymm4
vpandn %ymm1, %ymm14, %ymm0
vpor %ymm9, %ymm3, %ymm7
vpxor %ymm14, %ymm4, %ymm9
vpxor 128(%rdi), %ymm13, %ymm4
vpandn %ymm2, %ymm5, %ymm3
vmovdqu %ymm9, 448(%rsi)
vpxor %ymm1, %ymm3, %ymm1
vpandn %ymm14, %ymm7, %ymm14
vpxor %ymm7, %ymm0, %ymm0
vpandn %ymm7, %ymm2, %ymm3
vpxor %ymm2, %ymm14, %ymm14
vpxor %ymm5, %ymm3, %ymm2
vmovdqu %ymm0, 416(%rsi)
vpxor 160(%rdi), %ymm15, %ymm5
vpsllq $27, %ymm4, %ymm0
vmovdqu %ymm14, 384(%rsi)
vpsrlq $37, %ymm4, %ymm14
vpor %ymm0, %ymm14, %ymm14
vpsrlq $28, %ymm5, %ymm0
vpsllq $36, %ymm5, %ymm9
vmovdqu %ymm1, 320(%rsi)
vpxor 352(%rdi), %ymm10, %ymm7
vpor %ymm9, %ymm0, %ymm3
vmovdqu %ymm2, 352(%rsi)
vpxor %ymm8, %ymm12, %ymm4
vpxor 544(%rdi), %ymm11, %ymm2
vpsllq $10, %ymm7, %ymm9
vpsllq $56, %ymm4, %ymm8
vpsrlq $8, %ymm4, %ymm1
vpsrlq $54, %ymm7, %ymm0
vpor %ymm9, %ymm0, %ymm0
vpor %ymm8, %ymm1, %ymm7
vpsllq $15, %ymm2, %ymm5
vpsrlq $49, %ymm2, %ymm9
vpor %ymm5, %ymm9, %ymm2
vpandn %ymm3, %ymm14, %ymm1
vpandn %ymm14, %ymm7, %ymm8
vpandn %ymm0, %ymm3, %ymm9
vpxor %ymm14, %ymm9, %ymm14
vpxor %ymm2, %ymm8, %ymm5
vpxor %ymm7, %ymm1, %ymm9
vpandn %ymm7, %ymm2, %ymm4
vpxor %ymm0, %ymm4, %ymm8
vpandn %ymm2, %ymm0, %ymm4
vpxor 128(%rsi), %ymm9, %ymm2
vmovdqu %ymm9, 608(%rsi)
vpxor 96(%rsi), %ymm5, %ymm9
vpxor %ymm3, %ymm4, %ymm7
vmovdqu %ymm5, 576(%rsi)
vpxor 64(%rsi), %ymm8, %ymm0
vpxor 0(%rsi), %ymm14, %ymm3
vmovdqu %ymm8, 544(%rsi)
vpxor 32(%rsi), %ymm7, %ymm5
vmovdqu %ymm7, 512(%rsi)
vpxor 160(%rsi), %ymm3, %ymm3
vpxor 192(%rsi), %ymm5, %ymm7
vmovdqu %ymm14, 480(%rsi)
vpxor 256(%rdi), %ymm12, %ymm14
vpxor 448(%rdi), %ymm13, %ymm12
vpxor 64(%rdi), %ymm11, %ymm11
vpxor 288(%rsi), %ymm2, %ymm13
vpsllq $55, %ymm14, %ymm2
vpxor 256(%rsi), %ymm9, %ymm5
vpsrlq $9, %ymm14, %ymm14
vpxor 224(%rsi), %ymm0, %ymm9
vpxor 480(%rdi), %ymm15, %ymm15
vpor %ymm2, %ymm14, %ymm14
vpsllq $62, %ymm11, %ymm2
vpsrlq $2, %ymm11, %ymm11
vpxor 416(%rsi), %ymm5, %ymm1
vpxor 320(%rsi), %ymm3, %ymm3
vpsllq $39, %ymm12, %ymm0
vpor %ymm2, %ymm11, %ymm11
vpsrlq $25, %ymm12, %ymm12
vpsrlq $23, %ymm15, %ymm4
vpxor 384(%rsi), %ymm9, %ymm5
vpor %ymm0, %ymm12, %ymm12
vpsllq $41, %ymm15, %ymm15
vpxor 352(%rsi), %ymm7, %ymm2
vpxor %ymm6, %ymm10, %ymm10
vpsrlq $62, %ymm10, %ymm0
vpor %ymm15, %ymm4, %ymm7
vpsllq $2, %ymm10, %ymm10
vpxor 448(%rsi), %ymm13, %ymm13
vpor %ymm10, %ymm0, %ymm15
vpandn %ymm12, %ymm14, %ymm10
vpandn %ymm14, %ymm11, %ymm0
vpandn %ymm7, %ymm12, %ymm9
vpxor %ymm14, %ymm9, %ymm14
vpandn %ymm11, %ymm15, %ymm8
vpxor %ymm11, %ymm10, %ymm11
vpxor %ymm15, %ymm0, %ymm10
vpandn %ymm15, %ymm7, %ymm15
vpxor %ymm7, %ymm8, %ymm4
vpxor %ymm11, %ymm3, %ymm7
vpxor %ymm10, %ymm13, %ymm13
vpxor %ymm12, %ymm15, %ymm12
vpxor %ymm4, %ymm1, %ymm15
vpxor %ymm14, %ymm2, %ymm6
vpsrlq $63, %ymm13, %ymm8
vpxor %ymm12, %ymm5, %ymm3
vpaddq %ymm15, %ymm15, %ymm0
vpsrlq $63, %ymm15, %ymm5
vpaddq %ymm13, %ymm13, %ymm1
vpxor %ymm3, %ymm8, %ymm2
vpxor %ymm6, %ymm5, %ymm5
vpsrlq $63, %ymm3, %ymm8
vpsrlq $63, %ymm6, %ymm9
vpxor %ymm0, %ymm5, %ymm0
vpxor %ymm1, %ymm2, %ymm1
vpxor %ymm13, %ymm9, %ymm13
vpxor %ymm7, %ymm8, %ymm9
vpaddq %ymm3, %ymm3, %ymm5
vpaddq %ymm6, %ymm6, %ymm6
vpaddq %ymm7, %ymm7, %ymm3
vpsrlq $63, %ymm7, %ymm7
vpxor %ymm15, %ymm7, %ymm15
vpxor %ymm5, %ymm9, %ymm2
vpxor %ymm6, %ymm13, %ymm13
vpxor 576(%rsi), %ymm1, %ymm7
vpxor %ymm3, %ymm15, %ymm15
vpxor 192(%rsi), %ymm2, %ymm9
vpxor 384(%rsi), %ymm0, %ymm5
vpxor %ymm10, %ymm15, %ymm10
vpsrlq $43, %ymm7, %ymm6
vpsllq $21, %ymm7, %ymm8
vpxor 0(%rsi), %ymm13, %ymm7
vpor %ymm8, %ymm6, %ymm6
vpsrlq $20, %ymm9, %ymm8
vpsllq $44, %ymm9, %ymm3
vpor %ymm3, %ymm8, %ymm9
vpsrlq $21, %ymm5, %ymm3
vpsllq $43, %ymm5, %ymm5
vpor %ymm5, %ymm3, %ymm3
vpsrlq $50, %ymm10, %ymm8
vpsllq $14, %ymm10, %ymm10
vpor %ymm10, %ymm8, %ymm10
vpandn %ymm3, %ymm9, %ymm8
vpandn %ymm6, %ymm3, %ymm5
vpxor %ymm9, %ymm5, %ymm5
vmovdqu %ymm5, 32(%rdi)
vpandn %ymm10, %ymm6, %ymm5
vpxor %ymm3, %ymm5, %ymm3
vmovdqu %ymm3, 64(%rdi)
vpandn %ymm9, %ymm7, %ymm5
vpxor %ymm7, %ymm8, %ymm9
vpandn %ymm7, %ymm10, %ymm8
vpxor 96(%rsi), %ymm1, %ymm7
vpxor %ymm10, %ymm5, %ymm10
vpxor %ymm6, %ymm8, %ymm5
vpxor 320(%rsi), %ymm13, %ymm6
vpxor 288(%rsi), %ymm15, %ymm8
vmovdqu %ymm10, 128(%rdi)
vpsllq $28, %ymm7, %ymm10
vmovdqu %ymm5, 96(%rdi)
vpsrlq $36, %ymm7, %ymm3
vpxor %ymm12, %ymm0, %ymm12
vpxor 512(%rsi), %ymm2, %ymm7
vmovdqu 32(%rdx), %ymm5
vpxor %ymm5, %ymm9, %ymm9
vpor %ymm10, %ymm3, %ymm10
vpsrlq $3, %ymm12, %ymm3
vmovdqu %ymm9, 0(%rdi)
vpsllq $61, %ymm12, %ymm12
vpsrlq $19, %ymm7, %ymm9
vpor %ymm12, %ymm3, %ymm12
vpsllq $45, %ymm7, %ymm5
vpsrlq $44, %ymm8, %ymm3
vpor %ymm5, %ymm9, %ymm7
vpsllq $20, %ymm8, %ymm9
vpsrlq $61, %ymm6, %ymm8
vpor %ymm9, %ymm3, %ymm5
vpsllq $3, %ymm6, %ymm3
vpandn %ymm12, %ymm7, %ymm6
vpor %ymm3, %ymm8, %ymm3
vpxor 32(%rsi), %ymm2, %ymm9
vpandn %ymm3, %ymm5, %ymm8
vpxor %ymm10, %ymm8, %ymm8
vmovdqu %ymm8, 160(%rdi)
vpandn %ymm7, %ymm3, %ymm8
vpxor %ymm3, %ymm6, %ymm3
vmovdqu %ymm3, 224(%rdi)
vpxor %ymm5, %ymm8, %ymm8
vpandn %ymm5, %ymm10, %ymm3
vpandn %ymm10, %ymm12, %ymm10
vpxor 224(%rsi), %ymm0, %ymm6
vpxor %ymm12, %ymm3, %ymm12
vpxor %ymm7, %ymm10, %ymm10
vmovdqu %ymm8, 192(%rdi)
vpxor 416(%rsi), %ymm1, %ymm5
vpxor 608(%rsi), %ymm15, %ymm7
vmovdqu %ymm12, 288(%rdi)
vpaddq %ymm9, %ymm9, %ymm12
vpsrlq $63, %ymm9, %ymm3
vpsllq $6, %ymm6, %ymm8
vpor %ymm12, %ymm3, %ymm12
vmovdqu %ymm10, 256(%rdi)
vpxor %ymm11, %ymm13, %ymm11
vpsrlq $58, %ymm6, %ymm10
vpsllq $25, %ymm5, %ymm9
vpor %ymm8, %ymm10, %ymm10
vpsrlq $39, %ymm5, %ymm3
vpsrlq $46, %ymm11, %ymm6
vpor %ymm9, %ymm3, %ymm3
vpsllq $18, %ymm11, %ymm11
vpsrlq $56, %ymm7, %ymm5
vpandn %ymm10, %ymm12, %ymm8
vpor %ymm11, %ymm6, %ymm11
vpsllq $8, %ymm7, %ymm9
vpandn %ymm3, %ymm10, %ymm6
vpor %ymm9, %ymm5, %ymm5
vpxor %ymm11, %ymm8, %ymm7
vpxor %ymm12, %ymm6, %ymm6
vpandn %ymm12, %ymm11, %ymm12
vmovdqu %ymm7, 448(%rdi)
vpandn %ymm11, %ymm5, %ymm11
vpxor %ymm5, %ymm12, %ymm12
vpandn %ymm5, %ymm3, %ymm7
vpxor 128(%rsi), %ymm15, %ymm5
vpxor %ymm3, %ymm11, %ymm11
vpxor %ymm10, %ymm7, %ymm10
vmovdqu %ymm6, 320(%rdi)
vpxor 352(%rsi), %ymm2, %ymm8
vpxor 160(%rsi), %ymm13, %ymm6
vmovdqu %ymm11, 384(%rdi)
vpsrlq $37, %ymm5, %ymm11
vpsllq $27, %ymm5, %ymm5
vpor %ymm5, %ymm11, %ymm11
vmovdqu %ymm12, 416(%rdi)
vpsrlq $28, %ymm6, %ymm12
vpsllq $36, %ymm6, %ymm9
vpor %ymm9, %ymm12, %ymm12
vpsllq $10, %ymm8, %ymm3
vmovdqu %ymm10, 352(%rdi)
vpxor 544(%rsi), %ymm0, %ymm10
vpxor %ymm4, %ymm1, %ymm4
vpsrlq $54, %ymm8, %ymm5
vpsrlq $8, %ymm4, %ymm7
vpor %ymm3, %ymm5, %ymm9
vpsllq $56, %ymm4, %ymm3
vpsrlq $49, %ymm10, %ymm6
vpandn %ymm12, %ymm11, %ymm8
vpor %ymm3, %ymm7, %ymm5
vpsllq $15, %ymm10, %ymm10
vpandn %ymm9, %ymm12, %ymm7
vpor %ymm10, %ymm6, %ymm10
vpxor %ymm5, %ymm8, %ymm4
vpxor %ymm11, %ymm7, %ymm3
vpandn %ymm11, %ymm5, %ymm11
vpandn %ymm5, %ymm10, %ymm6
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm10, %ymm9, %ymm10
vpxor 0(%rdi), %ymm3, %ymm8
vmovdqu %ymm3, 480(%rdi)
vpxor %ymm9, %ymm6, %ymm7
vpxor %ymm12, %ymm10, %ymm6
vpxor 128(%rdi), %ymm4, %ymm12
vmovdqu %ymm4, 608(%rdi)
vpxor 96(%rdi), %ymm11, %ymm10
vpxor 32(%rdi), %ymm6, %ymm3
vmovdqu %ymm6, 512(%rdi)
vpxor 160(%rdi), %ymm8, %ymm8
vpxor 288(%rdi), %ymm12, %ymm12
vpxor 256(%rdi), %ymm10, %ymm10
vmovdqu %ymm11, 576(%rdi)
vpxor 64(%rdi), %ymm7, %ymm11
vpxor 192(%rdi), %ymm3, %ymm4
vmovdqu %ymm7, 544(%rdi)
vpxor 64(%rsi), %ymm0, %ymm5
vpxor 448(%rsi), %ymm15, %ymm15
vpxor 256(%rsi), %ymm1, %ymm6
vpxor 224(%rdi), %ymm11, %ymm11
vpxor 480(%rsi), %ymm13, %ymm13
vpsllq $39, %ymm15, %ymm0
vpsrlq $25, %ymm15, %ymm15
vpxor 416(%rdi), %ymm10, %ymm10
vpor %ymm0, %ymm15, %ymm15
vpsllq $62, %ymm5, %ymm3
vpsrlq $2, %ymm5, %ymm0
vpxor 448(%rdi), %ymm12, %ymm12
vpor %ymm3, %ymm0, %ymm7
vpsrlq $9, %ymm6, %ymm0
vpsllq $55, %ymm6, %ymm1
vpxor 384(%rdi), %ymm11, %ymm11
vpor %ymm1, %ymm0, %ymm9
vpsllq $41, %ymm13, %ymm1
vpsrlq $23, %ymm13, %ymm13
vpxor 352(%rdi), %ymm4, %ymm4
vpxor 320(%rdi), %ymm8, %ymm6
vpxor %ymm14, %ymm2, %ymm14
vpandn %ymm15, %ymm9, %ymm8
vpor %ymm1, %ymm13, %ymm13
vpsrlq $62, %ymm14, %ymm0
vpsllq $2, %ymm14, %ymm14
vpxor %ymm7, %ymm8, %ymm5
vpandn %ymm13, %ymm15, %ymm1
vpor %ymm14, %ymm0, %ymm14
vpxor %ymm5, %ymm6, %ymm0
vpxor %ymm9, %ymm1, %ymm6
vpandn %ymm9, %ymm7, %ymm3
vpandn %ymm7, %ymm14, %ymm8
vpxor %ymm14, %ymm3, %ymm9
vpandn %ymm14, %ymm13, %ymm14
vpxor %ymm6, %ymm4, %ymm1
vpxor %ymm13, %ymm8, %ymm8
vpxor %ymm9, %ymm12, %ymm4
vpxor %ymm15, %ymm14, %ymm7
vpxor %ymm8, %ymm10, %ymm3
vpxor %ymm7, %ymm11, %ymm2
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kF_30_1
.p2align 4
kF_30_1:

vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm3, %ymm13
vpsrlq $63, %ymm2, %ymm10
vpaddq %ymm2, %ymm2, %ymm14
vpaddq %ymm4, %ymm4, %ymm11
vpxor %ymm1, %ymm13, %ymm13
vpxor %ymm0, %ymm10, %ymm12
vpsrlq $63, %ymm0, %ymm10
vpsrlq $63, %ymm1, %ymm15
vpxor %ymm14, %ymm12, %ymm12
vpxor %ymm4, %ymm15, %ymm14
vpaddq %ymm1, %ymm1, %ymm15
vpxor %ymm15, %ymm14, %ymm15
vpsrlq $63, %ymm4, %ymm14
vpxor %ymm3, %ymm10, %ymm10
vpaddq %ymm3, %ymm3, %ymm3
vpxor %ymm3, %ymm13, %ymm13
vpxor %ymm2, %ymm14, %ymm14
vpaddq %ymm0, %ymm0, %ymm1
vpxor 192(%rdi), %ymm12, %ymm3
vpxor %ymm11, %ymm14, %ymm14
vpxor %ymm1, %ymm10, %ymm11
vpxor 384(%rdi), %ymm13, %ymm10
vpxor 0(%rdi), %ymm15, %ymm1
vpxor %ymm9, %ymm11, %ymm2
vpxor 576(%rdi), %ymm14, %ymm0
vpsrlq $20, %ymm3, %ymm9
vpsllq $44, %ymm3, %ymm4
vpor %ymm4, %ymm9, %ymm3
vpsllq $43, %ymm10, %ymm9
vpsrlq $21, %ymm10, %ymm10
vpor %ymm9, %ymm10, %ymm4
vpsllq $21, %ymm0, %ymm10
vpsrlq $43, %ymm0, %ymm9
vpor %ymm10, %ymm9, %ymm10
vpsrlq $50, %ymm2, %ymm9
vpsllq $14, %ymm2, %ymm2
vpor %ymm2, %ymm9, %ymm2
vpxor 96(%rdi), %ymm14, %ymm9
vpandn %ymm10, %ymm4, %ymm0
vpxor %ymm3, %ymm0, %ymm0
vmovdqu %ymm0, 32(%rsi)
vpandn %ymm2, %ymm10, %ymm0
vpxor %ymm4, %ymm0, %ymm0
vmovdqu %ymm0, 64(%rsi)
vpandn %ymm1, %ymm2, %ymm0
vpxor %ymm10, %ymm0, %ymm10
vmovdqu %ymm10, 96(%rsi)
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm7, %ymm13, %ymm7
vpandn %ymm3, %ymm1, %ymm4
vpxor 512(%rdi), %ymm12, %ymm0
vpxor %ymm1, %ymm10, %ymm10
vpxor %ymm2, %ymm4, %ymm1
vpxor 320(%rdi), %ymm15, %ymm3
vpsllq $61, %ymm7, %ymm4
vmovdqu %ymm1, 128(%rsi)
vpsrlq $3, %ymm7, %ymm2
vpsrlq $36, %ymm9, %ymm1
vmovdqu (%rdx), %ymm7
vpor %ymm4, %ymm2, %ymm4
vpxor %ymm7, %ymm10, %ymm10
vpsllq $28, %ymm9, %ymm2
vpsllq $45, %ymm0, %ymm7
vpor %ymm2, %ymm1, %ymm2
vmovdqu %ymm10, 0(%rsi)
vpsrlq $19, %ymm0, %ymm10
vpxor 288(%rdi), %ymm11, %ymm1
vpsllq $3, %ymm3, %ymm9
vpor %ymm7, %ymm10, %ymm10
vpsrlq $61, %ymm3, %ymm3
vpandn %ymm2, %ymm4, %ymm0
vpor %ymm9, %ymm3, %ymm9
vpxor %ymm10, %ymm0, %ymm0
vpsllq $20, %ymm1, %ymm7
vpsrlq $44, %ymm1, %ymm3
vpor %ymm7, %ymm3, %ymm1
vmovdqu %ymm0, 256(%rsi)
vpxor 32(%rdi), %ymm12, %ymm0
vpxor 608(%rdi), %ymm11, %ymm7
vpandn %ymm9, %ymm1, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vmovdqu %ymm3, 160(%rsi)
vpandn %ymm10, %ymm9, %ymm3
vpxor %ymm1, %ymm3, %ymm3
vpandn %ymm1, %ymm2, %ymm2
vmovdqu %ymm3, 192(%rsi)
vpandn %ymm4, %ymm10, %ymm10
vpxor %ymm4, %ymm2, %ymm3
vpxor %ymm5, %ymm15, %ymm4
vpxor 224(%rdi), %ymm13, %ymm2
vpxor %ymm9, %ymm10, %ymm10
vmovdqu %ymm3, 288(%rsi)
vpxor 416(%rdi), %ymm14, %ymm3
vpsllq $18, %ymm4, %ymm5
vpsrlq $46, %ymm4, %ymm4
vmovdqu %ymm10, 224(%rsi)
vpor %ymm5, %ymm4, %ymm10
vpsllq $6, %ymm2, %ymm9
vpsrlq $58, %ymm2, %ymm1
vpaddq %ymm0, %ymm0, %ymm4
vpor %ymm9, %ymm1, %ymm1
vpsrlq $63, %ymm0, %ymm2
vpsllq $8, %ymm7, %ymm5
vpor %ymm4, %ymm2, %ymm4
vpsrlq $56, %ymm7, %ymm9
vpxor 128(%rdi), %ymm11, %ymm7
vpsrlq $39, %ymm3, %ymm0
vpor %ymm5, %ymm9, %ymm2
vpsllq $25, %ymm3, %ymm9
vpxor 160(%rdi), %ymm15, %ymm5
vpor %ymm9, %ymm0, %ymm9
vpxor 544(%rdi), %ymm13, %ymm0
vpandn %ymm9, %ymm1, %ymm3
vpxor %ymm4, %ymm3, %ymm3
vmovdqu %ymm3, 320(%rsi)
vpandn %ymm2, %ymm9, %ymm3
vpxor %ymm1, %ymm3, %ymm3
vmovdqu %ymm3, 352(%rsi)
vpandn %ymm10, %ymm2, %ymm3
vpxor %ymm9, %ymm3, %ymm3
vmovdqu %ymm3, 384(%rsi)
vpxor %ymm8, %ymm14, %ymm9
vpandn %ymm1, %ymm4, %ymm8
vpandn %ymm4, %ymm10, %ymm3
vpsrlq $37, %ymm7, %ymm4
vpxor %ymm2, %ymm3, %ymm3
vpxor %ymm10, %ymm8, %ymm10
vpsllq $27, %ymm7, %ymm8
vpsllq $56, %ymm9, %ymm2
vpor %ymm8, %ymm4, %ymm8
vmovdqu %ymm3, 416(%rsi)
vpsrlq $8, %ymm9, %ymm3
vpxor 352(%rdi), %ymm12, %ymm9
vpsllq $15, %ymm0, %ymm4
vpor %ymm2, %ymm3, %ymm3
vmovdqu %ymm10, 448(%rsi)
vpsrlq $49, %ymm0, %ymm10
vpsrlq $28, %ymm5, %ymm0
vpor %ymm4, %ymm10, %ymm10
vpsllq $36, %ymm5, %ymm5
vpsrlq $54, %ymm9, %ymm4
vpandn %ymm8, %ymm3, %ymm2
vpor %ymm5, %ymm0, %ymm5
vpsllq $10, %ymm9, %ymm1
vpxor %ymm10, %ymm2, %ymm9
vpandn %ymm3, %ymm10, %ymm0
vpor %ymm1, %ymm4, %ymm4
vpandn %ymm5, %ymm8, %ymm7
vmovdqu %ymm9, 576(%rsi)
vpxor 96(%rsi), %ymm9, %ymm1
vpxor %ymm3, %ymm7, %ymm2
vpxor %ymm4, %ymm0, %ymm3
vpandn %ymm10, %ymm4, %ymm10
vpandn %ymm4, %ymm5, %ymm0
vpxor %ymm5, %ymm10, %ymm10
vpxor %ymm8, %ymm0, %ymm5
vpxor 64(%rdi), %ymm13, %ymm13
vpxor 256(%rsi), %ymm1, %ymm1
vmovdqu %ymm2, 608(%rsi)
vpxor 64(%rsi), %ymm3, %ymm4
vpxor 128(%rsi), %ymm2, %ymm8
vmovdqu %ymm10, 512(%rsi)
vpxor 32(%rsi), %ymm10, %ymm10
vpxor 416(%rsi), %ymm1, %ymm0
vpsllq $62, %ymm13, %ymm1
vmovdqu %ymm3, 544(%rsi)
vpxor 224(%rsi), %ymm4, %ymm3
vpxor 288(%rsi), %ymm8, %ymm4
vmovdqu %ymm5, 480(%rsi)
vpsrlq $2, %ymm13, %ymm13
vpxor 480(%rdi), %ymm15, %ymm8
vpxor 256(%rdi), %ymm14, %ymm14
vpor %ymm1, %ymm13, %ymm15
vpxor 0(%rsi), %ymm5, %ymm13
vpxor %ymm6, %ymm12, %ymm12
vpxor 448(%rdi), %ymm11, %ymm11
vpsrlq $23, %ymm8, %ymm9
vpsllq $2, %ymm12, %ymm2
vpxor 192(%rsi), %ymm10, %ymm10
vpxor 384(%rsi), %ymm3, %ymm5
vpsrlq $62, %ymm12, %ymm12
vpsllq $41, %ymm8, %ymm7
vpxor 160(%rsi), %ymm13, %ymm13
vpxor 448(%rsi), %ymm4, %ymm8
vpor %ymm2, %ymm12, %ymm12
vpsllq $39, %ymm11, %ymm3
vpor %ymm7, %ymm9, %ymm4
vpsrlq $9, %ymm14, %ymm6
vpxor 320(%rsi), %ymm13, %ymm13
vpsllq $55, %ymm14, %ymm14
vpsrlq $25, %ymm11, %ymm11
vpxor 352(%rsi), %ymm10, %ymm10
vpor %ymm14, %ymm6, %ymm14
vpor %ymm3, %ymm11, %ymm2
vpandn %ymm15, %ymm12, %ymm11
vpandn %ymm12, %ymm4, %ymm9
vpxor %ymm2, %ymm9, %ymm3
vpxor %ymm4, %ymm11, %ymm11
vpandn %ymm4, %ymm2, %ymm9
vpandn %ymm2, %ymm14, %ymm7
vpxor %ymm11, %ymm0, %ymm0
vpxor %ymm14, %ymm9, %ymm6
vpandn %ymm14, %ymm15, %ymm14
vpxor %ymm15, %ymm7, %ymm15
vpxor %ymm12, %ymm14, %ymm14
vpxor %ymm3, %ymm5, %ymm12
vpsrlq $63, %ymm0, %ymm9
vpxor %ymm6, %ymm10, %ymm10
vpxor %ymm15, %ymm13, %ymm1
vpsrlq $63, %ymm12, %ymm13
vpxor %ymm14, %ymm8, %ymm5
vpxor %ymm10, %ymm9, %ymm7
vpxor %ymm1, %ymm13, %ymm13
vpaddq %ymm0, %ymm0, %ymm2
vpaddq %ymm5, %ymm5, %ymm9
vpaddq %ymm12, %ymm12, %ymm4
vpxor %ymm2, %ymm7, %ymm2
vpxor %ymm4, %ymm13, %ymm13
vpsrlq $63, %ymm5, %ymm8
vpsrlq $63, %ymm1, %ymm7
vpxor %ymm12, %ymm8, %ymm12
vpxor %ymm0, %ymm7, %ymm4
vpaddq %ymm1, %ymm1, %ymm8
vpsrlq $63, %ymm10, %ymm0
vpxor %ymm9, %ymm12, %ymm12
vpxor %ymm8, %ymm4, %ymm9
vpxor %ymm5, %ymm0, %ymm1
vpxor 384(%rsi), %ymm2, %ymm0
vpaddq %ymm10, %ymm10, %ymm10
vpxor 192(%rsi), %ymm13, %ymm5
vpxor 576(%rsi), %ymm12, %ymm4
vpxor %ymm10, %ymm1, %ymm10
vpxor %ymm14, %ymm9, %ymm14
vpsllq $43, %ymm0, %ymm8
vpsrlq $21, %ymm0, %ymm1
vpor %ymm8, %ymm1, %ymm7
vpsllq $44, %ymm5, %ymm1
vpsrlq $20, %ymm5, %ymm8
vpxor 0(%rsi), %ymm10, %ymm0
vpor %ymm1, %ymm8, %ymm5
vpxor 288(%rsi), %ymm9, %ymm1
vpsllq $21, %ymm4, %ymm8
vpsrlq $43, %ymm4, %ymm4
vpor %ymm8, %ymm4, %ymm4
vpsllq $14, %ymm14, %ymm8
vpsrlq $50, %ymm14, %ymm14
vpor %ymm8, %ymm14, %ymm14
vpandn %ymm4, %ymm7, %ymm8
vpxor %ymm5, %ymm8, %ymm8
vmovdqu %ymm8, 32(%rdi)
vpandn %ymm14, %ymm4, %ymm8
vpxor %ymm7, %ymm8, %ymm8
vmovdqu %ymm8, 64(%rdi)
vpandn %ymm0, %ymm14, %ymm8
vpxor %ymm4, %ymm8, %ymm4
vmovdqu %ymm4, 96(%rdi)
vpandn %ymm7, %ymm5, %ymm8
vpxor %ymm3, %ymm2, %ymm4
vpandn %ymm5, %ymm0, %ymm5
vpxor 96(%rsi), %ymm12, %ymm7
vpxor %ymm0, %ymm8, %ymm8
vpxor %ymm14, %ymm5, %ymm14
vpxor 512(%rsi), %ymm13, %ymm5
vpxor 320(%rsi), %ymm10, %ymm0
vmovdqu %ymm14, 128(%rdi)
vpsrlq $36, %ymm7, %ymm14
vmovdqu 32(%rdx), %ymm3
vpxor %ymm3, %ymm8, %ymm3
vmovdqu %ymm3, 0(%rdi)
vpsllq $28, %ymm7, %ymm7
vpsllq $20, %ymm1, %ymm3
vpor %ymm7, %ymm14, %ymm14
vpsrlq $44, %ymm1, %ymm7
vpsllq $45, %ymm5, %ymm8
vpor %ymm3, %ymm7, %ymm1
vpsrlq $19, %ymm5, %ymm3
vpsrlq $3, %ymm4, %ymm7
vpor %ymm8, %ymm3, %ymm3
vpsllq $61, %ymm4, %ymm4
vpsllq $3, %ymm0, %ymm8
vpor %ymm4, %ymm7, %ymm4
vpsrlq $61, %ymm0, %ymm0
vpxor 224(%rsi), %ymm2, %ymm5
vpor %ymm8, %ymm0, %ymm8
vpxor 608(%rsi), %ymm9, %ymm7
vpandn %ymm8, %ymm1, %ymm0
vpxor %ymm14, %ymm0, %ymm0
vmovdqu %ymm0, 160(%rdi)
vpandn %ymm3, %ymm8, %ymm0
vpxor %ymm1, %ymm0, %ymm0
vmovdqu %ymm0, 192(%rdi)
vpandn %ymm4, %ymm3, %ymm0
vpxor %ymm8, %ymm0, %ymm8
vmovdqu %ymm8, 224(%rdi)
vpxor %ymm15, %ymm10, %ymm15
vpandn %ymm1, %ymm14, %ymm8
vpandn %ymm14, %ymm4, %ymm14
vpxor 416(%rsi), %ymm12, %ymm1
vpxor %ymm3, %ymm14, %ymm14
vpxor %ymm4, %ymm8, %ymm4
vpsllq $18, %ymm15, %ymm3
vpsrlq $46, %ymm15, %ymm15
vpor %ymm3, %ymm15, %ymm15
vmovdqu %ymm14, 256(%rdi)
vpxor 32(%rsi), %ymm13, %ymm14
vpsllq $25, %ymm1, %ymm3
vpsrlq $39, %ymm1, %ymm1
vpor %ymm3, %ymm1, %ymm0
vmovdqu %ymm4, 288(%rdi)
vpsllq $8, %ymm7, %ymm8
vpsrlq $56, %ymm7, %ymm4
vpor %ymm8, %ymm4, %ymm7
vpsrlq $58, %ymm5, %ymm3
vpsllq $6, %ymm5, %ymm8
vpaddq %ymm14, %ymm14, %ymm4
vpor %ymm8, %ymm3, %ymm5
vpsrlq $63, %ymm14, %ymm14
vpandn %ymm15, %ymm7, %ymm1
vpandn %ymm7, %ymm0, %ymm3
vpor %ymm4, %ymm14, %ymm14
vpxor %ymm0, %ymm1, %ymm8
vpandn %ymm0, %ymm5, %ymm0
vpxor %ymm5, %ymm3, %ymm1
vmovdqu %ymm8, 384(%rdi)
vpandn %ymm5, %ymm14, %ymm8
vpxor %ymm14, %ymm0, %ymm0
vpxor %ymm11, %ymm12, %ymm11
vpandn %ymm14, %ymm15, %ymm14
vpxor %ymm15, %ymm8, %ymm15
vpxor %ymm7, %ymm14, %ymm14
vpxor 128(%rsi), %ymm9, %ymm5
vmovdqu %ymm1, 352(%rdi)
vpxor 160(%rsi), %ymm10, %ymm7
vmovdqu %ymm14, 416(%rdi)
vpxor 352(%rsi), %ymm13, %ymm14
vpxor 544(%rsi), %ymm2, %ymm8
vmovdqu %ymm0, 320(%rdi)
vpsrlq $37, %ymm5, %ymm0
vpsllq $27, %ymm5, %ymm3
vpor %ymm3, %ymm0, %ymm1
vmovdqu %ymm15, 448(%rdi)
vpsllq $15, %ymm8, %ymm15
vpsrlq $49, %ymm8, %ymm3
vpor %ymm15, %ymm3, %ymm15
vpsrlq $54, %ymm14, %ymm8
vpsllq $10, %ymm14, %ymm14
vpor %ymm14, %ymm8, %ymm14
vpsllq $36, %ymm7, %ymm3
vpsrlq $28, %ymm7, %ymm7
vpor %ymm3, %ymm7, %ymm7
vpsllq $56, %ymm11, %ymm0
vpsrlq $8, %ymm11, %ymm11
vpandn %ymm15, %ymm14, %ymm5
vpor %ymm0, %ymm11, %ymm11
vpxor %ymm7, %ymm5, %ymm5
vpandn %ymm14, %ymm7, %ymm4
vpandn %ymm7, %ymm1, %ymm7
vpxor 64(%rsi), %ymm2, %ymm8
vpxor %ymm11, %ymm7, %ymm7
vpxor %ymm1, %ymm4, %ymm4
vpandn %ymm1, %ymm11, %ymm2
vmovdqu %ymm5, 512(%rdi)
vpxor %ymm15, %ymm2, %ymm2
vpandn %ymm11, %ymm15, %ymm11
vpxor 32(%rdi), %ymm5, %ymm15
vpxor 0(%rdi), %ymm4, %ymm0
vmovdqu %ymm4, 480(%rdi)
vpxor %ymm14, %ymm11, %ymm14
vpxor 256(%rsi), %ymm12, %ymm12
vpxor 128(%rdi), %ymm7, %ymm11
vmovdqu %ymm7, 608(%rdi)
vpsrlq $2, %ymm8, %ymm1
vpsllq $62, %ymm8, %ymm4
vpxor 192(%rdi), %ymm15, %ymm15
vpxor 96(%rdi), %ymm2, %ymm5
vmovdqu %ymm2, 576(%rdi)
vpor %ymm4, %ymm1, %ymm8
vpxor 64(%rdi), %ymm14, %ymm7
vpxor 288(%rdi), %ymm11, %ymm11
vmovdqu %ymm14, 544(%rdi)
vpxor %ymm6, %ymm13, %ymm14
vpxor 448(%rsi), %ymm9, %ymm13
vpxor 480(%rsi), %ymm10, %ymm10
vpsrlq $9, %ymm12, %ymm6
vpsrlq $62, %ymm14, %ymm2
vpxor 224(%rdi), %ymm7, %ymm9
vpsllq $2, %ymm14, %ymm14
vpsllq $55, %ymm12, %ymm12
vpxor 256(%rdi), %ymm5, %ymm5
vpor %ymm12, %ymm6, %ymm12
vpsrlq $23, %ymm10, %ymm6
vpor %ymm14, %ymm2, %ymm14
vpsllq $39, %ymm13, %ymm7
vpxor 160(%rdi), %ymm0, %ymm0
vpsllq $41, %ymm10, %ymm10
vpsrlq $25, %ymm13, %ymm13
vpxor 384(%rdi), %ymm9, %ymm4
vpor %ymm10, %ymm6, %ymm10
vpor %ymm7, %ymm13, %ymm13
vpxor 448(%rdi), %ymm11, %ymm11
vpxor 352(%rdi), %ymm15, %ymm15
vpandn %ymm14, %ymm10, %ymm9
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 416(%rdi), %ymm5, %ymm3
vpandn %ymm10, %ymm13, %ymm2
vpxor %ymm12, %ymm2, %ymm6
vpxor %ymm13, %ymm9, %ymm7
vpandn %ymm13, %ymm12, %ymm13
vpandn %ymm12, %ymm8, %ymm12
vpxor %ymm7, %ymm4, %ymm2
vpxor %ymm14, %ymm12, %ymm9
vpandn %ymm8, %ymm14, %ymm14
vpxor %ymm8, %ymm13, %ymm5
vpxor %ymm10, %ymm14, %ymm8
vpxor %ymm6, %ymm15, %ymm1
vpxor %ymm9, %ymm11, %ymm4
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm8, %ymm3, %ymm3
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kF_45_1
.p2align 4
kF_45_1:

vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm4, %ymm15
vpsrlq $63, %ymm3, %ymm12
vpaddq %ymm2, %ymm2, %ymm10
vpaddq %ymm3, %ymm3, %ymm14
vpxor %ymm2, %ymm15, %ymm15
vpsrlq $63, %ymm2, %ymm11
vpxor %ymm1, %ymm12, %ymm13
vpsrlq $63, %ymm0, %ymm12
vpxor %ymm14, %ymm13, %ymm13
vpxor %ymm3, %ymm12, %ymm12
vpxor %ymm0, %ymm11, %ymm14
vpaddq %ymm0, %ymm0, %ymm11
vpxor %ymm10, %ymm14, %ymm14
vpxor %ymm11, %ymm12, %ymm10
vpaddq %ymm4, %ymm4, %ymm11
vpsrlq $63, %ymm1, %ymm12
vpxor %ymm11, %ymm15, %ymm11
vpxor %ymm4, %ymm12, %ymm15
vpxor 384(%rdi), %ymm13, %ymm12
vpaddq %ymm1, %ymm1, %ymm0
vpxor %ymm0, %ymm15, %ymm15
vpxor 576(%rdi), %ymm11, %ymm4
vpxor %ymm9, %ymm10, %ymm2
vpxor 192(%rdi), %ymm14, %ymm9
vpsllq $43, %ymm12, %ymm0
vpsrlq $21, %ymm12, %ymm12
vpxor 0(%rdi), %ymm15, %ymm3
vpor %ymm0, %ymm12, %ymm12
vpxor 96(%rdi), %ymm11, %ymm0
vpsllq $44, %ymm9, %ymm1
vpsrlq $20, %ymm9, %ymm9
vpor %ymm1, %ymm9, %ymm9
vpsllq $21, %ymm4, %ymm1
vpsrlq $43, %ymm4, %ymm4
vpor %ymm1, %ymm4, %ymm4
vpsllq $14, %ymm2, %ymm1
vpsrlq $50, %ymm2, %ymm2
vpor %ymm1, %ymm2, %ymm1
vpandn %ymm4, %ymm12, %ymm2
vpxor %ymm9, %ymm2, %ymm2
vmovdqu %ymm2, 32(%rsi)
vpandn %ymm1, %ymm4, %ymm2
vpxor %ymm12, %ymm2, %ymm2
vmovdqu %ymm2, 64(%rsi)
vpandn %ymm3, %ymm1, %ymm2
vpxor %ymm4, %ymm2, %ymm2
vmovdqu %ymm2, 96(%rsi)
vpxor %ymm7, %ymm13, %ymm2
vpandn %ymm12, %ymm9, %ymm12
vpandn %ymm9, %ymm3, %ymm7
vpxor 512(%rdi), %ymm14, %ymm9
vpxor %ymm3, %ymm12, %ymm12
vpxor %ymm1, %ymm7, %ymm1
vpxor 320(%rdi), %ymm15, %ymm7
vpxor 288(%rdi), %ymm10, %ymm3
vmovdqu %ymm1, 128(%rsi)
vpsllq $28, %ymm0, %ymm1
vmovdqu (%rdx), %ymm4
vpxor %ymm4, %ymm12, %ymm12
vmovdqu %ymm12, 0(%rsi)
vpsrlq $36, %ymm0, %ymm12
vpxor 32(%rdi), %ymm14, %ymm4
vpor %ymm1, %ymm12, %ymm12
vpxor 608(%rdi), %ymm10, %ymm1
vpsllq $20, %ymm3, %ymm0
vpsrlq $44, %ymm3, %ymm3
vpor %ymm0, %ymm3, %ymm3
vpsllq $3, %ymm7, %ymm0
vpsrlq $61, %ymm7, %ymm7
vpor %ymm0, %ymm7, %ymm0
vpsllq $45, %ymm9, %ymm7
vpsrlq $19, %ymm9, %ymm9
vpor %ymm7, %ymm9, %ymm7
vpsllq $61, %ymm2, %ymm9
vpsrlq $3, %ymm2, %ymm2
vpor %ymm9, %ymm2, %ymm2
vpandn %ymm0, %ymm3, %ymm9
vpxor %ymm12, %ymm9, %ymm9
vmovdqu %ymm9, 160(%rsi)
vpandn %ymm7, %ymm0, %ymm9
vpxor %ymm3, %ymm9, %ymm9
vmovdqu %ymm9, 192(%rsi)
vpandn %ymm2, %ymm7, %ymm9
vpxor %ymm0, %ymm9, %ymm0
vmovdqu %ymm0, 224(%rsi)
vpxor %ymm5, %ymm15, %ymm0
vpandn %ymm3, %ymm12, %ymm9
vpandn %ymm12, %ymm2, %ymm12
vpxor 128(%rdi), %ymm10, %ymm5
vpxor %ymm7, %ymm12, %ymm12
vpxor %ymm2, %ymm9, %ymm2
vpxor 416(%rdi), %ymm11, %ymm7
vpxor 224(%rdi), %ymm13, %ymm3
vmovdqu %ymm12, 256(%rsi)
vpsrlq $56, %ymm1, %ymm12
vmovdqu %ymm2, 288(%rsi)
vpsllq $8, %ymm1, %ymm2
vpsrlq $63, %ymm4, %ymm1
vpaddq %ymm4, %ymm4, %ymm4
vpor %ymm2, %ymm12, %ymm12
vpor %ymm4, %ymm1, %ymm4
vpxor 544(%rdi), %ymm13, %ymm2
vpxor 160(%rdi), %ymm15, %ymm9
vpsllq $6, %ymm3, %ymm1
vpsrlq $58, %ymm3, %ymm3
vpor %ymm1, %ymm3, %ymm3
vpsllq $25, %ymm7, %ymm1
vpsrlq $39, %ymm7, %ymm7
vpor %ymm1, %ymm7, %ymm1
vpsllq $18, %ymm0, %ymm7
vpsrlq $46, %ymm0, %ymm0
vpor %ymm7, %ymm0, %ymm0
vpandn %ymm1, %ymm3, %ymm7
vpxor %ymm4, %ymm7, %ymm7
vmovdqu %ymm7, 320(%rsi)
vpandn %ymm12, %ymm1, %ymm7
vpxor %ymm3, %ymm7, %ymm7
vmovdqu %ymm7, 352(%rsi)
vpandn %ymm0, %ymm12, %ymm7
vpxor %ymm1, %ymm7, %ymm7
vmovdqu %ymm7, 384(%rsi)
vpxor %ymm8, %ymm11, %ymm7
vpandn %ymm3, %ymm4, %ymm8
vpandn %ymm4, %ymm0, %ymm3
vpxor 352(%rdi), %ymm14, %ymm4
vpxor %ymm12, %ymm3, %ymm12
vpxor %ymm0, %ymm8, %ymm1
vpsrlq $49, %ymm2, %ymm8
vpsllq $15, %ymm2, %ymm2
vpor %ymm2, %ymm8, %ymm8
vmovdqu %ymm12, 416(%rsi)
vpsllq $27, %ymm5, %ymm12
vpsrlq $37, %ymm5, %ymm5
vpor %ymm12, %ymm5, %ymm12
vmovdqu %ymm1, 448(%rsi)
vpsllq $56, %ymm7, %ymm2
vpsrlq $8, %ymm7, %ymm7
vpor %ymm2, %ymm7, %ymm7
vpsllq $10, %ymm4, %ymm1
vpsrlq $54, %ymm4, %ymm4
vpor %ymm1, %ymm4, %ymm5
vpsllq $36, %ymm9, %ymm2
vpsrlq $28, %ymm9, %ymm0
vpxor 64(%rdi), %ymm13, %ymm13
vpor %ymm2, %ymm0, %ymm9
vpandn %ymm7, %ymm8, %ymm1
vpxor 480(%rdi), %ymm15, %ymm15
vpandn %ymm12, %ymm7, %ymm3
vpxor %ymm8, %ymm3, %ymm4
vpxor %ymm5, %ymm1, %ymm2
vpandn %ymm8, %ymm5, %ymm0
vpandn %ymm5, %ymm9, %ymm1
vpxor %ymm9, %ymm0, %ymm5
vpandn %ymm9, %ymm12, %ymm9
vpxor %ymm12, %ymm1, %ymm12
vpxor %ymm6, %ymm14, %ymm14
vmovdqu %ymm4, 576(%rsi)
vpxor %ymm7, %ymm9, %ymm3
vpxor 96(%rsi), %ymm4, %ymm0
vpxor 64(%rsi), %ymm2, %ymm4
vpsllq $62, %ymm13, %ymm8
vmovdqu %ymm5, 512(%rsi)
vpxor 256(%rdi), %ymm11, %ymm11
vpxor 448(%rdi), %ymm10, %ymm10
vpsrlq $2, %ymm13, %ymm13
vpsllq $41, %ymm15, %ymm9
vmovdqu %ymm2, 544(%rsi)
vpor %ymm8, %ymm13, %ymm13
vpxor 128(%rsi), %ymm3, %ymm1
vpxor 32(%rsi), %ymm5, %ymm6
vpsrlq $23, %ymm15, %ymm15
vmovdqu %ymm3, 608(%rsi)
vpxor 0(%rsi), %ymm12, %ymm7
vpor %ymm9, %ymm15, %ymm15
vpxor 224(%rsi), %ymm4, %ymm3
vpsrlq $25, %ymm10, %ymm5
vmovdqu %ymm12, 480(%rsi)
vpsllq $2, %ymm14, %ymm12
vpsrlq $62, %ymm14, %ymm14
vpxor 256(%rsi), %ymm0, %ymm9
vpxor 192(%rsi), %ymm6, %ymm8
vpor %ymm12, %ymm14, %ymm12
vpsrlq $9, %ymm11, %ymm14
vpxor 288(%rsi), %ymm1, %ymm0
vpsllq $55, %ymm11, %ymm11
vpor %ymm11, %ymm14, %ymm11
vpsllq $39, %ymm10, %ymm10
vpxor 160(%rsi), %ymm7, %ymm14
vpandn %ymm13, %ymm12, %ymm6
vpor %ymm10, %ymm5, %ymm10
vpxor 416(%rsi), %ymm9, %ymm7
vpandn %ymm12, %ymm15, %ymm2
vpxor 384(%rsi), %ymm3, %ymm3
vpxor 448(%rsi), %ymm0, %ymm9
vpxor 320(%rsi), %ymm14, %ymm14
vpxor %ymm15, %ymm6, %ymm5
vpandn %ymm15, %ymm10, %ymm15
vpxor %ymm10, %ymm2, %ymm0
vpandn %ymm10, %ymm11, %ymm10
vpxor 352(%rsi), %ymm8, %ymm8
vpxor %ymm5, %ymm7, %ymm6
vpxor %ymm13, %ymm10, %ymm10
vpandn %ymm11, %ymm13, %ymm13
vpxor %ymm11, %ymm15, %ymm11
vpxor %ymm0, %ymm3, %ymm15
vpxor %ymm12, %ymm13, %ymm13
vpsrlq $63, %ymm15, %ymm12
vpsrlq $63, %ymm6, %ymm2
vpxor %ymm11, %ymm8, %ymm1
vpxor %ymm13, %ymm9, %ymm8
vpxor %ymm10, %ymm14, %ymm14
vpxor %ymm1, %ymm2, %ymm4
vpaddq %ymm15, %ymm15, %ymm3
vpxor %ymm14, %ymm12, %ymm12
vpaddq %ymm6, %ymm6, %ymm9
vpsrlq $63, %ymm8, %ymm2
vpsrlq $63, %ymm1, %ymm7
vpxor %ymm3, %ymm12, %ymm12
vpxor %ymm9, %ymm4, %ymm9
vpxor %ymm15, %ymm2, %ymm15
vpxor %ymm8, %ymm7, %ymm7
vpaddq %ymm8, %ymm8, %ymm4
vpaddq %ymm1, %ymm1, %ymm1
vpsrlq $63, %ymm14, %ymm8
vpaddq %ymm14, %ymm14, %ymm14
vpxor %ymm4, %ymm15, %ymm15
vpxor %ymm6, %ymm8, %ymm8
vpxor %ymm1, %ymm7, %ymm6
vpxor 384(%rsi), %ymm9, %ymm3
vpxor %ymm14, %ymm8, %ymm14
vpxor 192(%rsi), %ymm12, %ymm4
vpxor 576(%rsi), %ymm15, %ymm2
vpxor %ymm13, %ymm14, %ymm13
vpsllq $43, %ymm3, %ymm1
vpsrlq $21, %ymm3, %ymm8
vpxor 96(%rsi), %ymm15, %ymm3
vpor %ymm1, %ymm8, %ymm7
vpsrlq $20, %ymm4, %ymm8
vpxor 0(%rsi), %ymm6, %ymm1
vpsllq $44, %ymm4, %ymm4
vpor %ymm4, %ymm8, %ymm4
vpsllq $21, %ymm2, %ymm8
vpsrlq $43, %ymm2, %ymm2
vpor %ymm8, %ymm2, %ymm8
vpsllq $14, %ymm13, %ymm2
vpsrlq $50, %ymm13, %ymm13
vpor %ymm2, %ymm13, %ymm13
vpandn %ymm8, %ymm7, %ymm2
vpxor %ymm4, %ymm2, %ymm2
vmovdqu %ymm2, 32(%rdi)
vpandn %ymm13, %ymm8, %ymm2
vpxor %ymm7, %ymm2, %ymm2
vmovdqu %ymm2, 64(%rdi)
vpandn %ymm1, %ymm13, %ymm2
vpxor %ymm8, %ymm2, %ymm8
vmovdqu %ymm8, 96(%rdi)
vpandn %ymm7, %ymm4, %ymm7
vpxor %ymm0, %ymm9, %ymm0
vpandn %ymm4, %ymm1, %ymm4
vpxor 320(%rsi), %ymm6, %ymm8
vpxor %ymm1, %ymm7, %ymm7
vpxor %ymm13, %ymm4, %ymm13
vpxor 288(%rsi), %ymm14, %ymm1
vpxor 512(%rsi), %ymm12, %ymm4
vmovdqu %ymm13, 128(%rdi)
vpxor 224(%rsi), %ymm9, %ymm13
vmovdqu 32(%rdx), %ymm2
vpxor %ymm2, %ymm7, %ymm2
vmovdqu %ymm2, 0(%rdi)
vpsrlq $36, %ymm3, %ymm7
vpsllq $28, %ymm3, %ymm3
vpor %ymm3, %ymm7, %ymm3
vpsrlq $3, %ymm0, %ymm2
vpsllq $20, %ymm1, %ymm7
vpsrlq $44, %ymm1, %ymm1
vpor %ymm7, %ymm1, %ymm7
vpsllq $3, %ymm8, %ymm1
vpsrlq $61, %ymm8, %ymm8
vpor %ymm1, %ymm8, %ymm1
vpsllq $45, %ymm4, %ymm8
vpsrlq $19, %ymm4, %ymm4
vpor %ymm8, %ymm4, %ymm4
vpsllq $61, %ymm0, %ymm0
vpor %ymm0, %ymm2, %ymm8
vpxor %ymm10, %ymm6, %ymm10
vpxor 416(%rsi), %ymm15, %ymm2
vpandn %ymm1, %ymm7, %ymm0
vpxor %ymm3, %ymm0, %ymm0
vmovdqu %ymm0, 160(%rdi)
vpandn %ymm4, %ymm1, %ymm0
vpxor %ymm7, %ymm0, %ymm0
vmovdqu %ymm0, 192(%rdi)
vpandn %ymm8, %ymm4, %ymm0
vpxor %ymm1, %ymm0, %ymm1
vmovdqu %ymm1, 224(%rdi)
vpandn %ymm7, %ymm3, %ymm1
vpandn %ymm3, %ymm8, %ymm0
vpxor 32(%rsi), %ymm12, %ymm3
vpxor %ymm4, %ymm0, %ymm7
vpxor %ymm8, %ymm1, %ymm1
vpxor 608(%rsi), %ymm14, %ymm4
vpxor 160(%rsi), %ymm6, %ymm8
vmovdqu %ymm1, 288(%rdi)
vpxor 128(%rsi), %ymm14, %ymm1
vmovdqu %ymm7, 256(%rdi)
vpxor 352(%rsi), %ymm12, %ymm7
vpaddq %ymm3, %ymm3, %ymm0
vpsrlq $63, %ymm3, %ymm3
vpor %ymm0, %ymm3, %ymm0
vpsllq $6, %ymm13, %ymm3
vpsrlq $58, %ymm13, %ymm13
vpor %ymm3, %ymm13, %ymm13
vpsllq $25, %ymm2, %ymm3
vpsrlq $39, %ymm2, %ymm2
vpor %ymm3, %ymm2, %ymm2
vpsllq $8, %ymm4, %ymm3
vpsrlq $56, %ymm4, %ymm4
vpor %ymm3, %ymm4, %ymm4
vpsllq $18, %ymm10, %ymm3
vpsrlq $46, %ymm10, %ymm10
vpor %ymm3, %ymm10, %ymm10
vpandn %ymm2, %ymm13, %ymm3
vpxor %ymm0, %ymm3, %ymm3
vmovdqu %ymm3, 320(%rdi)
vpandn %ymm4, %ymm2, %ymm3
vpxor %ymm13, %ymm3, %ymm3
vmovdqu %ymm3, 352(%rdi)
vpandn %ymm10, %ymm4, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vmovdqu %ymm3, 384(%rdi)
vpxor %ymm5, %ymm15, %ymm3
vpandn %ymm13, %ymm0, %ymm13
vpandn %ymm0, %ymm10, %ymm2
vpxor 544(%rsi), %ymm9, %ymm5
vpxor %ymm4, %ymm2, %ymm0
vpxor %ymm10, %ymm13, %ymm10
vpsrlq $54, %ymm7, %ymm13
vpsllq $10, %ymm7, %ymm2
vpor %ymm2, %ymm13, %ymm13
vmovdqu %ymm0, 416(%rdi)
vpsllq $56, %ymm3, %ymm2
vpsrlq $8, %ymm3, %ymm3
vpor %ymm2, %ymm3, %ymm7
vmovdqu %ymm10, 448(%rdi)
vpsrlq $28, %ymm8, %ymm10
vpsllq $36, %ymm8, %ymm4
vpor %ymm4, %ymm10, %ymm10
vpsrlq $49, %ymm5, %ymm8
vpsllq $15, %ymm5, %ymm0
vpor %ymm0, %ymm8, %ymm0
vpsrlq $37, %ymm1, %ymm4
vpsllq $27, %ymm1, %ymm3
vpandn %ymm13, %ymm10, %ymm2
vpor %ymm3, %ymm4, %ymm1
vpxor 64(%rsi), %ymm9, %ymm4
vpxor 448(%rsi), %ymm14, %ymm14
vpandn %ymm0, %ymm13, %ymm9
vpxor %ymm10, %ymm9, %ymm5
vpandn %ymm10, %ymm1, %ymm10
vpxor %ymm1, %ymm2, %ymm2
vpxor %ymm11, %ymm12, %ymm11
vpandn %ymm1, %ymm7, %ymm12
vpxor %ymm7, %ymm10, %ymm10
vpandn %ymm7, %ymm0, %ymm8
vpxor 480(%rsi), %ymm6, %ymm3
vmovdqu %ymm2, 480(%rdi)
vpxor %ymm0, %ymm12, %ymm0
vpxor %ymm13, %ymm8, %ymm12
vpxor 32(%rdi), %ymm5, %ymm13
vpxor 128(%rdi), %ymm10, %ymm1
vmovdqu %ymm10, 608(%rdi)
vpxor 96(%rdi), %ymm0, %ymm10
vpxor 256(%rsi), %ymm15, %ymm15
vmovdqu %ymm5, 512(%rdi)
vpsllq $62, %ymm4, %ymm7
vpsrlq $2, %ymm4, %ymm4
vpor %ymm7, %ymm4, %ymm6
vpxor 64(%rdi), %ymm12, %ymm7
vpxor 0(%rdi), %ymm2, %ymm8
vmovdqu %ymm0, 576(%rdi)
vpsrlq $62, %ymm11, %ymm4
vpxor 192(%rdi), %ymm13, %ymm13
vpsllq $2, %ymm11, %ymm11
vpxor 256(%rdi), %ymm10, %ymm10
vmovdqu %ymm12, 544(%rdi)
vpsrlq $25, %ymm14, %ymm12
vpor %ymm11, %ymm4, %ymm11
vpxor 288(%rdi), %ymm1, %ymm2
vpsrlq $23, %ymm3, %ymm4
vpxor 160(%rdi), %ymm8, %ymm1
vpsllq $39, %ymm14, %ymm14
vpsllq $41, %ymm3, %ymm9
vpxor 224(%rdi), %ymm7, %ymm5
vpxor 416(%rdi), %ymm10, %ymm10
vpor %ymm9, %ymm4, %ymm4
vpsllq $55, %ymm15, %ymm8
vpor %ymm14, %ymm12, %ymm12
vpsrlq $9, %ymm15, %ymm15
vpor %ymm8, %ymm15, %ymm15
vpxor 448(%rdi), %ymm2, %ymm14
vpxor 320(%rdi), %ymm1, %ymm0
vpandn %ymm11, %ymm4, %ymm7
vpxor 352(%rdi), %ymm13, %ymm13
vpandn %ymm6, %ymm11, %ymm9
vpxor 384(%rdi), %ymm5, %ymm1
vpxor %ymm12, %ymm7, %ymm7
vpxor %ymm4, %ymm9, %ymm8
vpandn %ymm4, %ymm12, %ymm4
vpandn %ymm12, %ymm15, %ymm12
vpandn %ymm15, %ymm6, %ymm2
vpxor %ymm11, %ymm2, %ymm9
vpxor %ymm6, %ymm12, %ymm5
vpxor %ymm15, %ymm4, %ymm6
vpxor %ymm7, %ymm1, %ymm2
vpxor %ymm9, %ymm14, %ymm4
vpxor %ymm8, %ymm10, %ymm3
vpxor %ymm6, %ymm13, %ymm1
vpxor %ymm5, %ymm0, %ymm0
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kG_20_7
.p2align 4
kG_20_7:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm1, %ymm12
vpsrlq $63, %ymm3, %ymm13
vpaddq %ymm4, %ymm4, %ymm11
vpaddq %ymm1, %ymm1, %ymm10
vpxor %ymm1, %ymm13, %ymm15
vpxor %ymm4, %ymm12, %ymm14
vpsrlq $63, %ymm4, %ymm13
vpsrlq $63, %ymm2, %ymm12
vpxor %ymm10, %ymm14, %ymm10
vpxor %ymm0, %ymm12, %ymm14
vpxor %ymm2, %ymm13, %ymm13
vpaddq %ymm2, %ymm2, %ymm12
vpxor %ymm12, %ymm14, %ymm14
vpxor %ymm11, %ymm13, %ymm11
vpaddq %ymm3, %ymm3, %ymm13
vpaddq %ymm0, %ymm0, %ymm12
vpxor %ymm13, %ymm15, %ymm15
vpsrlq $63, %ymm0, %ymm13
vpxor 576(%rdi), %ymm11, %ymm0
vpxor 0(%rdi), %ymm10, %ymm1
vpxor %ymm3, %ymm13, %ymm13
vpxor 192(%rdi), %ymm14, %ymm2
vpxor 384(%rdi), %ymm15, %ymm3
vpxor %ymm12, %ymm13, %ymm13
vpxor %ymm9, %ymm13, %ymm12
vpsrlq $14, %ymm12, %ymm9
vpsllq $36, %ymm1, %ymm4
vpsrlq $28, %ymm1, %ymm1
vpor %ymm4, %ymm1, %ymm1
vpsllq $16, %ymm2, %ymm4
vpsrlq $48, %ymm2, %ymm2
vpor %ymm4, %ymm2, %ymm4
vpsllq $15, %ymm3, %ymm2
vpsrlq $49, %ymm3, %ymm3
vpor %ymm2, %ymm3, %ymm2
vpsllq $57, %ymm0, %ymm3
vpsrlq $7, %ymm0, %ymm0
vpor %ymm3, %ymm0, %ymm3
vpsllq $50, %ymm12, %ymm12
vpor %ymm12, %ymm9, %ymm12
vpxor 288(%rdi), %ymm13, %ymm9
vpandn %ymm3, %ymm2, %ymm0
vpxor %ymm4, %ymm0, %ymm0
vmovdqu %ymm0, 32(%rsi)
vpandn %ymm12, %ymm3, %ymm0
vpxor %ymm2, %ymm0, %ymm0
vmovdqu %ymm0, 64(%rsi)
vpandn %ymm1, %ymm12, %ymm0
vpxor %ymm3, %ymm0, %ymm3
vmovdqu %ymm3, 96(%rsi)
vpandn %ymm2, %ymm4, %ymm2
vmovdqu (%rdx), %ymm0
vpandn %ymm4, %ymm1, %ymm3
vpxor %ymm1, %ymm2, %ymm1
vpxor %ymm12, %ymm3, %ymm12
vpxor 512(%rdi), %ymm14, %ymm4
vpxor %ymm7, %ymm15, %ymm2
vmovdqu %ymm12, 128(%rsi)
vpshufb 672(%rsi), %ymm9, %ymm12
vpxor 320(%rdi), %ymm10, %ymm3
vpsllq $33, %ymm2, %ymm7
vpxor %ymm0, %ymm1, %ymm9
vpsrlq $31, %ymm2, %ymm2
vpxor 96(%rdi), %ymm11, %ymm0
vmovdqu %ymm9, 0(%rsi)
vpor %ymm7, %ymm2, %ymm7
vpsrlq $47, %ymm4, %ymm2
vpsllq $17, %ymm4, %ymm4
vpor %ymm4, %ymm2, %ymm9
vpsllq $39, %ymm3, %ymm4
vpsrlq $25, %ymm3, %ymm3
vpor %ymm4, %ymm3, %ymm4
vpxor 224(%rdi), %ymm15, %ymm3
vpandn %ymm7, %ymm9, %ymm1
vpandn %ymm4, %ymm12, %ymm2
vpxor %ymm0, %ymm2, %ymm2
vmovdqu %ymm2, 160(%rsi)
vpandn %ymm9, %ymm4, %ymm2
vpxor %ymm4, %ymm1, %ymm1
vmovdqu %ymm1, 224(%rsi)
vpxor %ymm12, %ymm2, %ymm2
vpandn %ymm12, %ymm0, %ymm12
vpandn %ymm0, %ymm7, %ymm1
vpxor 416(%rdi), %ymm11, %ymm0
vmovdqu %ymm2, 192(%rsi)
vpxor %ymm9, %ymm1, %ymm1
vpxor %ymm7, %ymm12, %ymm12
vpxor 608(%rdi), %ymm13, %ymm7
vpxor 32(%rdi), %ymm14, %ymm4
vmovdqu %ymm1, 256(%rsi)
vpxor %ymm5, %ymm10, %ymm9
vpsrlq $22, %ymm3, %ymm5
vpsllq $42, %ymm3, %ymm2
vpor %ymm2, %ymm5, %ymm2
vmovdqu %ymm12, 288(%rsi)
vpsrlq $10, %ymm9, %ymm12
vpsllq $54, %ymm9, %ymm1
vpor %ymm1, %ymm12, %ymm12
vpsrlq $3, %ymm0, %ymm1
vpsllq $61, %ymm0, %ymm0
vpor %ymm0, %ymm1, %ymm0
vpsllq $44, %ymm7, %ymm1
vpsrlq $20, %ymm7, %ymm3
vpor %ymm1, %ymm3, %ymm5
vpsrlq $27, %ymm4, %ymm9
vpsllq $37, %ymm4, %ymm4
vpandn %ymm0, %ymm2, %ymm7
vpor %ymm4, %ymm9, %ymm3
vpxor 160(%rdi), %ymm10, %ymm1
vpxor 128(%rdi), %ymm13, %ymm9
vpxor %ymm3, %ymm7, %ymm4
vmovdqu %ymm4, 320(%rsi)
vpxor 352(%rdi), %ymm14, %ymm7
vpandn %ymm5, %ymm0, %ymm4
vpxor %ymm2, %ymm4, %ymm4
vmovdqu %ymm4, 352(%rsi)
vpandn %ymm12, %ymm5, %ymm4
vpxor %ymm0, %ymm4, %ymm0
vmovdqu %ymm0, 384(%rsi)
vpxor 544(%rdi), %ymm15, %ymm4
vpandn %ymm3, %ymm12, %ymm0
vpandn %ymm2, %ymm3, %ymm2
vpxor %ymm5, %ymm0, %ymm5
vpxor %ymm8, %ymm11, %ymm3
vpxor %ymm12, %ymm2, %ymm12
vpshufb 640(%rsi), %ymm1, %ymm8
vpsllq $28, %ymm3, %ymm0
vpsllq $63, %ymm9, %ymm1
vmovdqu %ymm12, 448(%rsi)
vpsrlq $1, %ymm9, %ymm12
vmovdqu %ymm5, 416(%rsi)
vpsrlq $36, %ymm3, %ymm5
vpor %ymm0, %ymm5, %ymm2
vpor %ymm1, %ymm12, %ymm12
vpsllq $46, %ymm7, %ymm3
vpsrlq $18, %ymm7, %ymm0
vpor %ymm3, %ymm0, %ymm3
vpandn %ymm12, %ymm2, %ymm9
vpsrlq $13, %ymm4, %ymm1
vpsllq $51, %ymm4, %ymm4
vpor %ymm4, %ymm1, %ymm5
vpandn %ymm2, %ymm5, %ymm7
vpxor %ymm5, %ymm9, %ymm9
vpandn %ymm3, %ymm8, %ymm1
vpandn %ymm5, %ymm3, %ymm0
vpxor %ymm3, %ymm7, %ymm3
vpxor %ymm12, %ymm1, %ymm7
vpandn %ymm8, %ymm12, %ymm12
vpxor %ymm8, %ymm0, %ymm8
vmovdqu %ymm9, 576(%rsi)
vpxor 0(%rsi), %ymm7, %ymm0
vpxor %ymm2, %ymm12, %ymm12
vpxor 64(%rsi), %ymm3, %ymm5
vmovdqu %ymm3, 544(%rsi)
vpxor 96(%rsi), %ymm9, %ymm1
vpxor 32(%rsi), %ymm8, %ymm9
vmovdqu %ymm8, 512(%rsi)
vpxor 128(%rsi), %ymm12, %ymm2
vmovdqu %ymm12, 608(%rsi)
vmovdqu %ymm7, 480(%rsi)
vpxor 256(%rdi), %ymm11, %ymm11
vpxor 448(%rdi), %ymm13, %ymm12
vpxor 64(%rdi), %ymm15, %ymm15
vpxor 224(%rsi), %ymm5, %ymm13
vpxor 160(%rsi), %ymm0, %ymm0
vpxor 256(%rsi), %ymm1, %ymm3
vpxor 192(%rsi), %ymm9, %ymm9
vpxor 480(%rdi), %ymm10, %ymm10
vpxor 288(%rsi), %ymm2, %ymm1
vpsllq $27, %ymm11, %ymm4
vpsrlq $37, %ymm11, %ymm11
vpor %ymm4, %ymm11, %ymm11
vpsrlq $30, %ymm15, %ymm7
vpsllq $11, %ymm12, %ymm5
vpsrlq $53, %ymm12, %ymm12
vpsllq $34, %ymm15, %ymm15
vpor %ymm5, %ymm12, %ymm12
vpor %ymm15, %ymm7, %ymm15
vpxor 384(%rsi), %ymm13, %ymm13
vpxor 320(%rsi), %ymm0, %ymm5
vpxor 352(%rsi), %ymm9, %ymm7
vpxor %ymm6, %ymm14, %ymm14
vpxor 416(%rsi), %ymm3, %ymm0
vpsllq $38, %ymm14, %ymm8
vpsllq $13, %ymm10, %ymm9
vpxor 448(%rsi), %ymm1, %ymm1
vpandn %ymm12, %ymm11, %ymm4
vpsrlq $51, %ymm10, %ymm10
vpsrlq $26, %ymm14, %ymm14
vpxor %ymm15, %ymm4, %ymm2
vpandn %ymm11, %ymm15, %ymm3
vpor %ymm9, %ymm10, %ymm10
vpor %ymm8, %ymm14, %ymm14
vpandn %ymm14, %ymm10, %ymm9
vpandn %ymm15, %ymm14, %ymm15
vpxor %ymm14, %ymm3, %ymm14
vpandn %ymm10, %ymm12, %ymm4
vpxor %ymm12, %ymm9, %ymm12
vpxor %ymm10, %ymm15, %ymm10
vpxor %ymm11, %ymm4, %ymm15
vpxor %ymm12, %ymm13, %ymm13
vpxor %ymm2, %ymm5, %ymm11
vpaddq %ymm13, %ymm13, %ymm5
vpsrlq $63, %ymm13, %ymm4
vpxor %ymm15, %ymm7, %ymm7
vpxor %ymm10, %ymm0, %ymm9
vpxor %ymm11, %ymm4, %ymm6
vpxor %ymm14, %ymm1, %ymm8
vpsrlq $63, %ymm9, %ymm1
vpaddq %ymm9, %ymm9, %ymm4
vpxor %ymm5, %ymm6, %ymm6
vpxor %ymm7, %ymm1, %ymm3
vpsrlq $63, %ymm7, %ymm0
vpaddq %ymm7, %ymm7, %ymm1
vpxor %ymm4, %ymm3, %ymm4
vpxor %ymm8, %ymm0, %ymm7
vpsrlq $63, %ymm8, %ymm5
vpaddq %ymm8, %ymm8, %ymm0
vpxor %ymm13, %ymm5, %ymm13
vpxor %ymm1, %ymm7, %ymm1
vpxor 192(%rsi), %ymm6, %ymm5
vpxor 384(%rsi), %ymm4, %ymm3
vpxor %ymm0, %ymm13, %ymm13
vpxor 0(%rsi), %ymm1, %ymm0
vpaddq %ymm11, %ymm11, %ymm8
vpsrlq $63, %ymm11, %ymm11
vpxor %ymm9, %ymm11, %ymm11
vpxor 576(%rsi), %ymm13, %ymm7
vpxor %ymm8, %ymm11, %ymm11
vpxor %ymm14, %ymm11, %ymm14
vpsllq $42, %ymm14, %ymm9
vpsllq $28, %ymm0, %ymm8
vpsrlq $36, %ymm0, %ymm0
vpor %ymm8, %ymm0, %ymm0
vpshufb 640(%rsi), %ymm5, %ymm5
vpsllq $7, %ymm3, %ymm8
vpsrlq $57, %ymm3, %ymm3
vpor %ymm8, %ymm3, %ymm3
vpsllq $49, %ymm7, %ymm8
vpsrlq $15, %ymm7, %ymm7
vpor %ymm8, %ymm7, %ymm8
vpsrlq $22, %ymm14, %ymm14
vpor %ymm9, %ymm14, %ymm14
vpxor 96(%rsi), %ymm13, %ymm7
vpandn %ymm8, %ymm3, %ymm9
vpxor %ymm5, %ymm9, %ymm9
vmovdqu %ymm9, 32(%rdi)
vpandn %ymm14, %ymm8, %ymm9
vpxor %ymm3, %ymm9, %ymm9
vmovdqu %ymm9, 64(%rdi)
vpandn %ymm0, %ymm14, %ymm9
vpxor %ymm8, %ymm9, %ymm9
vmovdqu %ymm9, 96(%rdi)
vpandn %ymm3, %ymm5, %ymm8
vpshufb 672(%rsi), %ymm7, %ymm3
vpandn %ymm5, %ymm0, %ymm7
vmovdqu 32(%rdx), %ymm9
vpxor %ymm0, %ymm8, %ymm5
vpxor %ymm14, %ymm7, %ymm14
vpxor 512(%rsi), %ymm6, %ymm7
vpxor 288(%rsi), %ymm11, %ymm8
vmovdqu %ymm14, 128(%rdi)
vpxor %ymm12, %ymm4, %ymm14
vpxor 320(%rsi), %ymm1, %ymm12
vpxor %ymm9, %ymm5, %ymm9
vpsllq $25, %ymm14, %ymm5
vmovdqu %ymm9, 0(%rdi)
vpsrlq $39, %ymm14, %ymm14
vpor %ymm5, %ymm14, %ymm14
vpsllq $48, %ymm8, %ymm9
vpsrlq $16, %ymm8, %ymm5
vpor %ymm9, %ymm5, %ymm8
vpsrlq $33, %ymm12, %ymm9
vpsllq $31, %ymm12, %ymm12
vpandn %ymm3, %ymm14, %ymm0
vpor %ymm12, %ymm9, %ymm12
vpsllq $9, %ymm7, %ymm5
vpsrlq $55, %ymm7, %ymm9
vpor %ymm5, %ymm9, %ymm9
vpxor 224(%rsi), %ymm4, %ymm5
vpandn %ymm12, %ymm8, %ymm7
vpxor %ymm3, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rdi)
vpandn %ymm9, %ymm12, %ymm7
vpxor %ymm8, %ymm7, %ymm7
vpandn %ymm8, %ymm3, %ymm8
vmovdqu %ymm7, 192(%rdi)
vpxor %ymm9, %ymm0, %ymm0
vpxor %ymm14, %ymm8, %ymm8
vpandn %ymm14, %ymm9, %ymm14
vpxor 416(%rsi), %ymm13, %ymm9
vmovdqu %ymm0, 256(%rdi)
vpxor %ymm12, %ymm14, %ymm12
vpxor 32(%rsi), %ymm6, %ymm14
vpxor 608(%rsi), %ymm11, %ymm7
vmovdqu %ymm8, 288(%rdi)
vmovdqu %ymm12, 224(%rdi)
vpxor %ymm2, %ymm1, %ymm12
vpsllq $46, %ymm12, %ymm8
vpsrlq $18, %ymm12, %ymm12
vpor %ymm8, %ymm12, %ymm12
vpsrlq $30, %ymm5, %ymm3
vpsllq $34, %ymm5, %ymm5
vpor %ymm5, %ymm3, %ymm5
vpsllq $53, %ymm9, %ymm3
vpsrlq $11, %ymm9, %ymm8
vpor %ymm3, %ymm8, %ymm8
vpsrlq $35, %ymm14, %ymm3
vpsllq $29, %ymm14, %ymm14
vpor %ymm14, %ymm3, %ymm14
vpsllq $36, %ymm7, %ymm3
vpsrlq $28, %ymm7, %ymm2
vpandn %ymm8, %ymm5, %ymm9
vpor %ymm3, %ymm2, %ymm0
vpxor 352(%rsi), %ymm6, %ymm7
vpxor 128(%rsi), %ymm11, %ymm2
vpxor %ymm14, %ymm9, %ymm9
vmovdqu %ymm9, 320(%rdi)
vpxor 160(%rsi), %ymm1, %ymm9
vpandn %ymm0, %ymm8, %ymm3
vpxor %ymm5, %ymm3, %ymm3
vmovdqu %ymm3, 352(%rdi)
vpandn %ymm12, %ymm0, %ymm3
vpxor %ymm8, %ymm3, %ymm8
vmovdqu %ymm8, 384(%rdi)
vpxor %ymm10, %ymm13, %ymm10
vpxor 544(%rsi), %ymm4, %ymm3
vpandn %ymm14, %ymm12, %ymm8
vpandn %ymm5, %ymm14, %ymm14
vpxor %ymm12, %ymm14, %ymm12
vpxor %ymm0, %ymm8, %ymm14
vpsllq $20, %ymm10, %ymm5
vpsrlq $44, %ymm10, %ymm10
vmovdqu %ymm12, 448(%rdi)
vpsrlq $9, %ymm2, %ymm12
vpsllq $55, %ymm2, %ymm8
vmovdqu %ymm14, 416(%rdi)
vpor %ymm5, %ymm10, %ymm14
vpor %ymm8, %ymm12, %ymm12
vpsllq $38, %ymm7, %ymm10
vpsrlq $26, %ymm7, %ymm2
vpor %ymm10, %ymm2, %ymm10
vpandn %ymm12, %ymm14, %ymm7
vpandn %ymm9, %ymm12, %ymm2
vpandn %ymm10, %ymm9, %ymm8
vpxor %ymm12, %ymm8, %ymm12
vpsllq $43, %ymm3, %ymm0
vpsrlq $21, %ymm3, %ymm8
vpxor %ymm14, %ymm2, %ymm2
vmovdqu %ymm12, 480(%rdi)
vpor %ymm0, %ymm8, %ymm0
vpxor 0(%rdi), %ymm12, %ymm12
vpxor 128(%rdi), %ymm2, %ymm5
vmovdqu %ymm2, 608(%rdi)
vpxor %ymm0, %ymm7, %ymm7
vpandn %ymm14, %ymm0, %ymm14
vpandn %ymm0, %ymm10, %ymm2
vpxor %ymm9, %ymm2, %ymm3
vpxor %ymm10, %ymm14, %ymm14
vpxor 96(%rdi), %ymm7, %ymm10
vmovdqu %ymm7, 576(%rdi)
vpxor 32(%rdi), %ymm3, %ymm7
vpxor 64(%rdi), %ymm14, %ymm9
vmovdqu %ymm3, 512(%rdi)
vmovdqu %ymm14, 544(%rdi)
vpxor 256(%rsi), %ymm13, %ymm13
vpxor 448(%rsi), %ymm11, %ymm14
vpxor 64(%rsi), %ymm4, %ymm11
vpxor 288(%rdi), %ymm5, %ymm4
vpxor 160(%rdi), %ymm12, %ymm12
vpxor 256(%rdi), %ymm10, %ymm10
vpxor 192(%rdi), %ymm7, %ymm7
vpxor 224(%rdi), %ymm9, %ymm8
vpxor 480(%rsi), %ymm1, %ymm0
vpsllq $3, %ymm14, %ymm9
vpsrlq $61, %ymm14, %ymm14
vpor %ymm9, %ymm14, %ymm14
vpsllq $26, %ymm11, %ymm1
vpsrlq $38, %ymm11, %ymm11
vpor %ymm1, %ymm11, %ymm11
vpsrlq $45, %ymm13, %ymm2
vpsllq $19, %ymm13, %ymm13
vpor %ymm13, %ymm2, %ymm13
vpxor 320(%rdi), %ymm12, %ymm12
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 416(%rdi), %ymm10, %ymm10
vpxor 384(%rdi), %ymm8, %ymm2
vpxor 352(%rdi), %ymm7, %ymm1
vpxor %ymm15, %ymm6, %ymm15
vpandn %ymm13, %ymm11, %ymm8
vpsllq $30, %ymm15, %ymm7
vpsrlq $34, %ymm15, %ymm15
vpandn %ymm14, %ymm13, %ymm6
vpor %ymm7, %ymm15, %ymm15
vpxor %ymm11, %ymm6, %ymm5
vpsrlq $59, %ymm0, %ymm9
vpsllq $5, %ymm0, %ymm0
vpor %ymm0, %ymm9, %ymm7
vpxor %ymm15, %ymm8, %ymm9
vpandn %ymm11, %ymm15, %ymm11
vpandn %ymm15, %ymm7, %ymm15
vpxor %ymm7, %ymm11, %ymm8
vpandn %ymm7, %ymm14, %ymm11
vpxor %ymm14, %ymm15, %ymm7
vpxor %ymm9, %ymm4, %ymm4
vpxor %ymm13, %ymm11, %ymm6
vpxor %ymm5, %ymm12, %ymm0
vpxor %ymm8, %ymm10, %ymm3
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm6, %ymm1, %ymm1
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kG_30_7
.p2align 4
kG_30_7:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm4, %ymm10
vpsrlq $63, %ymm2, %ymm13
vpaddq %ymm4, %ymm4, %ymm15
vpaddq %ymm3, %ymm3, %ymm14
vpxor %ymm2, %ymm10, %ymm12
vpaddq %ymm2, %ymm2, %ymm10
vpxor %ymm0, %ymm13, %ymm13
vpsrlq $63, %ymm3, %ymm11
vpxor %ymm10, %ymm13, %ymm10
vpxor %ymm15, %ymm12, %ymm15
vpxor %ymm1, %ymm11, %ymm12
vpsrlq $63, %ymm1, %ymm13
vpxor %ymm4, %ymm13, %ymm13
vpxor %ymm14, %ymm12, %ymm14
vpaddq %ymm1, %ymm1, %ymm12
vpxor 576(%rdi), %ymm15, %ymm11
vpxor %ymm12, %ymm13, %ymm12
vpxor 384(%rdi), %ymm14, %ymm1
vpsrlq $63, %ymm0, %ymm13
vpaddq %ymm0, %ymm0, %ymm0
vpxor %ymm3, %ymm13, %ymm13
vpxor 192(%rdi), %ymm10, %ymm2
vpxor 0(%rdi), %ymm12, %ymm4
vpxor %ymm0, %ymm13, %ymm13
vpxor %ymm9, %ymm13, %ymm0
vpsrlq $14, %ymm0, %ymm9
vpsllq $36, %ymm4, %ymm3
vpsrlq $28, %ymm4, %ymm4
vpor %ymm3, %ymm4, %ymm4
vpsllq $16, %ymm2, %ymm3
vpsrlq $48, %ymm2, %ymm2
vpor %ymm3, %ymm2, %ymm2
vpsllq $15, %ymm1, %ymm3
vpsrlq $49, %ymm1, %ymm1
vpor %ymm3, %ymm1, %ymm1
vpsllq $57, %ymm11, %ymm3
vpsrlq $7, %ymm11, %ymm11
vpor %ymm3, %ymm11, %ymm11
vpsllq $50, %ymm0, %ymm0
vpor %ymm0, %ymm9, %ymm9
vpxor 288(%rdi), %ymm13, %ymm0
vpandn %ymm11, %ymm1, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rsi)
vpandn %ymm9, %ymm11, %ymm3
vpxor %ymm1, %ymm3, %ymm3
vmovdqu %ymm3, 64(%rsi)
vpandn %ymm4, %ymm9, %ymm3
vpxor %ymm11, %ymm3, %ymm11
vmovdqu %ymm11, 96(%rsi)
vpandn %ymm1, %ymm2, %ymm11
vmovdqu (%rdx), %ymm3
vpandn %ymm2, %ymm4, %ymm1
vpxor %ymm4, %ymm11, %ymm11
vpxor %ymm9, %ymm1, %ymm9
vpxor 512(%rdi), %ymm10, %ymm4
vpxor %ymm7, %ymm14, %ymm1
vmovdqu %ymm9, 128(%rsi)
vpshufb 672(%rsi), %ymm0, %ymm2
vpxor 320(%rdi), %ymm12, %ymm9
vpsllq $33, %ymm1, %ymm7
vpxor %ymm3, %ymm11, %ymm0
vpsrlq $31, %ymm1, %ymm11
vpxor 96(%rdi), %ymm15, %ymm3
vmovdqu %ymm0, 0(%rsi)
vpor %ymm7, %ymm11, %ymm11
vpxor 32(%rdi), %ymm10, %ymm1
vpsrlq $47, %ymm4, %ymm7
vpsllq $39, %ymm9, %ymm0
vpsrlq $25, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm0
vpsllq $17, %ymm4, %ymm9
vpor %ymm9, %ymm7, %ymm4
vpxor 608(%rdi), %ymm13, %ymm9
vpandn %ymm0, %ymm2, %ymm7
vpxor %ymm3, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rsi)
vpandn %ymm4, %ymm0, %ymm7
vpxor %ymm2, %ymm7, %ymm7
vmovdqu %ymm7, 192(%rsi)
vpandn %ymm11, %ymm4, %ymm7
vpxor %ymm0, %ymm7, %ymm7
vmovdqu %ymm7, 224(%rsi)
vpxor %ymm5, %ymm12, %ymm7
vpandn %ymm2, %ymm3, %ymm0
vpandn %ymm3, %ymm11, %ymm5
vpxor 224(%rdi), %ymm14, %ymm2
vpxor %ymm4, %ymm5, %ymm4
vpxor %ymm11, %ymm0, %ymm11
vpxor 416(%rdi), %ymm15, %ymm0
vpsllq $54, %ymm7, %ymm3
vmovdqu %ymm4, 256(%rsi)
vpsrlq $10, %ymm7, %ymm7
vpsllq $44, %ymm9, %ymm5
vpor %ymm3, %ymm7, %ymm7
vmovdqu %ymm11, 288(%rsi)
vpsrlq $20, %ymm9, %ymm11
vpsllq $37, %ymm1, %ymm4
vpor %ymm5, %ymm11, %ymm11
vpsrlq $27, %ymm1, %ymm5
vpor %ymm4, %ymm5, %ymm3
vpandn %ymm7, %ymm11, %ymm9
vpandn %ymm3, %ymm7, %ymm4
vpxor %ymm11, %ymm4, %ymm5
vmovdqu %ymm5, 416(%rsi)
vpsrlq $22, %ymm2, %ymm5
vpsllq $42, %ymm2, %ymm2
vpxor 128(%rdi), %ymm13, %ymm1
vpor %ymm2, %ymm5, %ymm2
vpsrlq $3, %ymm0, %ymm4
vpsllq $61, %ymm0, %ymm5
vpor %ymm5, %ymm4, %ymm4
vpxor 160(%rdi), %ymm12, %ymm5
vpandn %ymm4, %ymm2, %ymm0
vpxor %ymm3, %ymm0, %ymm0
vmovdqu %ymm0, 320(%rsi)
vpandn %ymm11, %ymm4, %ymm11
vpxor %ymm4, %ymm9, %ymm9
vpxor %ymm8, %ymm15, %ymm8
vpxor 544(%rdi), %ymm14, %ymm4
vmovdqu %ymm9, 384(%rsi)
vpxor 352(%rdi), %ymm10, %ymm0
vpxor %ymm2, %ymm11, %ymm11
vpandn %ymm2, %ymm3, %ymm2
vpsllq $28, %ymm8, %ymm9
vpxor %ymm7, %ymm2, %ymm7
vpsrlq $36, %ymm8, %ymm2
vmovdqu %ymm11, 352(%rsi)
vpor %ymm9, %ymm2, %ymm11
vpsllq $63, %ymm1, %ymm3
vpsrlq $1, %ymm1, %ymm9
vmovdqu %ymm7, 448(%rsi)
vpor %ymm3, %ymm9, %ymm8
vpshufb 640(%rsi), %ymm5, %ymm5
vpandn %ymm8, %ymm11, %ymm1
vpsllq $51, %ymm4, %ymm2
vpsrlq $13, %ymm4, %ymm7
vpor %ymm2, %ymm7, %ymm9
vpsllq $46, %ymm0, %ymm2
vpsrlq $18, %ymm0, %ymm7
vpor %ymm2, %ymm7, %ymm2
vpandn %ymm11, %ymm9, %ymm3
vpxor %ymm9, %ymm1, %ymm0
vpxor %ymm2, %ymm3, %ymm7
vpandn %ymm9, %ymm2, %ymm1
vpxor 96(%rsi), %ymm0, %ymm4
vmovdqu %ymm0, 576(%rsi)
vpxor 64(%rsi), %ymm7, %ymm9
vmovdqu %ymm7, 544(%rsi)
vpandn %ymm2, %ymm5, %ymm3
vpxor %ymm5, %ymm1, %ymm7
vpandn %ymm5, %ymm8, %ymm2
vpxor 64(%rdi), %ymm14, %ymm14
vpxor %ymm8, %ymm3, %ymm8
vpxor %ymm11, %ymm2, %ymm11
vpxor 32(%rsi), %ymm7, %ymm5
vmovdqu %ymm7, 512(%rsi)
vpxor 0(%rsi), %ymm8, %ymm7
vpxor 128(%rsi), %ymm11, %ymm1
vmovdqu %ymm11, 608(%rsi)
vmovdqu %ymm8, 480(%rsi)
vpxor 480(%rdi), %ymm12, %ymm11
vpxor 256(%rdi), %ymm15, %ymm12
vpxor %ymm6, %ymm10, %ymm10
vpxor 448(%rdi), %ymm13, %ymm13
vpsrlq $26, %ymm10, %ymm15
vpsllq $38, %ymm10, %ymm10
vpor %ymm10, %ymm15, %ymm10
vpxor 256(%rsi), %ymm4, %ymm15
vpxor 224(%rsi), %ymm9, %ymm2
vpsrlq $30, %ymm14, %ymm8
vpsllq $34, %ymm14, %ymm14
vpxor 192(%rsi), %ymm5, %ymm0
vpor %ymm14, %ymm8, %ymm14
vpxor 160(%rsi), %ymm7, %ymm5
vpxor 288(%rsi), %ymm1, %ymm1
vpsllq $13, %ymm11, %ymm9
vpsrlq $51, %ymm11, %ymm11
vpsrlq $37, %ymm12, %ymm6
vpor %ymm9, %ymm11, %ymm11
vpsllq $27, %ymm12, %ymm12
vpsrlq $53, %ymm13, %ymm8
vpor %ymm12, %ymm6, %ymm12
vpsllq $11, %ymm13, %ymm13
vpandn %ymm10, %ymm11, %ymm6
vpor %ymm13, %ymm8, %ymm13
vpxor 416(%rsi), %ymm15, %ymm15
vpxor 384(%rsi), %ymm2, %ymm8
vpandn %ymm13, %ymm12, %ymm2
vpandn %ymm11, %ymm13, %ymm7
vpxor %ymm14, %ymm2, %ymm4
vpxor %ymm12, %ymm7, %ymm2
vpxor 352(%rsi), %ymm0, %ymm0
vpxor 320(%rsi), %ymm5, %ymm5
vpxor %ymm13, %ymm6, %ymm13
vpxor 448(%rsi), %ymm1, %ymm1
vpandn %ymm12, %ymm14, %ymm12
vpandn %ymm14, %ymm10, %ymm14
vpxor %ymm10, %ymm12, %ymm12
vpxor %ymm11, %ymm14, %ymm14
vpxor %ymm14, %ymm15, %ymm10
vpxor %ymm13, %ymm8, %ymm15
vpsrlq $63, %ymm10, %ymm8
vpaddq %ymm10, %ymm10, %ymm11
vpsrlq $63, %ymm15, %ymm6
vpaddq %ymm15, %ymm15, %ymm9
vpxor %ymm2, %ymm0, %ymm0
vpxor %ymm4, %ymm5, %ymm7
vpxor %ymm12, %ymm1, %ymm3
vpxor %ymm0, %ymm8, %ymm1
vpsrlq $63, %ymm0, %ymm8
vpxor %ymm11, %ymm1, %ymm11
vpxor %ymm7, %ymm6, %ymm6
vpxor %ymm3, %ymm8, %ymm8
vpaddq %ymm0, %ymm0, %ymm1
vpxor %ymm9, %ymm6, %ymm6
vpxor %ymm1, %ymm8, %ymm0
vpsrlq $63, %ymm3, %ymm1
vpaddq %ymm3, %ymm3, %ymm3
vpxor %ymm15, %ymm1, %ymm15
vpxor 192(%rsi), %ymm6, %ymm1
vpxor 384(%rsi), %ymm11, %ymm9
vpsrlq $63, %ymm7, %ymm5
vpxor %ymm3, %ymm15, %ymm15
vpxor %ymm10, %ymm5, %ymm5
vpaddq %ymm7, %ymm7, %ymm10
vpxor 0(%rsi), %ymm0, %ymm7
vpxor %ymm10, %ymm5, %ymm10
vpxor 576(%rsi), %ymm15, %ymm3
vpxor %ymm12, %ymm10, %ymm12
vpsrlq $22, %ymm12, %ymm5
vpsllq $28, %ymm7, %ymm8
vpsrlq $36, %ymm7, %ymm7
vpor %ymm8, %ymm7, %ymm7
vpshufb 640(%rsi), %ymm1, %ymm1
vpsllq $7, %ymm9, %ymm8
vpsrlq $57, %ymm9, %ymm9
vpor %ymm8, %ymm9, %ymm9
vpsllq $49, %ymm3, %ymm8
vpsrlq $15, %ymm3, %ymm3
vpor %ymm8, %ymm3, %ymm3
vpsllq $42, %ymm12, %ymm12
vpor %ymm12, %ymm5, %ymm12
vpxor 96(%rsi), %ymm15, %ymm5
vpandn %ymm3, %ymm9, %ymm8
vpxor %ymm1, %ymm8, %ymm8
vmovdqu %ymm8, 32(%rdi)
vpandn %ymm12, %ymm3, %ymm8
vpxor %ymm9, %ymm8, %ymm8
vmovdqu %ymm8, 64(%rdi)
vpandn %ymm7, %ymm12, %ymm8
vpxor %ymm3, %ymm8, %ymm3
vmovdqu %ymm3, 96(%rdi)
vpandn %ymm9, %ymm1, %ymm9
vpshufb 672(%rsi), %ymm5, %ymm5
vpandn %ymm1, %ymm7, %ymm1
vmovdqu 32(%rdx), %ymm8
vpxor %ymm7, %ymm9, %ymm9
vpxor %ymm12, %ymm1, %ymm3
vpxor 320(%rsi), %ymm0, %ymm12
vpxor %ymm13, %ymm11, %ymm13
vmovdqu %ymm3, 128(%rdi)
vpxor 512(%rsi), %ymm6, %ymm7
vpxor 288(%rsi), %ymm10, %ymm3
vpxor %ymm8, %ymm9, %ymm9
vpsrlq $39, %ymm13, %ymm8
vmovdqu %ymm9, 0(%rdi)
vpsllq $25, %ymm13, %ymm13
vpor %ymm13, %ymm8, %ymm13
vpsllq $31, %ymm12, %ymm9
vpsrlq $33, %ymm12, %ymm12
vpor %ymm9, %ymm12, %ymm12
vpsllq $48, %ymm3, %ymm8
vpsrlq $16, %ymm3, %ymm9
vpxor 32(%rsi), %ymm6, %ymm3
vpor %ymm8, %ymm9, %ymm8
vpsllq $9, %ymm7, %ymm1
vpsrlq $55, %ymm7, %ymm7
vpor %ymm1, %ymm7, %ymm7
vpxor 608(%rsi), %ymm10, %ymm9
vpandn %ymm12, %ymm8, %ymm1
vpxor %ymm5, %ymm1, %ymm1
vmovdqu %ymm1, 160(%rdi)
vpandn %ymm7, %ymm12, %ymm1
vpxor %ymm8, %ymm1, %ymm1
vmovdqu %ymm1, 192(%rdi)
vpandn %ymm13, %ymm7, %ymm1
vpxor %ymm12, %ymm1, %ymm12
vmovdqu %ymm12, 224(%rdi)
vpandn %ymm8, %ymm5, %ymm12
vpandn %ymm5, %ymm13, %ymm8
vpxor %ymm4, %ymm0, %ymm1
vpxor 224(%rsi), %ymm11, %ymm5
vpxor %ymm13, %ymm12, %ymm13
vpxor %ymm7, %ymm8, %ymm12
vpxor 416(%rsi), %ymm15, %ymm4
vpsrlq $18, %ymm1, %ymm8
vmovdqu %ymm13, 288(%rdi)
vpsllq $46, %ymm1, %ymm13
vpsllq $29, %ymm3, %ymm7
vmovdqu %ymm12, 256(%rdi)
vpor %ymm13, %ymm8, %ymm12
vpsrlq $35, %ymm3, %ymm13
vpsrlq $28, %ymm9, %ymm8
vpor %ymm7, %ymm13, %ymm13
vpsllq $36, %ymm9, %ymm3
vpor %ymm3, %ymm8, %ymm8
vpandn %ymm13, %ymm12, %ymm3
vpxor %ymm8, %ymm3, %ymm9
vpandn %ymm12, %ymm8, %ymm1
vmovdqu %ymm9, 416(%rdi)
vpsrlq $30, %ymm5, %ymm3
vpsllq $34, %ymm5, %ymm7
vpxor 128(%rsi), %ymm10, %ymm9
vpor %ymm7, %ymm3, %ymm5
vpsrlq $11, %ymm4, %ymm3
vpsllq $53, %ymm4, %ymm7
vpor %ymm7, %ymm3, %ymm4
vpxor %ymm14, %ymm15, %ymm14
vpxor 544(%rsi), %ymm11, %ymm7
vpandn %ymm4, %ymm5, %ymm3
vpxor %ymm13, %ymm3, %ymm3
vmovdqu %ymm3, 320(%rdi)
vpandn %ymm8, %ymm4, %ymm3
vpxor %ymm4, %ymm1, %ymm8
vpxor 352(%rsi), %ymm6, %ymm4
vmovdqu %ymm8, 384(%rdi)
vpxor 160(%rsi), %ymm0, %ymm1
vpxor %ymm5, %ymm3, %ymm3
vpandn %ymm5, %ymm13, %ymm13
vpsllq $20, %ymm14, %ymm5
vpxor %ymm12, %ymm13, %ymm12
vpsrlq $44, %ymm14, %ymm13
vmovdqu %ymm3, 352(%rdi)
vpor %ymm5, %ymm13, %ymm14
vpsrlq $9, %ymm9, %ymm13
vpsllq $55, %ymm9, %ymm8
vmovdqu %ymm12, 448(%rdi)
vpor %ymm8, %ymm13, %ymm13
vpsllq $43, %ymm7, %ymm12
vpsrlq $21, %ymm7, %ymm3
vpandn %ymm13, %ymm14, %ymm9
vpor %ymm12, %ymm3, %ymm12
vpxor %ymm12, %ymm9, %ymm7
vpandn %ymm14, %ymm12, %ymm5
vpsllq $38, %ymm4, %ymm3
vpsrlq $26, %ymm4, %ymm8
vpxor 96(%rdi), %ymm7, %ymm4
vmovdqu %ymm7, 576(%rdi)
vpor %ymm3, %ymm8, %ymm9
vpandn %ymm1, %ymm13, %ymm3
vpxor %ymm14, %ymm3, %ymm14
vpandn %ymm12, %ymm9, %ymm12
vpxor %ymm9, %ymm5, %ymm3
vpandn %ymm9, %ymm1, %ymm9
vpxor %ymm1, %ymm12, %ymm12
vpxor %ymm13, %ymm9, %ymm13
vpxor 64(%rdi), %ymm3, %ymm7
vpxor 128(%rdi), %ymm14, %ymm1
vmovdqu %ymm14, 608(%rdi)
vpxor 32(%rdi), %ymm12, %ymm14
vpxor 0(%rdi), %ymm13, %ymm8
vmovdqu %ymm3, 544(%rdi)
vpxor 64(%rsi), %ymm11, %ymm11
vmovdqu %ymm12, 512(%rdi)
vmovdqu %ymm13, 480(%rdi)
vpxor 256(%rsi), %ymm15, %ymm12
vpxor 448(%rsi), %ymm10, %ymm10
vpxor %ymm2, %ymm6, %ymm15
vpxor 480(%rsi), %ymm0, %ymm13
vpsrlq $34, %ymm15, %ymm3
vpsllq $30, %ymm15, %ymm15
vpxor 256(%rdi), %ymm4, %ymm6
vpor %ymm15, %ymm3, %ymm15
vpxor 288(%rdi), %ymm1, %ymm0
vpxor 224(%rdi), %ymm7, %ymm3
vpxor 192(%rdi), %ymm14, %ymm14
vpxor 160(%rdi), %ymm8, %ymm8
vpsllq $26, %ymm11, %ymm7
vpsrlq $38, %ymm11, %ymm11
vpsrlq $45, %ymm12, %ymm9
vpor %ymm7, %ymm11, %ymm11
vpsllq $3, %ymm10, %ymm5
vpsllq $19, %ymm12, %ymm12
vpsrlq $61, %ymm10, %ymm10
vpxor 416(%rdi), %ymm6, %ymm2
vpor %ymm5, %ymm10, %ymm10
vpsllq $5, %ymm13, %ymm5
vpor %ymm12, %ymm9, %ymm12
vpsrlq $59, %ymm13, %ymm13
vpandn %ymm10, %ymm12, %ymm7
vpor %ymm5, %ymm13, %ymm13
vpxor %ymm11, %ymm7, %ymm5
vpxor 448(%rdi), %ymm0, %ymm1
vpxor 384(%rdi), %ymm3, %ymm4
vpandn %ymm15, %ymm13, %ymm7
vpandn %ymm13, %ymm10, %ymm6
vpxor 352(%rdi), %ymm14, %ymm14
vpxor 320(%rdi), %ymm8, %ymm0
vpxor %ymm10, %ymm7, %ymm7
vpxor %ymm12, %ymm6, %ymm6
vpandn %ymm12, %ymm11, %ymm10
vpandn %ymm11, %ymm15, %ymm11
vpxor %ymm15, %ymm10, %ymm9
vpxor %ymm13, %ymm11, %ymm8
vpxor %ymm8, %ymm2, %ymm3
vpxor %ymm7, %ymm4, %ymm2
vpxor %ymm9, %ymm1, %ymm4
vpxor %ymm6, %ymm14, %ymm1
vpxor %ymm5, %ymm0, %ymm0
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kG_20_1
.p2align 4
kG_20_1:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpaddq %ymm4, %ymm4, %ymm12
vpsrlq $63, %ymm3, %ymm11
vpsrlq $63, %ymm4, %ymm10
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm1, %ymm11, %ymm15
vpxor %ymm2, %ymm10, %ymm11
vpsrlq $63, %ymm1, %ymm10
vpsrlq $63, %ymm2, %ymm13
vpxor %ymm4, %ymm10, %ymm10
vpxor %ymm12, %ymm11, %ymm12
vpaddq %ymm2, %ymm2, %ymm11
vpxor %ymm0, %ymm13, %ymm13
vpxor %ymm14, %ymm10, %ymm14
vpxor %ymm11, %ymm13, %ymm11
vpaddq %ymm0, %ymm0, %ymm13
vpsrlq $63, %ymm0, %ymm10
vpxor %ymm3, %ymm10, %ymm2
vpaddq %ymm3, %ymm3, %ymm10
vpxor 0(%rdi), %ymm14, %ymm1
vpxor 192(%rdi), %ymm11, %ymm3
vpxor %ymm10, %ymm15, %ymm10
vpxor %ymm13, %ymm2, %ymm15
vpxor 576(%rdi), %ymm12, %ymm13
vpxor %ymm9, %ymm15, %ymm9
vpxor 384(%rdi), %ymm10, %ymm0
vpsrlq $28, %ymm1, %ymm2
vpsllq $36, %ymm1, %ymm4
vpor %ymm4, %ymm2, %ymm1
vpsrlq $14, %ymm9, %ymm2
vpsllq $16, %ymm3, %ymm4
vpsrlq $48, %ymm3, %ymm3
vpor %ymm4, %ymm3, %ymm3
vpsllq $15, %ymm0, %ymm4
vpsrlq $49, %ymm0, %ymm0
vpor %ymm4, %ymm0, %ymm4
vpsllq $57, %ymm13, %ymm0
vpsrlq $7, %ymm13, %ymm13
vpor %ymm0, %ymm13, %ymm13
vpsllq $50, %ymm9, %ymm9
vpor %ymm9, %ymm2, %ymm0
vpxor 288(%rdi), %ymm15, %ymm9
vpandn %ymm13, %ymm4, %ymm2
vpxor %ymm3, %ymm2, %ymm2
vmovdqu %ymm2, 32(%rsi)
vpandn %ymm0, %ymm13, %ymm2
vpxor %ymm4, %ymm2, %ymm2
vmovdqu %ymm2, 64(%rsi)
vpandn %ymm1, %ymm0, %ymm2
vpxor %ymm13, %ymm2, %ymm13
vmovdqu %ymm13, 96(%rsi)
vpxor %ymm7, %ymm10, %ymm13
vpandn %ymm4, %ymm3, %ymm4
vpshufb 672(%rsi), %ymm9, %ymm9
vpandn %ymm3, %ymm1, %ymm3
vpxor %ymm1, %ymm4, %ymm1
vpxor %ymm0, %ymm3, %ymm4
vpxor 512(%rdi), %ymm11, %ymm3
vpsllq $33, %ymm13, %ymm7
vmovdqu %ymm4, 128(%rsi)
vpsrlq $31, %ymm13, %ymm4
vpxor 320(%rdi), %ymm14, %ymm13
vmovdqu (%rdx), %ymm2
vpor %ymm7, %ymm4, %ymm4
vpxor %ymm2, %ymm1, %ymm2
vpxor 96(%rdi), %ymm12, %ymm0
vpsllq $17, %ymm3, %ymm7
vmovdqu %ymm2, 0(%rsi)
vpsrlq $47, %ymm3, %ymm1
vpsrlq $25, %ymm13, %ymm3
vpor %ymm7, %ymm1, %ymm7
vpsllq $39, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm1
vpor %ymm13, %ymm3, %ymm13
vpxor %ymm7, %ymm1, %ymm3
vpxor 224(%rdi), %ymm10, %ymm2
vmovdqu %ymm3, 256(%rsi)
vpxor 32(%rdi), %ymm11, %ymm1
vpandn %ymm13, %ymm9, %ymm3
vpxor %ymm0, %ymm3, %ymm3
vmovdqu %ymm3, 160(%rsi)
vpandn %ymm7, %ymm13, %ymm3
vpxor %ymm9, %ymm3, %ymm3
vpandn %ymm9, %ymm0, %ymm0
vmovdqu %ymm3, 192(%rsi)
vpandn %ymm4, %ymm7, %ymm3
vpxor %ymm4, %ymm0, %ymm7
vpxor 416(%rdi), %ymm12, %ymm0
vpsrlq $22, %ymm2, %ymm9
vmovdqu %ymm7, 288(%rsi)
vpxor %ymm13, %ymm3, %ymm13
vpsllq $42, %ymm2, %ymm7
vpxor 608(%rdi), %ymm15, %ymm4
vpsrlq $27, %ymm1, %ymm2
vpor %ymm7, %ymm9, %ymm9
vmovdqu %ymm13, 224(%rsi)
vpxor %ymm5, %ymm14, %ymm13
vpsllq $37, %ymm1, %ymm3
vpsrlq $3, %ymm0, %ymm7
vpor %ymm3, %ymm2, %ymm3
vpsllq $61, %ymm0, %ymm5
vpsrlq $20, %ymm4, %ymm1
vpor %ymm5, %ymm7, %ymm0
vpsllq $44, %ymm4, %ymm5
vpsllq $54, %ymm13, %ymm7
vpandn %ymm9, %ymm3, %ymm4
vpor %ymm5, %ymm1, %ymm2
vpsrlq $10, %ymm13, %ymm13
vpxor 128(%rdi), %ymm15, %ymm5
vpor %ymm7, %ymm13, %ymm13
vpxor 160(%rdi), %ymm14, %ymm7
vpandn %ymm0, %ymm9, %ymm1
vpxor %ymm3, %ymm1, %ymm1
vmovdqu %ymm1, 320(%rsi)
vpandn %ymm2, %ymm0, %ymm1
vpxor %ymm9, %ymm1, %ymm1
vmovdqu %ymm1, 352(%rsi)
vpshufb 640(%rsi), %ymm7, %ymm1
vpandn %ymm3, %ymm13, %ymm9
vpxor %ymm13, %ymm4, %ymm7
vpandn %ymm13, %ymm2, %ymm13
vpxor %ymm2, %ymm9, %ymm4
vpxor %ymm0, %ymm13, %ymm13
vpxor 544(%rdi), %ymm10, %ymm2
vmovdqu %ymm7, 448(%rsi)
vpxor 352(%rdi), %ymm11, %ymm9
vmovdqu %ymm4, 416(%rsi)
vpsllq $63, %ymm5, %ymm4
vpsrlq $1, %ymm5, %ymm0
vpor %ymm4, %ymm0, %ymm5
vmovdqu %ymm13, 384(%rsi)
vpxor %ymm8, %ymm12, %ymm13
vpsrlq $13, %ymm2, %ymm7
vpsllq $51, %ymm2, %ymm0
vpor %ymm0, %ymm7, %ymm8
vpsrlq $36, %ymm13, %ymm3
vpsllq $28, %ymm13, %ymm13
vpor %ymm13, %ymm3, %ymm13
vpsllq $46, %ymm9, %ymm4
vpsrlq $18, %ymm9, %ymm7
vpor %ymm4, %ymm7, %ymm7
vpandn %ymm13, %ymm8, %ymm0
vpandn %ymm1, %ymm5, %ymm3
vpandn %ymm5, %ymm13, %ymm4
vpxor %ymm13, %ymm3, %ymm13
vpxor %ymm7, %ymm0, %ymm2
vpxor %ymm8, %ymm4, %ymm0
vpandn %ymm8, %ymm7, %ymm8
vpxor %ymm1, %ymm8, %ymm4
vpandn %ymm7, %ymm1, %ymm3
vpxor 64(%rsi), %ymm2, %ymm9
vmovdqu %ymm2, 544(%rsi)
vpxor 96(%rsi), %ymm0, %ymm8
vpxor %ymm5, %ymm3, %ymm5
vpxor 128(%rsi), %ymm13, %ymm7
vmovdqu %ymm0, 576(%rsi)
vpxor 32(%rsi), %ymm4, %ymm3
vmovdqu %ymm4, 512(%rsi)
vpxor 0(%rsi), %ymm5, %ymm2
vpxor 192(%rsi), %ymm3, %ymm3
vmovdqu %ymm13, 608(%rsi)
vpxor 160(%rsi), %ymm2, %ymm13
vmovdqu %ymm5, 480(%rsi)
vpxor 256(%rdi), %ymm12, %ymm12
vpxor 64(%rdi), %ymm10, %ymm4
vpxor 224(%rsi), %ymm9, %ymm10
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 480(%rdi), %ymm14, %ymm14
vpsrlq $37, %ymm12, %ymm1
vpsllq $27, %ymm12, %ymm12
vpor %ymm12, %ymm1, %ymm12
vpsllq $34, %ymm4, %ymm5
vpsrlq $30, %ymm4, %ymm2
vpxor 256(%rsi), %ymm8, %ymm8
vpor %ymm5, %ymm2, %ymm1
vpsllq $13, %ymm14, %ymm2
vpxor 288(%rsi), %ymm7, %ymm0
vpsrlq $51, %ymm14, %ymm14
vpxor 416(%rsi), %ymm8, %ymm9
vpxor 384(%rsi), %ymm10, %ymm10
vpsrlq $53, %ymm15, %ymm4
vpsllq $11, %ymm15, %ymm15
vpor %ymm15, %ymm4, %ymm15
vpxor 352(%rsi), %ymm3, %ymm4
vpxor 320(%rsi), %ymm13, %ymm13
vpxor %ymm6, %ymm11, %ymm11
vpsllq $38, %ymm11, %ymm8
vpor %ymm2, %ymm14, %ymm14
vpsrlq $26, %ymm11, %ymm11
vpxor 448(%rsi), %ymm0, %ymm0
vpandn %ymm14, %ymm15, %ymm3
vpor %ymm8, %ymm11, %ymm11
vpandn %ymm15, %ymm12, %ymm5
vpandn %ymm12, %ymm1, %ymm2
vpxor %ymm12, %ymm3, %ymm12
vpxor %ymm11, %ymm2, %ymm7
vpxor %ymm1, %ymm5, %ymm6
vpandn %ymm1, %ymm11, %ymm5
vpandn %ymm11, %ymm14, %ymm11
vpxor %ymm14, %ymm5, %ymm14
vpxor %ymm12, %ymm4, %ymm5
vpxor %ymm6, %ymm13, %ymm13
vpxor %ymm15, %ymm11, %ymm15
vpxor %ymm14, %ymm9, %ymm11
vpxor %ymm7, %ymm0, %ymm8
vpaddq %ymm5, %ymm5, %ymm1
vpxor %ymm15, %ymm10, %ymm10
vpsrlq $63, %ymm11, %ymm3
vpsrlq $63, %ymm5, %ymm0
vpaddq %ymm11, %ymm11, %ymm4
vpxor %ymm5, %ymm3, %ymm2
vpxor %ymm8, %ymm0, %ymm5
vpsrlq $63, %ymm10, %ymm0
vpaddq %ymm10, %ymm10, %ymm9
vpxor %ymm4, %ymm2, %ymm2
vpxor %ymm1, %ymm5, %ymm5
vpxor %ymm13, %ymm0, %ymm4
vpsrlq $63, %ymm8, %ymm0
vpxor %ymm10, %ymm0, %ymm10
vpxor %ymm9, %ymm4, %ymm3
vpaddq %ymm8, %ymm8, %ymm1
vpxor 384(%rsi), %ymm2, %ymm9
vpxor %ymm1, %ymm10, %ymm10
vpsrlq $63, %ymm13, %ymm4
vpaddq %ymm13, %ymm13, %ymm13
vpxor 192(%rsi), %ymm3, %ymm8
vpxor %ymm11, %ymm4, %ymm11
vpxor 576(%rsi), %ymm10, %ymm4
vpxor 0(%rsi), %ymm5, %ymm1
vpxor %ymm13, %ymm11, %ymm13
vpshufb 640(%rsi), %ymm8, %ymm0
vpsrlq $57, %ymm9, %ymm11
vpsllq $28, %ymm1, %ymm8
vpsrlq $36, %ymm1, %ymm1
vpor %ymm8, %ymm1, %ymm1
vpsllq $7, %ymm9, %ymm9
vpor %ymm9, %ymm11, %ymm11
vpxor %ymm7, %ymm13, %ymm8
vpsrlq $15, %ymm4, %ymm9
vpsllq $49, %ymm4, %ymm7
vpor %ymm7, %ymm9, %ymm4
vpandn %ymm0, %ymm1, %ymm9
vpsllq $42, %ymm8, %ymm7
vpsrlq $22, %ymm8, %ymm8
vpor %ymm7, %ymm8, %ymm7
vpandn %ymm4, %ymm11, %ymm8
vpxor %ymm0, %ymm8, %ymm8
vmovdqu %ymm8, 32(%rdi)
vpandn %ymm7, %ymm4, %ymm8
vpxor %ymm11, %ymm8, %ymm8
vpandn %ymm11, %ymm0, %ymm11
vmovdqu %ymm8, 64(%rdi)
vpxor %ymm7, %ymm9, %ymm0
vpandn %ymm1, %ymm7, %ymm7
vpxor %ymm1, %ymm11, %ymm11
vpxor 320(%rsi), %ymm5, %ymm9
vmovdqu %ymm0, 128(%rdi)
vpxor %ymm4, %ymm7, %ymm0
vpxor 288(%rsi), %ymm13, %ymm4
vpxor 512(%rsi), %ymm3, %ymm8
vmovdqu %ymm0, 96(%rdi)
vpxor %ymm15, %ymm2, %ymm15
vpxor 96(%rsi), %ymm10, %ymm1
vpsrlq $33, %ymm9, %ymm0
vmovdqu 32(%rdx), %ymm7
vpxor %ymm7, %ymm11, %ymm11
vmovdqu %ymm11, 0(%rdi)
vpshufb 672(%rsi), %ymm1, %ymm11
vpsllq $31, %ymm9, %ymm1
vpsrlq $39, %ymm15, %ymm9
vpor %ymm1, %ymm0, %ymm1
vpsllq $25, %ymm15, %ymm15
vpsllq $48, %ymm4, %ymm7
vpor %ymm15, %ymm9, %ymm15
vpsrlq $16, %ymm4, %ymm4
vpsllq $9, %ymm8, %ymm9
vpor %ymm7, %ymm4, %ymm0
vpsrlq $55, %ymm8, %ymm4
vpandn %ymm11, %ymm15, %ymm7
vpor %ymm9, %ymm4, %ymm4
vpxor 32(%rsi), %ymm3, %ymm8
vpandn %ymm1, %ymm0, %ymm9
vpxor %ymm11, %ymm9, %ymm9
vmovdqu %ymm9, 160(%rdi)
vpandn %ymm4, %ymm1, %ymm9
vpxor %ymm0, %ymm9, %ymm9
vpandn %ymm0, %ymm11, %ymm11
vmovdqu %ymm9, 192(%rdi)
vpxor %ymm4, %ymm7, %ymm0
vpandn %ymm15, %ymm4, %ymm4
vpxor %ymm15, %ymm11, %ymm11
vpxor 224(%rsi), %ymm2, %ymm15
vpxor %ymm1, %ymm4, %ymm7
vmovdqu %ymm0, 256(%rdi)
vpxor 608(%rsi), %ymm13, %ymm4
vpxor 416(%rsi), %ymm10, %ymm1
vpsllq $29, %ymm8, %ymm0
vmovdqu %ymm7, 224(%rdi)
vpxor %ymm6, %ymm5, %ymm9
vpsrlq $35, %ymm8, %ymm8
vpsllq $34, %ymm15, %ymm7
vpor %ymm0, %ymm8, %ymm0
vmovdqu %ymm11, 288(%rdi)
vpsrlq $30, %ymm15, %ymm11
vpsrlq $11, %ymm1, %ymm15
vpor %ymm7, %ymm11, %ymm11
vpsllq $53, %ymm1, %ymm7
vpsllq $46, %ymm9, %ymm1
vpor %ymm7, %ymm15, %ymm15
vpsrlq $18, %ymm9, %ymm9
vpsllq $36, %ymm4, %ymm6
vpandn %ymm11, %ymm0, %ymm7
vpor %ymm1, %ymm9, %ymm8
vpsrlq $28, %ymm4, %ymm4
vpandn %ymm15, %ymm11, %ymm1
vpor %ymm6, %ymm4, %ymm9
vpxor %ymm0, %ymm1, %ymm1
vpandn %ymm0, %ymm8, %ymm4
vpxor %ymm8, %ymm7, %ymm6
vmovdqu %ymm6, 448(%rdi)
vpandn %ymm8, %ymm9, %ymm7
vpxor %ymm9, %ymm4, %ymm6
vpandn %ymm9, %ymm15, %ymm8
vpxor 128(%rsi), %ymm13, %ymm4
vpxor %ymm11, %ymm8, %ymm11
vpxor %ymm15, %ymm7, %ymm15
vmovdqu %ymm6, 416(%rdi)
vpxor 352(%rsi), %ymm3, %ymm0
vpxor 160(%rsi), %ymm5, %ymm7
vmovdqu %ymm15, 384(%rdi)
vpsllq $55, %ymm4, %ymm15
vpsrlq $9, %ymm4, %ymm6
vpor %ymm15, %ymm6, %ymm15
vmovdqu %ymm1, 320(%rdi)
vpsllq $38, %ymm0, %ymm6
vpxor 544(%rsi), %ymm2, %ymm9
vpsrlq $26, %ymm0, %ymm4
vpor %ymm6, %ymm4, %ymm4
vmovdqu %ymm11, 352(%rdi)
vpxor %ymm14, %ymm10, %ymm14
vpandn %ymm7, %ymm15, %ymm11
vpsllq $20, %ymm14, %ymm6
vpsrlq $44, %ymm14, %ymm14
vpandn %ymm4, %ymm7, %ymm1
vpor %ymm6, %ymm14, %ymm14
vpxor %ymm15, %ymm1, %ymm8
vpsrlq $21, %ymm9, %ymm0
vpsllq $43, %ymm9, %ymm6
vpor %ymm6, %ymm0, %ymm1
vpandn %ymm15, %ymm14, %ymm15
vpxor %ymm14, %ymm11, %ymm11
vpxor 0(%rdi), %ymm8, %ymm0
vmovdqu %ymm8, 480(%rdi)
vpandn %ymm14, %ymm1, %ymm14
vpxor %ymm1, %ymm15, %ymm9
vpandn %ymm1, %ymm4, %ymm15
vpxor 128(%rdi), %ymm11, %ymm6
vmovdqu %ymm11, 608(%rdi)
vpxor %ymm4, %ymm14, %ymm11
vpxor %ymm7, %ymm15, %ymm15
vpxor 96(%rdi), %ymm9, %ymm14
vpxor 160(%rdi), %ymm0, %ymm8
vmovdqu %ymm9, 576(%rdi)
vpxor 32(%rdi), %ymm15, %ymm4
vpxor 288(%rdi), %ymm6, %ymm7
vmovdqu %ymm15, 512(%rdi)
vpxor 64(%rdi), %ymm11, %ymm15
vpxor 256(%rdi), %ymm14, %ymm14
vmovdqu %ymm11, 544(%rdi)
vpxor 64(%rsi), %ymm2, %ymm11
vpxor 448(%rsi), %ymm13, %ymm13
vpxor 256(%rsi), %ymm10, %ymm10
vpxor 224(%rdi), %ymm15, %ymm15
vpxor 192(%rdi), %ymm4, %ymm1
vpxor 480(%rsi), %ymm5, %ymm4
vpsllq $3, %ymm13, %ymm6
vpsrlq $61, %ymm13, %ymm13
vpor %ymm6, %ymm13, %ymm13
vpsrlq $45, %ymm10, %ymm5
vpsllq $19, %ymm10, %ymm10
vpxor 384(%rdi), %ymm15, %ymm15
vpor %ymm10, %ymm5, %ymm10
vpsrlq $38, %ymm11, %ymm9
vpsllq $26, %ymm11, %ymm11
vpxor 448(%rdi), %ymm7, %ymm2
vpor %ymm11, %ymm9, %ymm11
vpsrlq $59, %ymm4, %ymm9
vpsllq $5, %ymm4, %ymm0
vpxor 352(%rdi), %ymm1, %ymm4
vpxor 320(%rdi), %ymm8, %ymm1
vpxor %ymm12, %ymm3, %ymm12
vpor %ymm0, %ymm9, %ymm0
vpxor 416(%rdi), %ymm14, %ymm14
vpsllq $30, %ymm12, %ymm8
vpandn %ymm0, %ymm13, %ymm3
vpsrlq $34, %ymm12, %ymm12
vpandn %ymm10, %ymm11, %ymm7
vpor %ymm8, %ymm12, %ymm12
vpxor %ymm10, %ymm3, %ymm6
vpandn %ymm13, %ymm10, %ymm10
vpxor %ymm12, %ymm7, %ymm9
vpxor %ymm11, %ymm10, %ymm5
vpandn %ymm11, %ymm12, %ymm10
vpandn %ymm12, %ymm0, %ymm12
vpxor %ymm0, %ymm10, %ymm8
vpxor %ymm5, %ymm1, %ymm0
vpxor %ymm13, %ymm12, %ymm7
vpxor %ymm6, %ymm4, %ymm1
vpxor %ymm9, %ymm2, %ymm4
vpxor %ymm8, %ymm14, %ymm3
vpxor %ymm7, %ymm15, %ymm2
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kG_30_1
.p2align 4
kG_30_1:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpaddq %ymm1, %ymm1, %ymm12
vpsrlq $63, %ymm1, %ymm14
vpsrlq $63, %ymm2, %ymm10
vpaddq %ymm4, %ymm4, %ymm13
vpxor %ymm0, %ymm10, %ymm15
vpxor %ymm4, %ymm14, %ymm14
vpsrlq $63, %ymm4, %ymm11
vpsrlq $63, %ymm0, %ymm10
vpxor %ymm12, %ymm14, %ymm12
vpxor %ymm2, %ymm11, %ymm14
vpaddq %ymm2, %ymm2, %ymm11
vpxor %ymm3, %ymm10, %ymm10
vpxor %ymm11, %ymm15, %ymm15
vpxor %ymm13, %ymm14, %ymm11
vpsrlq $63, %ymm3, %ymm13
vpaddq %ymm0, %ymm0, %ymm14
vpxor %ymm1, %ymm13, %ymm13
vpxor %ymm14, %ymm10, %ymm10
vpaddq %ymm3, %ymm3, %ymm14
vpxor 0(%rdi), %ymm12, %ymm4
vpxor %ymm14, %ymm13, %ymm14
vpxor 576(%rdi), %ymm11, %ymm13
vpxor %ymm9, %ymm10, %ymm2
vpxor 192(%rdi), %ymm15, %ymm1
vpxor 384(%rdi), %ymm14, %ymm0
vpsllq $36, %ymm4, %ymm3
vpsrlq $28, %ymm4, %ymm4
vpor %ymm3, %ymm4, %ymm4
vpsllq $57, %ymm13, %ymm9
vpsllq $16, %ymm1, %ymm3
vpsrlq $48, %ymm1, %ymm1
vpor %ymm3, %ymm1, %ymm3
vpsllq $15, %ymm0, %ymm1
vpsrlq $49, %ymm0, %ymm0
vpor %ymm1, %ymm0, %ymm1
vpsrlq $7, %ymm13, %ymm13
vpor %ymm9, %ymm13, %ymm13
vpsllq $50, %ymm2, %ymm9
vpsrlq $14, %ymm2, %ymm0
vpor %ymm9, %ymm0, %ymm0
vpxor %ymm7, %ymm14, %ymm7
vpxor 288(%rdi), %ymm10, %ymm9
vpandn %ymm13, %ymm1, %ymm2
vpxor %ymm3, %ymm2, %ymm2
vmovdqu %ymm2, 32(%rsi)
vpandn %ymm0, %ymm13, %ymm2
vpxor %ymm1, %ymm2, %ymm2
vmovdqu %ymm2, 64(%rsi)
vpandn %ymm4, %ymm0, %ymm2
vpxor %ymm13, %ymm2, %ymm13
vmovdqu %ymm13, 96(%rsi)
vpandn %ymm1, %ymm3, %ymm13
vpandn %ymm3, %ymm4, %ymm3
vpshufb 672(%rsi), %ymm9, %ymm1
vpxor 320(%rdi), %ymm12, %ymm2
vpxor %ymm4, %ymm13, %ymm13
vpxor %ymm0, %ymm3, %ymm9
vpxor 512(%rdi), %ymm15, %ymm0
vpsrlq $31, %ymm7, %ymm3
vmovdqu %ymm9, 128(%rsi)
vpsllq $33, %ymm7, %ymm7
vpsllq $39, %ymm2, %ymm4
vmovdqu (%rdx), %ymm9
vpor %ymm7, %ymm3, %ymm3
vpxor %ymm9, %ymm13, %ymm13
vpsrlq $25, %ymm2, %ymm7
vpxor 96(%rdi), %ymm11, %ymm9
vpor %ymm4, %ymm7, %ymm2
vmovdqu %ymm13, 0(%rsi)
vpsllq $17, %ymm0, %ymm13
vpsrlq $47, %ymm0, %ymm0
vpxor 224(%rdi), %ymm14, %ymm4
vpor %ymm13, %ymm0, %ymm13
vpxor 608(%rdi), %ymm10, %ymm0
vpandn %ymm2, %ymm1, %ymm7
vpxor %ymm9, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rsi)
vpandn %ymm13, %ymm2, %ymm7
vpxor %ymm1, %ymm7, %ymm7
vmovdqu %ymm7, 192(%rsi)
vpandn %ymm3, %ymm13, %ymm7
vpxor %ymm2, %ymm7, %ymm7
vmovdqu %ymm7, 224(%rsi)
vpxor %ymm5, %ymm12, %ymm5
vpandn %ymm1, %ymm9, %ymm2
vpandn %ymm9, %ymm3, %ymm9
vpxor 32(%rdi), %ymm15, %ymm1
vpxor %ymm13, %ymm9, %ymm13
vpxor %ymm3, %ymm2, %ymm2
vpsllq $54, %ymm5, %ymm3
vpsrlq $10, %ymm5, %ymm9
vmovdqu %ymm2, 288(%rsi)
vpor %ymm3, %ymm9, %ymm9
vpsrlq $20, %ymm0, %ymm2
vpsllq $44, %ymm0, %ymm0
vpxor 416(%rdi), %ymm11, %ymm7
vpor %ymm0, %ymm2, %ymm3
vmovdqu %ymm13, 256(%rsi)
vpsllq $42, %ymm4, %ymm13
vpsrlq $22, %ymm4, %ymm0
vpor %ymm13, %ymm0, %ymm13
vpsrlq $27, %ymm1, %ymm4
vpsllq $37, %ymm1, %ymm1
vpandn %ymm9, %ymm3, %ymm2
vpor %ymm1, %ymm4, %ymm1
vpxor 128(%rdi), %ymm10, %ymm5
vpsrlq $3, %ymm7, %ymm4
vpsllq $61, %ymm7, %ymm7
vpor %ymm7, %ymm4, %ymm4
vpxor %ymm8, %ymm11, %ymm7
vpxor 544(%rdi), %ymm14, %ymm0
vpandn %ymm4, %ymm13, %ymm8
vpxor %ymm1, %ymm8, %ymm8
vmovdqu %ymm8, 320(%rsi)
vpandn %ymm3, %ymm4, %ymm8
vpxor %ymm4, %ymm2, %ymm4
vmovdqu %ymm4, 384(%rsi)
vpxor %ymm13, %ymm8, %ymm4
vpandn %ymm13, %ymm1, %ymm13
vpandn %ymm1, %ymm9, %ymm1
vpxor 160(%rdi), %ymm12, %ymm8
vpxor %ymm3, %ymm1, %ymm2
vmovdqu %ymm4, 352(%rsi)
vpxor %ymm9, %ymm13, %ymm13
vpxor 352(%rdi), %ymm15, %ymm3
vpsrlq $13, %ymm0, %ymm4
vmovdqu %ymm2, 416(%rsi)
vpsllq $51, %ymm0, %ymm1
vpshufb 640(%rsi), %ymm8, %ymm2
vpsllq $63, %ymm5, %ymm8
vpor %ymm1, %ymm4, %ymm1
vmovdqu %ymm13, 448(%rsi)
vpsrlq $1, %ymm5, %ymm13
vpsrlq $36, %ymm7, %ymm4
vpor %ymm8, %ymm13, %ymm13
vpsllq $28, %ymm7, %ymm8
vpsllq $46, %ymm3, %ymm0
vpor %ymm8, %ymm4, %ymm8
vpsrlq $18, %ymm3, %ymm9
vpandn %ymm2, %ymm13, %ymm7
vpor %ymm0, %ymm9, %ymm4
vpandn %ymm13, %ymm8, %ymm5
vpxor %ymm8, %ymm7, %ymm3
vpandn %ymm8, %ymm1, %ymm7
vpxor %ymm1, %ymm5, %ymm0
vpxor %ymm4, %ymm7, %ymm7
vpandn %ymm1, %ymm4, %ymm1
vpandn %ymm4, %ymm2, %ymm8
vmovdqu %ymm3, 608(%rsi)
vpxor %ymm13, %ymm8, %ymm13
vpxor %ymm2, %ymm1, %ymm4
vpxor 96(%rsi), %ymm0, %ymm8
vpxor 64(%rdi), %ymm14, %ymm14
vmovdqu %ymm0, 576(%rsi)
vpxor 64(%rsi), %ymm7, %ymm9
vpxor 128(%rsi), %ymm3, %ymm0
vmovdqu %ymm7, 544(%rsi)
vpxor 32(%rsi), %ymm4, %ymm7
vpxor 0(%rsi), %ymm13, %ymm3
vmovdqu %ymm4, 512(%rsi)
vpsllq $34, %ymm14, %ymm2
vpxor 256(%rsi), %ymm8, %ymm8
vpxor 224(%rsi), %ymm9, %ymm4
vmovdqu %ymm13, 480(%rsi)
vpxor %ymm6, %ymm15, %ymm15
vpsrlq $30, %ymm14, %ymm13
vpxor 480(%rdi), %ymm12, %ymm12
vpxor 448(%rdi), %ymm10, %ymm14
vpsrlq $26, %ymm15, %ymm10
vpor %ymm2, %ymm13, %ymm13
vpxor 256(%rdi), %ymm11, %ymm11
vpsllq $38, %ymm15, %ymm15
vpxor 288(%rsi), %ymm0, %ymm0
vpsrlq $51, %ymm12, %ymm6
vpor %ymm15, %ymm10, %ymm15
vpsllq $13, %ymm12, %ymm12
vpxor 160(%rsi), %ymm3, %ymm10
vpsllq $11, %ymm14, %ymm5
vpor %ymm12, %ymm6, %ymm12
vpsllq $27, %ymm11, %ymm2
vpxor 384(%rsi), %ymm4, %ymm9
vpxor 192(%rsi), %ymm7, %ymm4
vpsrlq $53, %ymm14, %ymm14
vpsrlq $37, %ymm11, %ymm11
vpxor 416(%rsi), %ymm8, %ymm1
vpor %ymm5, %ymm14, %ymm14
vpandn %ymm15, %ymm12, %ymm8
vpor %ymm2, %ymm11, %ymm11
vpxor 448(%rsi), %ymm0, %ymm7
vpandn %ymm12, %ymm14, %ymm3
vpxor 352(%rsi), %ymm4, %ymm0
vpxor 320(%rsi), %ymm10, %ymm10
vpxor %ymm14, %ymm8, %ymm4
vpandn %ymm14, %ymm11, %ymm14
vpxor %ymm11, %ymm3, %ymm6
vpxor %ymm4, %ymm9, %ymm9
vpandn %ymm11, %ymm13, %ymm11
vpxor %ymm15, %ymm11, %ymm11
vpandn %ymm13, %ymm15, %ymm15
vpxor %ymm13, %ymm14, %ymm14
vpxor %ymm6, %ymm0, %ymm13
vpxor %ymm12, %ymm15, %ymm12
vpxor %ymm11, %ymm7, %ymm15
vpsrlq $63, %ymm9, %ymm5
vpxor %ymm14, %ymm10, %ymm10
vpxor %ymm12, %ymm1, %ymm8
vpxor %ymm10, %ymm5, %ymm1
vpaddq %ymm9, %ymm9, %ymm5
vpaddq %ymm10, %ymm10, %ymm0
vpxor %ymm5, %ymm1, %ymm1
vpsrlq $63, %ymm10, %ymm10
vpsrlq $63, %ymm15, %ymm2
vpaddq %ymm13, %ymm13, %ymm3
vpxor %ymm9, %ymm2, %ymm9
vpxor %ymm8, %ymm10, %ymm10
vpsrlq $63, %ymm8, %ymm2
vpaddq %ymm8, %ymm8, %ymm7
vpxor %ymm0, %ymm10, %ymm10
vpxor %ymm13, %ymm2, %ymm8
vpsrlq $63, %ymm13, %ymm13
vpaddq %ymm15, %ymm15, %ymm5
vpxor %ymm7, %ymm8, %ymm2
vpxor %ymm15, %ymm13, %ymm13
vpxor %ymm5, %ymm9, %ymm15
vpxor 192(%rsi), %ymm1, %ymm8
vpxor %ymm3, %ymm13, %ymm13
vpxor 384(%rsi), %ymm2, %ymm0
vpxor %ymm11, %ymm10, %ymm11
vpxor 576(%rsi), %ymm15, %ymm5
vpshufb 640(%rsi), %ymm8, %ymm3
vpxor 0(%rsi), %ymm13, %ymm8
vpsrlq $22, %ymm11, %ymm7
vpsllq $28, %ymm8, %ymm9
vpsrlq $36, %ymm8, %ymm8
vpor %ymm9, %ymm8, %ymm9
vpsllq $7, %ymm0, %ymm8
vpsrlq $57, %ymm0, %ymm0
vpor %ymm8, %ymm0, %ymm8
vpsllq $49, %ymm5, %ymm0
vpsrlq $15, %ymm5, %ymm5
vpor %ymm0, %ymm5, %ymm5
vpsllq $42, %ymm11, %ymm11
vpor %ymm11, %ymm7, %ymm11
vpxor 512(%rsi), %ymm1, %ymm7
vpandn %ymm5, %ymm8, %ymm0
vpxor %ymm3, %ymm0, %ymm0
vmovdqu %ymm0, 32(%rdi)
vpandn %ymm11, %ymm5, %ymm0
vpxor %ymm8, %ymm0, %ymm0
vmovdqu %ymm0, 64(%rdi)
vpandn %ymm9, %ymm11, %ymm0
vpxor %ymm5, %ymm0, %ymm5
vmovdqu %ymm5, 96(%rdi)
vpandn %ymm8, %ymm3, %ymm8
vpxor %ymm4, %ymm2, %ymm5
vpandn %ymm3, %ymm9, %ymm3
vpxor 96(%rsi), %ymm15, %ymm0
vpxor %ymm11, %ymm3, %ymm11
vpxor %ymm9, %ymm8, %ymm4
vpxor 320(%rsi), %ymm13, %ymm8
vpxor 288(%rsi), %ymm10, %ymm9
vmovdqu %ymm11, 128(%rdi)
vpshufb 672(%rsi), %ymm0, %ymm11
vpsrlq $55, %ymm7, %ymm0
vmovdqu 32(%rdx), %ymm3
vpxor %ymm3, %ymm4, %ymm3
vmovdqu %ymm3, 0(%rdi)
vpsllq $9, %ymm7, %ymm4
vpsllq $31, %ymm8, %ymm7
vpor %ymm4, %ymm0, %ymm0
vpsrlq $33, %ymm8, %ymm3
vpsllq $48, %ymm9, %ymm8
vpor %ymm7, %ymm3, %ymm3
vpsrlq $16, %ymm9, %ymm7
vpsllq $25, %ymm5, %ymm9
vpor %ymm8, %ymm7, %ymm8
vpsrlq $39, %ymm5, %ymm5
vpxor 32(%rsi), %ymm1, %ymm7
vpor %ymm9, %ymm5, %ymm5
vpxor 608(%rsi), %ymm10, %ymm9
vpandn %ymm3, %ymm8, %ymm4
vpxor %ymm11, %ymm4, %ymm4
vmovdqu %ymm4, 160(%rdi)
vpandn %ymm0, %ymm3, %ymm4
vpxor %ymm8, %ymm4, %ymm4
vmovdqu %ymm4, 192(%rdi)
vpandn %ymm5, %ymm0, %ymm4
vpxor %ymm3, %ymm4, %ymm3
vmovdqu %ymm3, 224(%rdi)
vpandn %ymm8, %ymm11, %ymm4
vpandn %ymm11, %ymm5, %ymm11
vpxor %ymm14, %ymm13, %ymm14
vpxor 416(%rsi), %ymm15, %ymm3
vpxor %ymm5, %ymm4, %ymm4
vpxor %ymm0, %ymm11, %ymm11
vpxor 224(%rsi), %ymm2, %ymm5
vpsllq $46, %ymm14, %ymm8
vmovdqu %ymm4, 288(%rdi)
vpsrlq $18, %ymm14, %ymm14
vpsllq $36, %ymm9, %ymm4
vpor %ymm8, %ymm14, %ymm14
vmovdqu %ymm11, 256(%rdi)
vpsrlq $28, %ymm9, %ymm11
vpsrlq $11, %ymm3, %ymm8
vpor %ymm4, %ymm11, %ymm11
vpsllq $53, %ymm3, %ymm4
vpsllq $34, %ymm5, %ymm3
vpor %ymm4, %ymm8, %ymm0
vpsrlq $30, %ymm5, %ymm5
vpsrlq $35, %ymm7, %ymm8
vpandn %ymm14, %ymm11, %ymm9
vpor %ymm3, %ymm5, %ymm3
vpsllq $29, %ymm7, %ymm7
vpxor %ymm0, %ymm9, %ymm9
vpandn %ymm11, %ymm0, %ymm4
vpor %ymm7, %ymm8, %ymm7
vmovdqu %ymm9, 384(%rdi)
vpxor %ymm12, %ymm15, %ymm12
vpandn %ymm0, %ymm3, %ymm9
vpxor %ymm3, %ymm4, %ymm8
vmovdqu %ymm8, 352(%rdi)
vpxor 352(%rsi), %ymm1, %ymm0
vpxor %ymm7, %ymm9, %ymm4
vpandn %ymm3, %ymm7, %ymm3
vpandn %ymm7, %ymm14, %ymm7
vpxor %ymm14, %ymm3, %ymm14
vpxor 128(%rsi), %ymm10, %ymm8
vpxor %ymm11, %ymm7, %ymm11
vmovdqu %ymm4, 320(%rdi)
vpsllq $20, %ymm12, %ymm9
vmovdqu %ymm14, 448(%rdi)
vpxor 544(%rsi), %ymm2, %ymm14
vpsrlq $44, %ymm12, %ymm12
vpsllq $38, %ymm0, %ymm5
vpxor 160(%rsi), %ymm13, %ymm3
vpor %ymm9, %ymm12, %ymm12
vmovdqu %ymm11, 416(%rdi)
vpsrlq $26, %ymm0, %ymm11
vpsllq $55, %ymm8, %ymm4
vpor %ymm5, %ymm11, %ymm11
vpsrlq $9, %ymm8, %ymm8
vpsllq $43, %ymm14, %ymm7
vpor %ymm4, %ymm8, %ymm0
vpsrlq $21, %ymm14, %ymm14
vpandn %ymm11, %ymm3, %ymm8
vpor %ymm7, %ymm14, %ymm14
vpandn %ymm0, %ymm12, %ymm7
vpxor %ymm0, %ymm8, %ymm8
vpandn %ymm3, %ymm0, %ymm4
vpxor %ymm12, %ymm4, %ymm5
vpandn %ymm12, %ymm14, %ymm12
vpxor %ymm14, %ymm7, %ymm7
vpandn %ymm14, %ymm11, %ymm14
vmovdqu %ymm8, 480(%rdi)
vpxor %ymm11, %ymm12, %ymm12
vpxor %ymm3, %ymm14, %ymm11
vpxor 64(%rsi), %ymm2, %ymm14
vpxor 256(%rsi), %ymm15, %ymm15
vmovdqu %ymm5, 608(%rdi)
vpxor 0(%rdi), %ymm8, %ymm3
vpxor 128(%rdi), %ymm5, %ymm4
vmovdqu %ymm12, 544(%rdi)
vpxor 64(%rdi), %ymm12, %ymm12
vpxor 32(%rdi), %ymm11, %ymm9
vmovdqu %ymm11, 512(%rdi)
vpsrlq $45, %ymm15, %ymm11
vpsllq $19, %ymm15, %ymm15
vpxor 448(%rsi), %ymm10, %ymm10
vpor %ymm15, %ymm11, %ymm15
vpxor 96(%rdi), %ymm7, %ymm11
vmovdqu %ymm7, 576(%rdi)
vpxor %ymm6, %ymm1, %ymm8
vpxor 224(%rdi), %ymm12, %ymm12
vpxor 480(%rsi), %ymm13, %ymm13
vpsllq $26, %ymm14, %ymm5
vpsllq $30, %ymm8, %ymm2
vpxor 288(%rdi), %ymm4, %ymm6
vpxor 256(%rdi), %ymm11, %ymm11
vpsrlq $34, %ymm8, %ymm1
vpsrlq $38, %ymm14, %ymm14
vpor %ymm5, %ymm14, %ymm14
vpsrlq $61, %ymm10, %ymm7
vpor %ymm2, %ymm1, %ymm8
vpxor 160(%rdi), %ymm3, %ymm3
vpsllq $5, %ymm13, %ymm4
vpsllq $3, %ymm10, %ymm10
vpxor 192(%rdi), %ymm9, %ymm1
vpxor 416(%rdi), %ymm11, %ymm2
vpor %ymm10, %ymm7, %ymm11
vpxor 448(%rdi), %ymm6, %ymm10
vpsrlq $59, %ymm13, %ymm13
vpxor 384(%rdi), %ymm12, %ymm12
vpandn %ymm11, %ymm15, %ymm5
vpor %ymm4, %ymm13, %ymm13
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 320(%rdi), %ymm3, %ymm0
vpandn %ymm8, %ymm13, %ymm4
vpxor %ymm14, %ymm5, %ymm5
vpandn %ymm15, %ymm14, %ymm9
vpandn %ymm14, %ymm8, %ymm14
vpxor %ymm8, %ymm9, %ymm9
vpxor %ymm11, %ymm4, %ymm7
vpandn %ymm13, %ymm11, %ymm11
vpxor %ymm13, %ymm14, %ymm8
vpxor %ymm15, %ymm11, %ymm6
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm8, %ymm2, %ymm3
vpxor %ymm7, %ymm12, %ymm2
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm9, %ymm10, %ymm4
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kG_45_1
.p2align 4
kG_45_1:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm4, %ymm12
vpsrlq $63, %ymm3, %ymm14
vpaddq %ymm1, %ymm1, %ymm11
vpaddq %ymm2, %ymm2, %ymm10
vpxor %ymm1, %ymm14, %ymm14
vpsrlq $63, %ymm1, %ymm13
vpxor %ymm2, %ymm12, %ymm12
vpsrlq $63, %ymm2, %ymm15
vpxor %ymm4, %ymm13, %ymm13
vpxor %ymm0, %ymm15, %ymm15
vpaddq %ymm4, %ymm4, %ymm2
vpsrlq $63, %ymm0, %ymm1
vpxor %ymm2, %ymm12, %ymm12
vpxor %ymm10, %ymm15, %ymm15
vpxor %ymm11, %ymm13, %ymm13
vpaddq %ymm0, %ymm0, %ymm11
vpxor %ymm3, %ymm1, %ymm10
vpaddq %ymm3, %ymm3, %ymm1
vpxor 192(%rdi), %ymm15, %ymm4
vpxor 0(%rdi), %ymm13, %ymm0
vpxor %ymm1, %ymm14, %ymm14
vpxor %ymm11, %ymm10, %ymm10
vpxor 576(%rdi), %ymm12, %ymm11
vpxor 512(%rdi), %ymm15, %ymm1
vpxor %ymm9, %ymm10, %ymm9
vpxor 384(%rdi), %ymm14, %ymm2
vpsllq $36, %ymm0, %ymm3
vpsrlq $28, %ymm0, %ymm0
vpor %ymm3, %ymm0, %ymm0
vpsllq $16, %ymm4, %ymm3
vpsrlq $48, %ymm4, %ymm4
vpor %ymm3, %ymm4, %ymm4
vpsllq $15, %ymm2, %ymm3
vpsrlq $49, %ymm2, %ymm2
vpor %ymm3, %ymm2, %ymm2
vpsllq $57, %ymm11, %ymm3
vpsrlq $7, %ymm11, %ymm11
vpor %ymm3, %ymm11, %ymm11
vpsllq $50, %ymm9, %ymm3
vpsrlq $14, %ymm9, %ymm9
vpor %ymm3, %ymm9, %ymm9
vpandn %ymm11, %ymm2, %ymm3
vpxor %ymm4, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rsi)
vpandn %ymm9, %ymm11, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vmovdqu %ymm3, 64(%rsi)
vpandn %ymm0, %ymm9, %ymm3
vpxor %ymm11, %ymm3, %ymm11
vmovdqu %ymm11, 96(%rsi)
vpxor %ymm7, %ymm14, %ymm11
vpandn %ymm2, %ymm4, %ymm7
vpandn %ymm4, %ymm0, %ymm3
vpxor 320(%rdi), %ymm13, %ymm4
vpxor %ymm0, %ymm7, %ymm0
vpxor %ymm9, %ymm3, %ymm9
vpxor 288(%rdi), %ymm10, %ymm7
vpsllq $17, %ymm1, %ymm2
vmovdqu %ymm9, 128(%rsi)
vpsrlq $47, %ymm1, %ymm1
vpsllq $33, %ymm11, %ymm3
vmovdqu (%rdx), %ymm9
vpor %ymm2, %ymm1, %ymm1
vpxor %ymm9, %ymm0, %ymm0
vpsrlq $31, %ymm11, %ymm11
vpshufb 672(%rsi), %ymm7, %ymm7
vpor %ymm3, %ymm11, %ymm11
vmovdqu %ymm0, 0(%rsi)
vpxor 32(%rdi), %ymm15, %ymm2
vpxor 608(%rdi), %ymm10, %ymm9
vpsrlq $25, %ymm4, %ymm3
vpxor 96(%rdi), %ymm12, %ymm0
vpsllq $39, %ymm4, %ymm4
vpor %ymm4, %ymm3, %ymm4
vpandn %ymm4, %ymm7, %ymm3
vpxor %ymm0, %ymm3, %ymm3
vmovdqu %ymm3, 160(%rsi)
vpandn %ymm1, %ymm4, %ymm3
vpxor %ymm7, %ymm3, %ymm3
vmovdqu %ymm3, 192(%rsi)
vpandn %ymm11, %ymm1, %ymm3
vpxor %ymm4, %ymm3, %ymm3
vmovdqu %ymm3, 224(%rsi)
vpxor %ymm5, %ymm13, %ymm5
vpandn %ymm7, %ymm0, %ymm7
vpandn %ymm0, %ymm11, %ymm3
vpxor 128(%rdi), %ymm10, %ymm0
vpxor %ymm1, %ymm3, %ymm3
vpxor %ymm11, %ymm7, %ymm11
vpxor 224(%rdi), %ymm14, %ymm1
vpxor 416(%rdi), %ymm12, %ymm7
vmovdqu %ymm3, 256(%rsi)
vpsrlq $20, %ymm9, %ymm3
vmovdqu %ymm11, 288(%rsi)
vpsllq $44, %ymm9, %ymm11
vpxor 544(%rdi), %ymm14, %ymm9
vpsllq $37, %ymm2, %ymm4
vpor %ymm11, %ymm3, %ymm11
vpsrlq $27, %ymm2, %ymm3
vpor %ymm4, %ymm3, %ymm2
vpxor %ymm8, %ymm12, %ymm4
vpxor 352(%rdi), %ymm15, %ymm3
vpsllq $42, %ymm1, %ymm8
vpsrlq $22, %ymm1, %ymm1
vpor %ymm8, %ymm1, %ymm1
vpsllq $61, %ymm7, %ymm8
vpsrlq $3, %ymm7, %ymm7
vpor %ymm8, %ymm7, %ymm7
vpsllq $54, %ymm5, %ymm8
vpsrlq $10, %ymm5, %ymm5
vpor %ymm8, %ymm5, %ymm8
vpandn %ymm7, %ymm1, %ymm5
vpxor %ymm2, %ymm5, %ymm5
vmovdqu %ymm5, 320(%rsi)
vpandn %ymm11, %ymm7, %ymm5
vpxor %ymm1, %ymm5, %ymm5
vmovdqu %ymm5, 352(%rsi)
vpandn %ymm8, %ymm11, %ymm5
vpxor %ymm7, %ymm5, %ymm5
vmovdqu %ymm5, 384(%rsi)
vpandn %ymm1, %ymm2, %ymm5
vpandn %ymm2, %ymm8, %ymm7
vpxor 160(%rdi), %ymm13, %ymm1
vpxor %ymm11, %ymm7, %ymm11
vpxor %ymm8, %ymm5, %ymm8
vpsllq $63, %ymm0, %ymm5
vpsrlq $1, %ymm0, %ymm0
vpor %ymm5, %ymm0, %ymm2
vmovdqu %ymm11, 416(%rsi)
vpshufb 640(%rsi), %ymm1, %ymm11
vpsrlq $36, %ymm4, %ymm1
vpsllq $28, %ymm4, %ymm4
vpor %ymm4, %ymm1, %ymm1
vmovdqu %ymm8, 448(%rsi)
vpsllq $51, %ymm9, %ymm4
vpsrlq $13, %ymm9, %ymm9
vpxor 64(%rdi), %ymm14, %ymm14
vpor %ymm4, %ymm9, %ymm9
vpsrlq $18, %ymm3, %ymm7
vpsllq $46, %ymm3, %ymm5
vpandn %ymm2, %ymm1, %ymm3
vpor %ymm5, %ymm7, %ymm4
vpxor %ymm9, %ymm3, %ymm0
vpxor 480(%rdi), %ymm13, %ymm13
vpxor 448(%rdi), %ymm10, %ymm10
vpxor 256(%rdi), %ymm12, %ymm12
vpandn %ymm1, %ymm9, %ymm7
vpandn %ymm9, %ymm4, %ymm5
vpandn %ymm4, %ymm11, %ymm8
vmovdqu %ymm0, 576(%rsi)
vpxor %ymm4, %ymm7, %ymm4
vpxor %ymm11, %ymm5, %ymm5
vpandn %ymm11, %ymm2, %ymm11
vpxor %ymm2, %ymm8, %ymm3
vpxor %ymm1, %ymm11, %ymm11
vpxor 96(%rsi), %ymm0, %ymm9
vpxor 64(%rsi), %ymm4, %ymm2
vpxor %ymm6, %ymm15, %ymm15
vmovdqu %ymm5, 512(%rsi)
vpxor 32(%rsi), %ymm5, %ymm8
vpxor 0(%rsi), %ymm3, %ymm7
vpsrlq $51, %ymm13, %ymm1
vpsllq $13, %ymm13, %ymm13
vmovdqu %ymm4, 544(%rsi)
vpor %ymm13, %ymm1, %ymm13
vpxor 128(%rsi), %ymm11, %ymm5
vpxor 224(%rsi), %ymm2, %ymm0
vpsrlq $30, %ymm14, %ymm4
vmovdqu %ymm11, 608(%rsi)
vpxor 256(%rsi), %ymm9, %ymm11
vpsllq $34, %ymm14, %ymm14
vpxor 192(%rsi), %ymm8, %ymm6
vpsrlq $37, %ymm12, %ymm9
vmovdqu %ymm3, 480(%rsi)
vpor %ymm14, %ymm4, %ymm14
vpsrlq $26, %ymm15, %ymm1
vpsllq $38, %ymm15, %ymm15
vpxor 160(%rsi), %ymm7, %ymm2
vpor %ymm15, %ymm1, %ymm15
vpxor 288(%rsi), %ymm5, %ymm3
vpsllq $11, %ymm10, %ymm4
vpsllq $27, %ymm12, %ymm12
vpor %ymm12, %ymm9, %ymm12
vpsrlq $53, %ymm10, %ymm10
vpandn %ymm15, %ymm13, %ymm5
vpxor 416(%rsi), %ymm11, %ymm11
vpor %ymm4, %ymm10, %ymm10
vpxor 384(%rsi), %ymm0, %ymm4
vpandn %ymm14, %ymm15, %ymm7
vpxor 448(%rsi), %ymm3, %ymm1
vpxor %ymm10, %ymm5, %ymm0
vpxor %ymm13, %ymm7, %ymm3
vpxor 352(%rsi), %ymm6, %ymm8
vpxor 320(%rsi), %ymm2, %ymm6
vpandn %ymm13, %ymm10, %ymm13
vpandn %ymm10, %ymm12, %ymm10
vpxor %ymm3, %ymm11, %ymm11
vpxor %ymm0, %ymm4, %ymm4
vpxor %ymm12, %ymm13, %ymm13
vpandn %ymm12, %ymm14, %ymm12
vpxor %ymm14, %ymm10, %ymm14
vpsrlq $63, %ymm4, %ymm10
vpxor %ymm15, %ymm12, %ymm12
vpxor %ymm14, %ymm6, %ymm15
vpxor %ymm13, %ymm8, %ymm9
vpsrlq $63, %ymm11, %ymm7
vpxor %ymm12, %ymm1, %ymm5
vpxor %ymm15, %ymm10, %ymm10
vpxor %ymm9, %ymm7, %ymm2
vpaddq %ymm4, %ymm4, %ymm8
vpxor %ymm8, %ymm10, %ymm10
vpaddq %ymm11, %ymm11, %ymm6
vpsrlq $63, %ymm5, %ymm7
vpsrlq $63, %ymm9, %ymm8
vpxor %ymm4, %ymm7, %ymm4
vpxor %ymm6, %ymm2, %ymm2
vpxor %ymm5, %ymm8, %ymm6
vpaddq %ymm5, %ymm5, %ymm1
vpxor %ymm1, %ymm4, %ymm5
vpaddq %ymm9, %ymm9, %ymm1
vpsrlq $63, %ymm15, %ymm7
vpaddq %ymm15, %ymm15, %ymm15
vpxor %ymm11, %ymm7, %ymm11
vpxor %ymm1, %ymm6, %ymm4
vpxor 384(%rsi), %ymm2, %ymm7
vpxor 192(%rsi), %ymm10, %ymm9
vpxor %ymm15, %ymm11, %ymm15
vpxor 576(%rsi), %ymm5, %ymm11
vpxor 0(%rsi), %ymm4, %ymm8
vpxor %ymm12, %ymm15, %ymm12
vpshufb 640(%rsi), %ymm9, %ymm1
vpsllq $7, %ymm7, %ymm6
vpsllq $28, %ymm8, %ymm9
vpsrlq $36, %ymm8, %ymm8
vpor %ymm9, %ymm8, %ymm8
vpsrlq $57, %ymm7, %ymm9
vpor %ymm6, %ymm9, %ymm7
vpxor %ymm0, %ymm2, %ymm6
vpsllq $42, %ymm12, %ymm0
vpsllq $49, %ymm11, %ymm9
vpsrlq $15, %ymm11, %ymm11
vpor %ymm9, %ymm11, %ymm11
vpsrlq $22, %ymm12, %ymm12
vpor %ymm0, %ymm12, %ymm12
vpxor 96(%rsi), %ymm5, %ymm0
vpandn %ymm11, %ymm7, %ymm9
vpxor %ymm1, %ymm9, %ymm9
vmovdqu %ymm9, 32(%rdi)
vpandn %ymm12, %ymm11, %ymm9
vpxor %ymm7, %ymm9, %ymm9
vmovdqu %ymm9, 64(%rdi)
vpandn %ymm8, %ymm12, %ymm9
vpxor %ymm11, %ymm9, %ymm11
vmovdqu %ymm11, 96(%rdi)
vpandn %ymm7, %ymm1, %ymm11
vpshufb 672(%rsi), %ymm0, %ymm9
vpandn %ymm1, %ymm8, %ymm0
vpxor 512(%rsi), %ymm10, %ymm1
vpxor %ymm8, %ymm11, %ymm11
vpxor %ymm12, %ymm0, %ymm12
vpxor 288(%rsi), %ymm15, %ymm0
vpxor 320(%rsi), %ymm4, %ymm8
vmovdqu %ymm12, 128(%rdi)
vpxor 32(%rsi), %ymm10, %ymm12
vmovdqu 32(%rdx), %ymm7
vpxor %ymm7, %ymm11, %ymm11
vmovdqu %ymm11, 0(%rdi)
vpxor 608(%rsi), %ymm15, %ymm11
vpsllq $48, %ymm0, %ymm7
vpsrlq $16, %ymm0, %ymm0
vpor %ymm7, %ymm0, %ymm0
vpsllq $31, %ymm8, %ymm7
vpsrlq $33, %ymm8, %ymm8
vpor %ymm7, %ymm8, %ymm7
vpsllq $9, %ymm1, %ymm8
vpsrlq $55, %ymm1, %ymm1
vpor %ymm8, %ymm1, %ymm1
vpsllq $25, %ymm6, %ymm8
vpsrlq $39, %ymm6, %ymm6
vpor %ymm8, %ymm6, %ymm8
vpandn %ymm7, %ymm0, %ymm6
vpxor %ymm9, %ymm6, %ymm6
vmovdqu %ymm6, 160(%rdi)
vpandn %ymm1, %ymm7, %ymm6
vpxor %ymm0, %ymm6, %ymm6
vmovdqu %ymm6, 192(%rdi)
vpandn %ymm8, %ymm1, %ymm6
vpxor %ymm7, %ymm6, %ymm7
vmovdqu %ymm7, 224(%rdi)
vpxor %ymm14, %ymm4, %ymm14
vpandn %ymm0, %ymm9, %ymm7
vpandn %ymm9, %ymm8, %ymm9
vpxor 416(%rsi), %ymm5, %ymm6
vpxor %ymm8, %ymm7, %ymm8
vpxor %ymm1, %ymm9, %ymm1
vpxor 224(%rsi), %ymm2, %ymm0
vpxor 352(%rsi), %ymm10, %ymm9
vmovdqu %ymm8, 288(%rdi)
vpxor 128(%rsi), %ymm15, %ymm7
vmovdqu %ymm1, 256(%rdi)
vpxor 544(%rsi), %ymm2, %ymm1
vpsllq $29, %ymm12, %ymm8
vpsrlq $35, %ymm12, %ymm12
vpor %ymm8, %ymm12, %ymm12
vpsllq $34, %ymm0, %ymm8
vpsrlq $30, %ymm0, %ymm0
vpor %ymm8, %ymm0, %ymm0
vpsllq $53, %ymm6, %ymm8
vpsrlq $11, %ymm6, %ymm6
vpor %ymm8, %ymm6, %ymm6
vpsllq $36, %ymm11, %ymm8
vpsrlq $28, %ymm11, %ymm11
vpor %ymm8, %ymm11, %ymm11
vpsllq $46, %ymm14, %ymm8
vpsrlq $18, %ymm14, %ymm14
vpor %ymm8, %ymm14, %ymm14
vpandn %ymm6, %ymm0, %ymm8
vpxor %ymm12, %ymm8, %ymm8
vmovdqu %ymm8, 320(%rdi)
vpandn %ymm11, %ymm6, %ymm8
vpxor %ymm0, %ymm8, %ymm8
vmovdqu %ymm8, 352(%rdi)
vpandn %ymm14, %ymm11, %ymm8
vpxor %ymm6, %ymm8, %ymm6
vmovdqu %ymm6, 384(%rdi)
vpxor %ymm3, %ymm5, %ymm8
vpandn %ymm0, %ymm12, %ymm6
vpandn %ymm12, %ymm14, %ymm12
vpsrlq $9, %ymm7, %ymm0
vpxor %ymm11, %ymm12, %ymm11
vpxor %ymm14, %ymm6, %ymm14
vpsllq $55, %ymm7, %ymm12
vpsrlq $44, %ymm8, %ymm6
vpor %ymm12, %ymm0, %ymm12
vmovdqu %ymm14, 448(%rdi)
vpsllq $20, %ymm8, %ymm14
vpsrlq $21, %ymm1, %ymm3
vpxor 160(%rsi), %ymm4, %ymm8
vpor %ymm14, %ymm6, %ymm14
vmovdqu %ymm11, 416(%rdi)
vpsllq $43, %ymm1, %ymm11
vpsrlq $26, %ymm9, %ymm7
vpxor 64(%rsi), %ymm2, %ymm2
vpor %ymm11, %ymm3, %ymm11
vpsllq $38, %ymm9, %ymm1
vpxor 256(%rsi), %ymm5, %ymm0
vpandn %ymm12, %ymm14, %ymm9
vpor %ymm1, %ymm7, %ymm5
vpxor %ymm11, %ymm9, %ymm6
vpxor 480(%rsi), %ymm4, %ymm1
vpxor 448(%rsi), %ymm15, %ymm15
vpandn %ymm14, %ymm11, %ymm7
vpandn %ymm11, %ymm5, %ymm11
vpandn %ymm8, %ymm12, %ymm9
vmovdqu %ymm6, 576(%rdi)
vpxor 96(%rdi), %ymm6, %ymm4
vpxor %ymm14, %ymm9, %ymm14
vpxor %ymm8, %ymm11, %ymm11
vpandn %ymm5, %ymm8, %ymm6
vpxor %ymm5, %ymm7, %ymm9
vpxor %ymm12, %ymm6, %ymm12
vpxor 64(%rdi), %ymm9, %ymm8
vpxor %ymm13, %ymm10, %ymm10
vpxor 128(%rdi), %ymm14, %ymm13
vmovdqu %ymm14, 608(%rdi)
vpxor 0(%rdi), %ymm12, %ymm14
vpxor 256(%rdi), %ymm4, %ymm6
vmovdqu %ymm9, 544(%rdi)
vpsrlq $59, %ymm1, %ymm9
vpsllq $5, %ymm1, %ymm7
vpor %ymm7, %ymm9, %ymm5
vpxor 32(%rdi), %ymm11, %ymm1
vpxor 224(%rdi), %ymm8, %ymm7
vmovdqu %ymm12, 480(%rdi)
vpsllq $30, %ymm10, %ymm12
vpxor 160(%rdi), %ymm14, %ymm14
vpxor 288(%rdi), %ymm13, %ymm13
vpsrlq $34, %ymm10, %ymm10
vmovdqu %ymm11, 512(%rdi)
vpsrlq $61, %ymm15, %ymm11
vpor %ymm12, %ymm10, %ymm12
vpsllq $3, %ymm15, %ymm10
vpsrlq $45, %ymm0, %ymm15
vpxor 192(%rdi), %ymm1, %ymm1
vpor %ymm10, %ymm11, %ymm10
vpsllq $26, %ymm2, %ymm11
vpsrlq $38, %ymm2, %ymm3
vpxor 320(%rdi), %ymm14, %ymm14
vpor %ymm11, %ymm3, %ymm11
vpsllq $19, %ymm0, %ymm4
vpxor 352(%rdi), %ymm1, %ymm9
vpandn %ymm5, %ymm10, %ymm0
vpor %ymm4, %ymm15, %ymm15
vpxor 416(%rdi), %ymm6, %ymm2
vpxor 384(%rdi), %ymm7, %ymm4
vpandn %ymm11, %ymm12, %ymm3
vpxor 448(%rdi), %ymm13, %ymm13
vpxor %ymm15, %ymm0, %ymm6
vpxor %ymm5, %ymm3, %ymm8
vpandn %ymm12, %ymm5, %ymm3
vpxor %ymm10, %ymm3, %ymm7
vpandn %ymm10, %ymm15, %ymm10
vpandn %ymm15, %ymm11, %ymm15
vpxor %ymm6, %ymm9, %ymm1
vpxor %ymm11, %ymm10, %ymm5
vpxor %ymm12, %ymm15, %ymm9
vpxor %ymm8, %ymm2, %ymm3
vpxor %ymm7, %ymm4, %ymm2
vpxor %ymm9, %ymm13, %ymm4
vpxor %ymm5, %ymm14, %ymm0
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kH_20_7
.p2align 4
kH_20_7:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
movabs $361417177238079238, %rax
vmovq %rax, %xmm0
movabs $940138559942692622, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 704(%rsi)
movabs $72065316473275138, %rax
vmovq %rax, %xmm0
movabs $650786699177888522, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 736(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm2, %ymm12
vpaddq %ymm2, %ymm2, %ymm15
vpsrlq $63, %ymm4, %ymm10
vpaddq %ymm4, %ymm4, %ymm13
vpxor %ymm2, %ymm10, %ymm11
vpxor %ymm0, %ymm12, %ymm10
vpsrlq $63, %ymm1, %ymm12
vpsrlq $63, %ymm3, %ymm14
vpxor %ymm15, %ymm10, %ymm15
vpxor %ymm4, %ymm12, %ymm12
vpxor %ymm13, %ymm11, %ymm10
vpxor %ymm1, %ymm14, %ymm14
vpaddq %ymm1, %ymm1, %ymm13
vpaddq %ymm3, %ymm3, %ymm11
vpsrlq $63, %ymm0, %ymm4
vpaddq %ymm0, %ymm0, %ymm0
vpxor %ymm11, %ymm14, %ymm14
vpxor %ymm13, %ymm12, %ymm12
vpxor 192(%rdi), %ymm15, %ymm11
vpxor %ymm3, %ymm4, %ymm13
vpxor %ymm0, %ymm13, %ymm13
vpxor 384(%rdi), %ymm14, %ymm1
vpxor 576(%rdi), %ymm10, %ymm3
vpxor 0(%rdi), %ymm12, %ymm0
vpxor %ymm9, %ymm13, %ymm2
vpsrlq $14, %ymm2, %ymm9
vpsllq $36, %ymm0, %ymm4
vpsrlq $28, %ymm0, %ymm0
vpor %ymm4, %ymm0, %ymm0
vpshufb 704(%rsi), %ymm11, %ymm11
vpsllq $15, %ymm1, %ymm4
vpsrlq $49, %ymm1, %ymm1
vpor %ymm4, %ymm1, %ymm1
vpsllq $57, %ymm3, %ymm4
vpsrlq $7, %ymm3, %ymm3
vpor %ymm4, %ymm3, %ymm3
vpsllq $50, %ymm2, %ymm4
vpor %ymm4, %ymm9, %ymm2
vpxor 288(%rdi), %ymm13, %ymm9
vpandn %ymm3, %ymm1, %ymm4
vpxor %ymm11, %ymm4, %ymm4
vmovdqu %ymm4, 32(%rsi)
vpandn %ymm2, %ymm3, %ymm4
vpxor %ymm1, %ymm4, %ymm4
vmovdqu %ymm4, 64(%rsi)
vpandn %ymm0, %ymm2, %ymm4
vpxor %ymm3, %ymm4, %ymm3
vmovdqu %ymm3, 96(%rsi)
vpandn %ymm1, %ymm11, %ymm1
vpshufb 672(%rsi), %ymm9, %ymm4
vmovdqu (%rdx), %ymm3
vpandn %ymm11, %ymm0, %ymm11
vpxor %ymm0, %ymm1, %ymm0
vpxor %ymm2, %ymm11, %ymm11
vpxor 512(%rdi), %ymm15, %ymm9
vpxor %ymm7, %ymm14, %ymm7
vmovdqu %ymm11, 128(%rsi)
vpxor 320(%rdi), %ymm12, %ymm11
vpxor 96(%rdi), %ymm10, %ymm1
vpxor %ymm3, %ymm0, %ymm2
vpsllq $33, %ymm7, %ymm0
vmovdqu %ymm2, 0(%rsi)
vpsrlq $31, %ymm7, %ymm7
vpor %ymm0, %ymm7, %ymm0
vpsllq $17, %ymm9, %ymm2
vpsrlq $47, %ymm9, %ymm3
vpor %ymm2, %ymm3, %ymm3
vpsrlq $25, %ymm11, %ymm2
vpsllq $39, %ymm11, %ymm11
vpandn %ymm1, %ymm0, %ymm9
vpor %ymm11, %ymm2, %ymm11
vpxor %ymm3, %ymm9, %ymm7
vpxor 224(%rdi), %ymm14, %ymm9
vmovdqu %ymm7, 256(%rsi)
vpandn %ymm0, %ymm3, %ymm2
vpandn %ymm11, %ymm4, %ymm7
vpxor %ymm1, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rsi)
vpandn %ymm3, %ymm11, %ymm7
vpxor %ymm11, %ymm2, %ymm3
vpandn %ymm4, %ymm1, %ymm11
vpxor 416(%rdi), %ymm10, %ymm2
vmovdqu %ymm3, 224(%rsi)
vpxor %ymm4, %ymm7, %ymm3
vpxor %ymm0, %ymm11, %ymm11
vpxor 32(%rdi), %ymm15, %ymm4
vmovdqu %ymm3, 192(%rsi)
vpxor 608(%rdi), %ymm13, %ymm7
vpxor %ymm5, %ymm12, %ymm5
vmovdqu %ymm11, 288(%rsi)
vpsrlq $10, %ymm5, %ymm11
vpsllq $54, %ymm5, %ymm5
vpor %ymm5, %ymm11, %ymm11
vpsrlq $22, %ymm9, %ymm3
vpsllq $42, %ymm9, %ymm9
vpor %ymm9, %ymm3, %ymm1
vpsllq $61, %ymm2, %ymm0
vpsrlq $3, %ymm2, %ymm2
vpor %ymm0, %ymm2, %ymm2
vpsrlq $27, %ymm4, %ymm3
vpsllq $37, %ymm4, %ymm4
vpor %ymm4, %ymm3, %ymm5
vpsllq $44, %ymm7, %ymm3
vpsrlq $20, %ymm7, %ymm7
vpandn %ymm2, %ymm1, %ymm4
vpor %ymm3, %ymm7, %ymm0
vpxor 160(%rdi), %ymm12, %ymm3
vpxor 128(%rdi), %ymm13, %ymm9
vpxor %ymm5, %ymm4, %ymm4
vmovdqu %ymm4, 320(%rsi)
vpxor 352(%rdi), %ymm15, %ymm4
vpandn %ymm0, %ymm2, %ymm7
vpxor %ymm1, %ymm7, %ymm7
vmovdqu %ymm7, 352(%rsi)
vpandn %ymm11, %ymm0, %ymm7
vpxor %ymm2, %ymm7, %ymm2
vmovdqu %ymm2, 384(%rsi)
vpxor 544(%rdi), %ymm14, %ymm2
vpandn %ymm5, %ymm11, %ymm7
vpandn %ymm1, %ymm5, %ymm1
vpxor %ymm0, %ymm7, %ymm0
vpxor %ymm8, %ymm10, %ymm7
vpxor %ymm11, %ymm1, %ymm11
vpsllq $28, %ymm7, %ymm1
vmovdqu %ymm0, 416(%rsi)
vpsrlq $36, %ymm7, %ymm5
vpshufb 640(%rsi), %ymm3, %ymm3
vpor %ymm1, %ymm5, %ymm7
vpsrlq $1, %ymm9, %ymm8
vpsllq $63, %ymm9, %ymm9
vmovdqu %ymm11, 448(%rsi)
vpor %ymm9, %ymm8, %ymm11
vpsllq $46, %ymm4, %ymm1
vpsrlq $18, %ymm4, %ymm8
vpor %ymm1, %ymm8, %ymm8
vpandn %ymm11, %ymm7, %ymm5
vpsllq $51, %ymm2, %ymm4
vpsrlq $13, %ymm2, %ymm1
vpor %ymm4, %ymm1, %ymm0
vpandn %ymm7, %ymm0, %ymm1
vpxor %ymm0, %ymm5, %ymm5
vpandn %ymm0, %ymm8, %ymm9
vpxor %ymm8, %ymm1, %ymm0
vpandn %ymm8, %ymm3, %ymm4
vpxor %ymm3, %ymm9, %ymm9
vpandn %ymm3, %ymm11, %ymm8
vmovdqu %ymm5, 576(%rsi)
vpxor %ymm11, %ymm4, %ymm11
vpxor 64(%rsi), %ymm0, %ymm1
vpxor %ymm7, %ymm8, %ymm7
vpxor 96(%rsi), %ymm5, %ymm5
vmovdqu %ymm0, 544(%rsi)
vpxor 0(%rsi), %ymm11, %ymm8
vpxor 128(%rsi), %ymm7, %ymm2
vmovdqu %ymm9, 512(%rsi)
vpxor 32(%rsi), %ymm9, %ymm4
vmovdqu %ymm7, 608(%rsi)
vmovdqu %ymm11, 480(%rsi)
vpxor 448(%rdi), %ymm13, %ymm13
vpxor 256(%rdi), %ymm10, %ymm11
vpxor 64(%rdi), %ymm14, %ymm14
vpxor 224(%rsi), %ymm1, %ymm10
vpxor 256(%rsi), %ymm5, %ymm3
vpxor 160(%rsi), %ymm8, %ymm0
vpxor 288(%rsi), %ymm2, %ymm1
vpxor 192(%rsi), %ymm4, %ymm2
vpxor 480(%rdi), %ymm12, %ymm12
vpsrlq $37, %ymm11, %ymm8
vpsllq $27, %ymm11, %ymm11
vpor %ymm11, %ymm8, %ymm11
vpsrlq $53, %ymm13, %ymm4
vpsllq $11, %ymm13, %ymm13
vpor %ymm13, %ymm4, %ymm13
vpsrlq $30, %ymm14, %ymm4
vpsllq $34, %ymm14, %ymm14
vpor %ymm14, %ymm4, %ymm14
vpxor 384(%rsi), %ymm10, %ymm10
vpxor 416(%rsi), %ymm3, %ymm5
vpxor 320(%rsi), %ymm0, %ymm9
vpxor 448(%rsi), %ymm1, %ymm8
vpsllq $13, %ymm12, %ymm1
vpsrlq $51, %ymm12, %ymm12
vpxor 352(%rsi), %ymm2, %ymm4
vpxor %ymm6, %ymm15, %ymm15
vpsrlq $26, %ymm15, %ymm7
vpor %ymm1, %ymm12, %ymm12
vpsllq $38, %ymm15, %ymm15
vpandn %ymm13, %ymm11, %ymm2
vpor %ymm15, %ymm7, %ymm15
vpxor %ymm14, %ymm2, %ymm7
vpandn %ymm11, %ymm14, %ymm6
vpandn %ymm12, %ymm13, %ymm1
vpxor %ymm11, %ymm1, %ymm11
vpandn %ymm15, %ymm12, %ymm0
vpandn %ymm14, %ymm15, %ymm14
vpxor %ymm15, %ymm6, %ymm15
vpxor %ymm13, %ymm0, %ymm13
vpxor %ymm12, %ymm14, %ymm12
vpxor %ymm13, %ymm10, %ymm10
vpxor %ymm12, %ymm5, %ymm14
vpxor %ymm7, %ymm9, %ymm2
vpsrlq $63, %ymm10, %ymm3
vpaddq %ymm10, %ymm10, %ymm6
vpxor %ymm15, %ymm8, %ymm8
vpxor %ymm2, %ymm3, %ymm0
vpxor %ymm11, %ymm4, %ymm5
vpsrlq $63, %ymm14, %ymm1
vpsrlq $63, %ymm8, %ymm9
vpxor %ymm6, %ymm0, %ymm4
vpxor %ymm10, %ymm9, %ymm10
vpxor %ymm5, %ymm1, %ymm3
vpsrlq $63, %ymm5, %ymm6
vpaddq %ymm5, %ymm5, %ymm1
vpxor %ymm8, %ymm6, %ymm9
vpaddq %ymm8, %ymm8, %ymm0
vpaddq %ymm14, %ymm14, %ymm6
vpxor %ymm6, %ymm3, %ymm6
vpxor %ymm1, %ymm9, %ymm1
vpxor 192(%rsi), %ymm4, %ymm3
vpxor %ymm0, %ymm10, %ymm0
vpxor 384(%rsi), %ymm6, %ymm10
vpsrlq $63, %ymm2, %ymm9
vpaddq %ymm2, %ymm2, %ymm5
vpxor 0(%rsi), %ymm1, %ymm2
vpxor %ymm14, %ymm9, %ymm14
vpxor 576(%rsi), %ymm0, %ymm9
vpxor %ymm5, %ymm14, %ymm14
vpxor %ymm15, %ymm14, %ymm15
vpsllq $42, %ymm15, %ymm5
vpsllq $28, %ymm2, %ymm8
vpsrlq $36, %ymm2, %ymm2
vpor %ymm8, %ymm2, %ymm2
vpshufb 640(%rsi), %ymm3, %ymm3
vpsllq $7, %ymm10, %ymm8
vpsrlq $57, %ymm10, %ymm10
vpor %ymm8, %ymm10, %ymm10
vpsllq $49, %ymm9, %ymm8
vpsrlq $15, %ymm9, %ymm9
vpor %ymm8, %ymm9, %ymm8
vpsrlq $22, %ymm15, %ymm15
vpor %ymm5, %ymm15, %ymm15
vpxor 288(%rsi), %ymm14, %ymm5
vpandn %ymm8, %ymm10, %ymm9
vpxor %ymm3, %ymm9, %ymm9
vmovdqu %ymm9, 32(%rdi)
vpandn %ymm15, %ymm8, %ymm9
vpxor %ymm10, %ymm9, %ymm9
vmovdqu %ymm9, 64(%rdi)
vpandn %ymm2, %ymm15, %ymm9
vpxor %ymm8, %ymm9, %ymm9
vmovdqu %ymm9, 96(%rdi)
vpandn %ymm10, %ymm3, %ymm10
vpandn %ymm3, %ymm2, %ymm8
vpshufb 736(%rsi), %ymm5, %ymm5
vpxor 96(%rsi), %ymm0, %ymm3
vpxor %ymm2, %ymm10, %ymm10
vpxor %ymm15, %ymm8, %ymm15
vmovdqu 32(%rdx), %ymm9
vpxor %ymm13, %ymm6, %ymm13
vmovdqu %ymm15, 128(%rdi)
vpxor 512(%rsi), %ymm4, %ymm15
vpxor 320(%rsi), %ymm1, %ymm8
vpxor %ymm9, %ymm10, %ymm10
vpshufb 672(%rsi), %ymm3, %ymm3
vpsrlq $39, %ymm13, %ymm9
vmovdqu %ymm10, 0(%rdi)
vpsllq $25, %ymm13, %ymm13
vpor %ymm13, %ymm9, %ymm13
vpsrlq $33, %ymm8, %ymm10
vpsllq $31, %ymm8, %ymm8
vpor %ymm8, %ymm10, %ymm10
vpsrlq $55, %ymm15, %ymm2
vpsllq $9, %ymm15, %ymm15
vpor %ymm15, %ymm2, %ymm15
vpxor 32(%rsi), %ymm4, %ymm8
vpxor 224(%rsi), %ymm6, %ymm9
vpandn %ymm10, %ymm5, %ymm2
vpxor %ymm3, %ymm2, %ymm2
vmovdqu %ymm2, 160(%rdi)
vpandn %ymm15, %ymm10, %ymm2
vpxor %ymm5, %ymm2, %ymm2
vmovdqu %ymm2, 192(%rdi)
vpandn %ymm13, %ymm15, %ymm2
vpxor %ymm10, %ymm2, %ymm10
vmovdqu %ymm10, 224(%rdi)
vpandn %ymm5, %ymm3, %ymm10
vpandn %ymm3, %ymm13, %ymm3
vpxor 416(%rsi), %ymm0, %ymm2
vpxor %ymm15, %ymm3, %ymm15
vpxor %ymm13, %ymm10, %ymm13
vpxor 608(%rsi), %ymm14, %ymm10
vpsrlq $30, %ymm9, %ymm3
vmovdqu %ymm15, 256(%rdi)
vpxor %ymm7, %ymm1, %ymm15
vpsllq $34, %ymm9, %ymm7
vpsrlq $35, %ymm8, %ymm5
vmovdqu %ymm13, 288(%rdi)
vpor %ymm7, %ymm3, %ymm13
vpsllq $29, %ymm8, %ymm8
vpsrlq $18, %ymm15, %ymm9
vpor %ymm8, %ymm5, %ymm8
vpsllq $46, %ymm15, %ymm15
vpor %ymm15, %ymm9, %ymm15
vpsllq $53, %ymm2, %ymm5
vpsrlq $11, %ymm2, %ymm2
vpandn %ymm8, %ymm15, %ymm9
vpor %ymm5, %ymm2, %ymm3
vpsllq $36, %ymm10, %ymm2
vpsrlq $28, %ymm10, %ymm10
vpandn %ymm13, %ymm8, %ymm5
vpor %ymm2, %ymm10, %ymm10
vpxor 128(%rsi), %ymm14, %ymm7
vpandn %ymm3, %ymm13, %ymm2
vpxor %ymm8, %ymm2, %ymm2
vmovdqu %ymm2, 320(%rdi)
vpxor 352(%rsi), %ymm4, %ymm8
vpandn %ymm10, %ymm3, %ymm2
vpxor %ymm13, %ymm2, %ymm13
vmovdqu %ymm13, 352(%rdi)
vpxor 544(%rsi), %ymm6, %ymm13
vpandn %ymm15, %ymm10, %ymm2
vpxor %ymm10, %ymm9, %ymm10
vpxor %ymm15, %ymm5, %ymm15
vpxor 160(%rsi), %ymm1, %ymm9
vpxor %ymm3, %ymm2, %ymm2
vmovdqu %ymm10, 416(%rdi)
vmovdqu %ymm2, 384(%rdi)
vpxor %ymm12, %ymm0, %ymm12
vpsrlq $44, %ymm12, %ymm10
vpsllq $20, %ymm12, %ymm12
vmovdqu %ymm15, 448(%rdi)
vpor %ymm12, %ymm10, %ymm12
vpsrlq $9, %ymm7, %ymm15
vpsllq $55, %ymm7, %ymm10
vpor %ymm10, %ymm15, %ymm10
vpsllq $38, %ymm8, %ymm15
vpsrlq $26, %ymm8, %ymm7
vpandn %ymm10, %ymm12, %ymm2
vpor %ymm15, %ymm7, %ymm15
vpsllq $43, %ymm13, %ymm5
vpsrlq $21, %ymm13, %ymm13
vpor %ymm5, %ymm13, %ymm13
vpandn %ymm9, %ymm10, %ymm5
vpandn %ymm15, %ymm9, %ymm8
vpxor %ymm10, %ymm8, %ymm10
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm12, %ymm13, %ymm12
vpxor %ymm13, %ymm2, %ymm2
vpandn %ymm13, %ymm15, %ymm13
vpxor %ymm15, %ymm12, %ymm15
vpxor 128(%rdi), %ymm5, %ymm12
vpxor 96(%rdi), %ymm2, %ymm8
vmovdqu %ymm5, 608(%rdi)
vpxor %ymm9, %ymm13, %ymm13
vpxor 64(%rdi), %ymm15, %ymm3
vpxor 0(%rdi), %ymm10, %ymm9
vmovdqu %ymm2, 576(%rdi)
vpxor 32(%rdi), %ymm13, %ymm2
vmovdqu %ymm10, 480(%rdi)
vmovdqu %ymm13, 512(%rdi)
vmovdqu %ymm15, 544(%rdi)
vpxor 256(%rsi), %ymm0, %ymm15
vpxor 448(%rsi), %ymm14, %ymm14
vpxor 64(%rsi), %ymm6, %ymm10
vpxor 288(%rdi), %ymm12, %ymm12
vpxor 256(%rdi), %ymm8, %ymm13
vpxor 160(%rdi), %ymm9, %ymm8
vpxor 224(%rdi), %ymm3, %ymm7
vpxor 192(%rdi), %ymm2, %ymm6
vpxor 480(%rsi), %ymm1, %ymm5
vpsllq $3, %ymm14, %ymm1
vpsrlq $61, %ymm14, %ymm14
vpor %ymm1, %ymm14, %ymm14
vpsrlq $45, %ymm15, %ymm3
vpsllq $19, %ymm15, %ymm15
vpor %ymm15, %ymm3, %ymm15
vpsrlq $38, %ymm10, %ymm0
vpsllq $26, %ymm10, %ymm10
vpor %ymm10, %ymm0, %ymm10
vpxor 448(%rdi), %ymm12, %ymm12
vpxor 416(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm7, %ymm2
vpxor 320(%rdi), %ymm8, %ymm0
vpxor 352(%rdi), %ymm6, %ymm1
vpxor %ymm11, %ymm4, %ymm11
vpsllq $5, %ymm5, %ymm4
vpsrlq $59, %ymm5, %ymm5
vpsllq $30, %ymm11, %ymm9
vpor %ymm4, %ymm5, %ymm3
vpsrlq $34, %ymm11, %ymm11
vpandn %ymm14, %ymm15, %ymm4
vpor %ymm9, %ymm11, %ymm11
vpandn %ymm15, %ymm10, %ymm9
vpxor %ymm10, %ymm4, %ymm5
vpandn %ymm3, %ymm14, %ymm4
vpxor %ymm15, %ymm4, %ymm6
vpandn %ymm10, %ymm11, %ymm15
vpxor %ymm11, %ymm9, %ymm9
vpandn %ymm11, %ymm3, %ymm10
vpxor %ymm14, %ymm10, %ymm7
vpxor %ymm3, %ymm15, %ymm8
vpxor %ymm8, %ymm13, %ymm3
vpxor %ymm9, %ymm12, %ymm4
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm6, %ymm1, %ymm1
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kH_30_7
.p2align 4
kH_30_7:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
movabs $361417177238079238, %rax
vmovq %rax, %xmm0
movabs $940138559942692622, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 704(%rsi)
movabs $72065316473275138, %rax
vmovq %rax, %xmm0
movabs $650786699177888522, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 736(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm2, %ymm12
vpaddq %ymm2, %ymm2, %ymm15
vpsrlq $63, %ymm3, %ymm13
vpaddq %ymm4, %ymm4, %ymm10
vpxor %ymm0, %ymm12, %ymm11
vpxor %ymm1, %ymm13, %ymm13
vpsrlq $63, %ymm4, %ymm14
vpsrlq $63, %ymm1, %ymm12
vpxor %ymm15, %ymm11, %ymm11
vpxor %ymm4, %ymm12, %ymm12
vpxor %ymm2, %ymm14, %ymm15
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm10, %ymm15, %ymm15
vpxor %ymm14, %ymm12, %ymm12
vpxor 192(%rdi), %ymm11, %ymm14
vpaddq %ymm3, %ymm3, %ymm10
vpxor %ymm10, %ymm13, %ymm10
vpxor 576(%rdi), %ymm15, %ymm13
vpxor 0(%rdi), %ymm12, %ymm2
vpsrlq $63, %ymm0, %ymm1
vpxor %ymm3, %ymm1, %ymm1
vpaddq %ymm0, %ymm0, %ymm0
vpxor 384(%rdi), %ymm10, %ymm4
vpxor %ymm0, %ymm1, %ymm0
vpxor %ymm9, %ymm0, %ymm3
vpsrlq $14, %ymm3, %ymm1
vpsllq $36, %ymm2, %ymm9
vpsrlq $28, %ymm2, %ymm2
vpor %ymm9, %ymm2, %ymm2
vpshufb 704(%rsi), %ymm14, %ymm14
vpsllq $15, %ymm4, %ymm9
vpsrlq $49, %ymm4, %ymm4
vpor %ymm9, %ymm4, %ymm4
vpsllq $57, %ymm13, %ymm9
vpsrlq $7, %ymm13, %ymm13
vpor %ymm9, %ymm13, %ymm13
vpsllq $50, %ymm3, %ymm9
vpor %ymm9, %ymm1, %ymm3
vpxor 288(%rdi), %ymm0, %ymm1
vpandn %ymm13, %ymm4, %ymm9
vpxor %ymm14, %ymm9, %ymm9
vmovdqu %ymm9, 32(%rsi)
vpandn %ymm3, %ymm13, %ymm9
vpxor %ymm4, %ymm9, %ymm9
vmovdqu %ymm9, 64(%rsi)
vpandn %ymm2, %ymm3, %ymm9
vpxor %ymm13, %ymm9, %ymm13
vmovdqu %ymm13, 96(%rsi)
vpandn %ymm4, %ymm14, %ymm13
vpshufb 672(%rsi), %ymm1, %ymm4
vpxor %ymm7, %ymm10, %ymm7
vmovdqu (%rdx), %ymm1
vpandn %ymm14, %ymm2, %ymm14
vpxor %ymm2, %ymm13, %ymm13
vpxor 320(%rdi), %ymm12, %ymm2
vpxor %ymm3, %ymm14, %ymm14
vpxor 512(%rdi), %ymm11, %ymm3
vmovdqu %ymm14, 128(%rsi)
vpxor 96(%rdi), %ymm15, %ymm14
vpxor %ymm1, %ymm13, %ymm13
vpsllq $33, %ymm7, %ymm1
vmovdqu %ymm13, 0(%rsi)
vpsrlq $31, %ymm7, %ymm13
vpxor 32(%rdi), %ymm11, %ymm9
vpor %ymm1, %ymm13, %ymm13
vpsllq $39, %ymm2, %ymm1
vpsrlq $25, %ymm2, %ymm2
vpor %ymm1, %ymm2, %ymm7
vpsrlq $47, %ymm3, %ymm2
vpsllq $17, %ymm3, %ymm1
vpor %ymm1, %ymm2, %ymm1
vpxor 608(%rdi), %ymm0, %ymm2
vpandn %ymm7, %ymm4, %ymm3
vpxor %ymm14, %ymm3, %ymm3
vmovdqu %ymm3, 160(%rsi)
vpandn %ymm1, %ymm7, %ymm3
vpxor %ymm4, %ymm3, %ymm3
vmovdqu %ymm3, 192(%rsi)
vpandn %ymm13, %ymm1, %ymm3
vpxor %ymm7, %ymm3, %ymm7
vmovdqu %ymm7, 224(%rsi)
vpxor %ymm5, %ymm12, %ymm7
vpxor 224(%rdi), %ymm10, %ymm5
vpandn %ymm14, %ymm13, %ymm3
vpandn %ymm4, %ymm14, %ymm14
vpxor %ymm13, %ymm14, %ymm13
vpxor %ymm1, %ymm3, %ymm14
vpxor 416(%rdi), %ymm15, %ymm3
vpsrlq $10, %ymm7, %ymm1
vmovdqu %ymm14, 256(%rsi)
vpsllq $54, %ymm7, %ymm14
vpsllq $44, %ymm2, %ymm4
vpor %ymm14, %ymm1, %ymm14
vmovdqu %ymm13, 288(%rsi)
vpsrlq $20, %ymm2, %ymm13
vpsllq $37, %ymm9, %ymm2
vpor %ymm4, %ymm13, %ymm13
vpsrlq $27, %ymm9, %ymm9
vpor %ymm2, %ymm9, %ymm9
vpandn %ymm14, %ymm13, %ymm4
vpandn %ymm9, %ymm14, %ymm1
vpxor %ymm13, %ymm1, %ymm1
vmovdqu %ymm1, 416(%rsi)
vpsrlq $22, %ymm5, %ymm2
vpsllq $42, %ymm5, %ymm5
vpxor 128(%rdi), %ymm0, %ymm1
vpor %ymm5, %ymm2, %ymm5
vpsllq $61, %ymm3, %ymm7
vpsrlq $3, %ymm3, %ymm2
vpor %ymm7, %ymm2, %ymm7
vpxor 160(%rdi), %ymm12, %ymm3
vpandn %ymm7, %ymm5, %ymm2
vpxor %ymm9, %ymm2, %ymm2
vmovdqu %ymm2, 320(%rsi)
vpandn %ymm13, %ymm7, %ymm13
vpxor %ymm7, %ymm4, %ymm2
vpxor %ymm8, %ymm15, %ymm7
vpxor 544(%rdi), %ymm10, %ymm8
vmovdqu %ymm2, 384(%rsi)
vpxor 352(%rdi), %ymm11, %ymm2
vpxor %ymm5, %ymm13, %ymm13
vpandn %ymm5, %ymm9, %ymm9
vpsrlq $36, %ymm7, %ymm5
vmovdqu %ymm13, 352(%rsi)
vpsllq $28, %ymm7, %ymm13
vpxor %ymm14, %ymm9, %ymm14
vpor %ymm13, %ymm5, %ymm13
vpsrlq $1, %ymm1, %ymm5
vpsllq $63, %ymm1, %ymm4
vmovdqu %ymm14, 448(%rsi)
vpor %ymm4, %ymm5, %ymm14
vpshufb 640(%rsi), %ymm3, %ymm4
vpandn %ymm14, %ymm13, %ymm1
vpsllq $51, %ymm8, %ymm5
vpsrlq $13, %ymm8, %ymm7
vpor %ymm5, %ymm7, %ymm3
vpsllq $46, %ymm2, %ymm9
vpsrlq $18, %ymm2, %ymm8
vpor %ymm9, %ymm8, %ymm7
vpandn %ymm13, %ymm3, %ymm8
vpxor %ymm3, %ymm1, %ymm9
vpxor %ymm7, %ymm8, %ymm8
vpandn %ymm3, %ymm7, %ymm5
vpxor 96(%rsi), %ymm9, %ymm2
vmovdqu %ymm9, 576(%rsi)
vpxor 64(%rsi), %ymm8, %ymm3
vmovdqu %ymm8, 544(%rsi)
vpandn %ymm7, %ymm4, %ymm7
vpxor %ymm4, %ymm5, %ymm5
vpandn %ymm4, %ymm14, %ymm9
vpxor 64(%rdi), %ymm10, %ymm10
vpxor %ymm14, %ymm7, %ymm14
vpxor %ymm13, %ymm9, %ymm13
vpxor 32(%rsi), %ymm5, %ymm4
vmovdqu %ymm5, 512(%rsi)
vpxor 0(%rsi), %ymm14, %ymm7
vpxor 128(%rsi), %ymm13, %ymm8
vmovdqu %ymm13, 608(%rsi)
vmovdqu %ymm14, 480(%rsi)
vpxor 480(%rdi), %ymm12, %ymm14
vpxor 256(%rdi), %ymm15, %ymm12
vpxor %ymm6, %ymm11, %ymm15
vpxor 448(%rdi), %ymm0, %ymm11
vpsllq $38, %ymm15, %ymm13
vpsrlq $26, %ymm15, %ymm15
vpor %ymm13, %ymm15, %ymm13
vpxor 256(%rsi), %ymm2, %ymm15
vpxor 224(%rsi), %ymm3, %ymm2
vpsrlq $30, %ymm10, %ymm6
vpsllq $34, %ymm10, %ymm10
vpxor 192(%rsi), %ymm4, %ymm0
vpor %ymm10, %ymm6, %ymm10
vpxor 160(%rsi), %ymm7, %ymm3
vpxor 288(%rsi), %ymm8, %ymm8
vpsllq $13, %ymm14, %ymm6
vpsrlq $37, %ymm12, %ymm4
vpsrlq $51, %ymm14, %ymm14
vpsllq $27, %ymm12, %ymm12
vpor %ymm12, %ymm4, %ymm12
vpsllq $11, %ymm11, %ymm4
vpor %ymm6, %ymm14, %ymm14
vpsrlq $53, %ymm11, %ymm11
vpandn %ymm13, %ymm14, %ymm5
vpor %ymm4, %ymm11, %ymm11
vpxor 416(%rsi), %ymm15, %ymm15
vpxor 384(%rsi), %ymm2, %ymm6
vpandn %ymm11, %ymm12, %ymm1
vpandn %ymm14, %ymm11, %ymm2
vpxor %ymm10, %ymm1, %ymm9
vpxor %ymm12, %ymm2, %ymm2
vpxor 352(%rsi), %ymm0, %ymm1
vpxor 320(%rsi), %ymm3, %ymm3
vpxor %ymm11, %ymm5, %ymm11
vpxor 448(%rsi), %ymm8, %ymm5
vpandn %ymm12, %ymm10, %ymm12
vpandn %ymm10, %ymm13, %ymm10
vpxor %ymm13, %ymm12, %ymm13
vpxor %ymm14, %ymm10, %ymm12
vpxor %ymm12, %ymm15, %ymm14
vpxor %ymm11, %ymm6, %ymm15
vpaddq %ymm14, %ymm14, %ymm10
vpsrlq $63, %ymm14, %ymm4
vpsrlq $63, %ymm15, %ymm6
vpaddq %ymm15, %ymm15, %ymm8
vpxor %ymm2, %ymm1, %ymm7
vpxor %ymm9, %ymm3, %ymm1
vpxor %ymm13, %ymm5, %ymm3
vpxor %ymm7, %ymm4, %ymm0
vpsrlq $63, %ymm7, %ymm5
vpxor %ymm10, %ymm0, %ymm10
vpxor %ymm1, %ymm6, %ymm6
vpaddq %ymm7, %ymm7, %ymm7
vpxor %ymm3, %ymm5, %ymm5
vpxor %ymm8, %ymm6, %ymm8
vpxor %ymm7, %ymm5, %ymm6
vpaddq %ymm3, %ymm3, %ymm0
vpsrlq $63, %ymm3, %ymm4
vpxor %ymm15, %ymm4, %ymm15
vpxor 192(%rsi), %ymm8, %ymm4
vpxor 384(%rsi), %ymm10, %ymm5
vpsrlq $63, %ymm1, %ymm3
vpxor %ymm0, %ymm15, %ymm15
vpxor %ymm14, %ymm3, %ymm14
vpaddq %ymm1, %ymm1, %ymm1
vpxor 0(%rsi), %ymm6, %ymm3
vpxor %ymm1, %ymm14, %ymm14
vpxor 576(%rsi), %ymm15, %ymm0
vpxor %ymm13, %ymm14, %ymm13
vpsllq $42, %ymm13, %ymm1
vpsllq $28, %ymm3, %ymm7
vpsrlq $36, %ymm3, %ymm3
vpor %ymm7, %ymm3, %ymm3
vpshufb 640(%rsi), %ymm4, %ymm4
vpsllq $7, %ymm5, %ymm7
vpsrlq $57, %ymm5, %ymm5
vpor %ymm7, %ymm5, %ymm5
vpsllq $49, %ymm0, %ymm7
vpsrlq $15, %ymm0, %ymm0
vpor %ymm7, %ymm0, %ymm0
vpsrlq $22, %ymm13, %ymm13
vpor %ymm1, %ymm13, %ymm13
vpxor 96(%rsi), %ymm15, %ymm7
vpandn %ymm0, %ymm5, %ymm1
vpxor %ymm4, %ymm1, %ymm1
vmovdqu %ymm1, 32(%rdi)
vpandn %ymm13, %ymm0, %ymm1
vpxor %ymm5, %ymm1, %ymm1
vmovdqu %ymm1, 64(%rdi)
vpandn %ymm3, %ymm13, %ymm1
vpxor %ymm0, %ymm1, %ymm1
vmovdqu %ymm1, 96(%rdi)
vpandn %ymm5, %ymm4, %ymm5
vpxor 288(%rsi), %ymm14, %ymm0
vpandn %ymm4, %ymm3, %ymm1
vpxor %ymm3, %ymm5, %ymm5
vpxor %ymm13, %ymm1, %ymm13
vmovdqu 32(%rdx), %ymm3
vpshufb 672(%rsi), %ymm7, %ymm4
vmovdqu %ymm13, 128(%rdi)
vpxor 320(%rsi), %ymm6, %ymm13
vpxor %ymm11, %ymm10, %ymm11
vpxor 512(%rsi), %ymm8, %ymm1
vpxor %ymm3, %ymm5, %ymm5
vpshufb 736(%rsi), %ymm0, %ymm0
vpsrlq $39, %ymm11, %ymm7
vmovdqu %ymm5, 0(%rdi)
vpsllq $25, %ymm11, %ymm11
vpxor 32(%rsi), %ymm8, %ymm5
vpor %ymm11, %ymm7, %ymm11
vpsrlq $55, %ymm1, %ymm7
vpsllq $31, %ymm13, %ymm3
vpsrlq $33, %ymm13, %ymm13
vpor %ymm3, %ymm13, %ymm13
vpsllq $9, %ymm1, %ymm1
vpor %ymm1, %ymm7, %ymm1
vpxor 608(%rsi), %ymm14, %ymm3
vpandn %ymm13, %ymm0, %ymm7
vpxor %ymm4, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rdi)
vpandn %ymm1, %ymm13, %ymm7
vpxor %ymm0, %ymm7, %ymm7
vmovdqu %ymm7, 192(%rdi)
vpandn %ymm11, %ymm1, %ymm7
vpxor %ymm13, %ymm7, %ymm13
vmovdqu %ymm13, 224(%rdi)
vpandn %ymm0, %ymm4, %ymm13
vpandn %ymm4, %ymm11, %ymm0
vpxor %ymm9, %ymm6, %ymm9
vpxor 416(%rsi), %ymm15, %ymm4
vpxor %ymm11, %ymm13, %ymm13
vpxor %ymm1, %ymm0, %ymm11
vpxor 224(%rsi), %ymm10, %ymm7
vpsllq $29, %ymm5, %ymm0
vmovdqu %ymm13, 288(%rdi)
vpsrlq $35, %ymm5, %ymm13
vpsllq $36, %ymm3, %ymm1
vmovdqu %ymm11, 256(%rdi)
vpor %ymm0, %ymm13, %ymm13
vpsrlq $28, %ymm3, %ymm11
vpsrlq $18, %ymm9, %ymm0
vpor %ymm1, %ymm11, %ymm11
vpsllq $46, %ymm9, %ymm5
vpor %ymm5, %ymm0, %ymm3
vpandn %ymm13, %ymm3, %ymm9
vpandn %ymm3, %ymm11, %ymm1
vpxor %ymm11, %ymm9, %ymm5
vmovdqu %ymm5, 416(%rdi)
vpsrlq $11, %ymm4, %ymm9
vpsllq $53, %ymm4, %ymm5
vpor %ymm5, %ymm9, %ymm0
vpsrlq $30, %ymm7, %ymm9
vpsllq $34, %ymm7, %ymm7
vpxor 128(%rsi), %ymm14, %ymm5
vpor %ymm7, %ymm9, %ymm4
vpxor %ymm12, %ymm15, %ymm12
vpxor 544(%rsi), %ymm10, %ymm7
vpandn %ymm0, %ymm4, %ymm9
vpxor %ymm13, %ymm9, %ymm9
vmovdqu %ymm9, 320(%rdi)
vpandn %ymm11, %ymm0, %ymm11
vpxor %ymm0, %ymm1, %ymm0
vpxor 352(%rsi), %ymm8, %ymm1
vmovdqu %ymm0, 384(%rdi)
vpxor 160(%rsi), %ymm6, %ymm9
vpxor %ymm4, %ymm11, %ymm11
vpandn %ymm4, %ymm13, %ymm13
vpsllq $20, %ymm12, %ymm0
vmovdqu %ymm11, 352(%rdi)
vpsrlq $44, %ymm12, %ymm11
vpxor %ymm3, %ymm13, %ymm13
vpor %ymm0, %ymm11, %ymm11
vmovdqu %ymm13, 448(%rdi)
vpsrlq $9, %ymm5, %ymm12
vpsllq $55, %ymm5, %ymm13
vpor %ymm13, %ymm12, %ymm13
vpsllq $43, %ymm7, %ymm12
vpsrlq $21, %ymm7, %ymm5
vpor %ymm12, %ymm5, %ymm12
vpandn %ymm13, %ymm11, %ymm4
vpxor %ymm12, %ymm4, %ymm5
vpandn %ymm11, %ymm12, %ymm0
vpsllq $38, %ymm1, %ymm3
vpsrlq $26, %ymm1, %ymm7
vpxor 96(%rdi), %ymm5, %ymm1
vmovdqu %ymm5, 576(%rdi)
vpor %ymm3, %ymm7, %ymm4
vpandn %ymm9, %ymm13, %ymm3
vpxor %ymm11, %ymm3, %ymm11
vpandn %ymm12, %ymm4, %ymm12
vpxor %ymm4, %ymm0, %ymm7
vpandn %ymm4, %ymm9, %ymm4
vpxor %ymm13, %ymm4, %ymm13
vpxor %ymm9, %ymm12, %ymm12
vpxor 64(%rdi), %ymm7, %ymm9
vpxor 128(%rdi), %ymm11, %ymm0
vmovdqu %ymm7, 544(%rdi)
vpxor 32(%rdi), %ymm12, %ymm5
vpxor 0(%rdi), %ymm13, %ymm4
vmovdqu %ymm12, 512(%rdi)
vpxor 64(%rsi), %ymm10, %ymm7
vmovdqu %ymm13, 480(%rdi)
vpxor 448(%rsi), %ymm14, %ymm12
vpxor 480(%rsi), %ymm6, %ymm14
vpxor 256(%rsi), %ymm15, %ymm6
vmovdqu %ymm11, 608(%rdi)
vpxor %ymm2, %ymm8, %ymm11
vpsrlq $34, %ymm11, %ymm10
vpsllq $30, %ymm11, %ymm13
vpxor 256(%rdi), %ymm1, %ymm15
vpor %ymm13, %ymm10, %ymm10
vpxor 288(%rdi), %ymm0, %ymm13
vpxor 224(%rdi), %ymm9, %ymm11
vpxor 192(%rdi), %ymm5, %ymm8
vpxor 160(%rdi), %ymm4, %ymm2
vpsrlq $61, %ymm12, %ymm0
vpsllq $3, %ymm12, %ymm12
vpsrlq $45, %ymm6, %ymm1
vpor %ymm12, %ymm0, %ymm12
vpsllq $5, %ymm14, %ymm4
vpsllq $19, %ymm6, %ymm5
vpsrlq $59, %ymm14, %ymm14
vpxor 416(%rdi), %ymm15, %ymm15
vpor %ymm4, %ymm14, %ymm14
vpsrlq $38, %ymm7, %ymm9
vpor %ymm5, %ymm1, %ymm3
vpsllq $26, %ymm7, %ymm0
vpandn %ymm14, %ymm12, %ymm6
vpandn %ymm12, %ymm3, %ymm7
vpandn %ymm10, %ymm14, %ymm4
vpor %ymm0, %ymm9, %ymm9
vpxor %ymm3, %ymm6, %ymm6
vpxor 384(%rdi), %ymm11, %ymm11
vpxor 448(%rdi), %ymm13, %ymm13
vpxor %ymm9, %ymm7, %ymm5
vpxor 320(%rdi), %ymm2, %ymm0
vpxor 352(%rdi), %ymm8, %ymm1
vpxor %ymm12, %ymm4, %ymm7
vpandn %ymm3, %ymm9, %ymm12
vpandn %ymm9, %ymm10, %ymm3
vpxor %ymm10, %ymm12, %ymm9
vpxor %ymm14, %ymm3, %ymm8
vpxor %ymm8, %ymm15, %ymm3
vpxor %ymm7, %ymm11, %ymm2
vpxor %ymm9, %ymm13, %ymm4
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm5, %ymm0, %ymm0
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kH_20_1
.p2align 4
kH_20_1:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
movabs $361417177238079238, %rax
vmovq %rax, %xmm0
movabs $940138559942692622, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 704(%rsi)
movabs $72065316473275138, %rax
vmovq %rax, %xmm0
movabs $650786699177888522, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 736(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm4, %ymm14
vpsrlq $63, %ymm3, %ymm15
vpaddq %ymm4, %ymm4, %ymm10
vpaddq %ymm2, %ymm2, %ymm13
vpxor %ymm2, %ymm14, %ymm14
vpsrlq $63, %ymm2, %ymm12
vpxor %ymm1, %ymm15, %ymm11
vpsrlq $63, %ymm1, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vpxor %ymm10, %ymm14, %ymm10
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm0, %ymm12, %ymm12
vpxor %ymm14, %ymm15, %ymm15
vpxor %ymm13, %ymm12, %ymm14
vpsrlq $63, %ymm0, %ymm13
vpaddq %ymm0, %ymm0, %ymm12
vpxor %ymm3, %ymm13, %ymm13
vpaddq %ymm3, %ymm3, %ymm0
vpxor 576(%rdi), %ymm10, %ymm4
vpxor 0(%rdi), %ymm15, %ymm1
vpxor %ymm0, %ymm11, %ymm11
vpxor %ymm12, %ymm13, %ymm12
vpxor 192(%rdi), %ymm14, %ymm13
vpxor %ymm9, %ymm12, %ymm3
vpxor 384(%rdi), %ymm11, %ymm9
vpsrlq $28, %ymm1, %ymm2
vpsllq $36, %ymm1, %ymm1
vpor %ymm1, %ymm2, %ymm2
vpshufb 704(%rsi), %ymm13, %ymm13
vpsrlq $14, %ymm3, %ymm0
vpsllq $15, %ymm9, %ymm1
vpsrlq $49, %ymm9, %ymm9
vpor %ymm1, %ymm9, %ymm1
vpsllq $57, %ymm4, %ymm9
vpsrlq $7, %ymm4, %ymm4
vpor %ymm9, %ymm4, %ymm4
vpsllq $50, %ymm3, %ymm3
vpor %ymm3, %ymm0, %ymm3
vpxor 288(%rdi), %ymm12, %ymm9
vpandn %ymm4, %ymm1, %ymm0
vpxor %ymm13, %ymm0, %ymm0
vmovdqu %ymm0, 32(%rsi)
vpandn %ymm3, %ymm4, %ymm0
vpxor %ymm1, %ymm0, %ymm0
vmovdqu %ymm0, 64(%rsi)
vpandn %ymm2, %ymm3, %ymm0
vpxor %ymm4, %ymm0, %ymm4
vmovdqu %ymm4, 96(%rsi)
vpxor %ymm7, %ymm11, %ymm7
vpandn %ymm1, %ymm13, %ymm1
vpshufb 672(%rsi), %ymm9, %ymm0
vpandn %ymm13, %ymm2, %ymm13
vpxor %ymm2, %ymm1, %ymm2
vpxor %ymm3, %ymm13, %ymm13
vpxor 512(%rdi), %ymm14, %ymm4
vpxor 320(%rdi), %ymm15, %ymm9
vmovdqu %ymm13, 128(%rsi)
vpsrlq $31, %ymm7, %ymm13
vpsllq $33, %ymm7, %ymm3
vpxor 96(%rdi), %ymm10, %ymm7
vmovdqu (%rdx), %ymm1
vpor %ymm3, %ymm13, %ymm13
vpxor %ymm1, %ymm2, %ymm3
vpsrlq $47, %ymm4, %ymm1
vmovdqu %ymm3, 0(%rsi)
vpsllq $17, %ymm4, %ymm3
vpsllq $39, %ymm9, %ymm2
vpor %ymm3, %ymm1, %ymm1
vpsrlq $25, %ymm9, %ymm9
vpandn %ymm7, %ymm13, %ymm3
vpor %ymm2, %ymm9, %ymm9
vpxor %ymm1, %ymm3, %ymm4
vpxor 32(%rdi), %ymm14, %ymm3
vmovdqu %ymm4, 256(%rsi)
vpxor 224(%rdi), %ymm11, %ymm2
vpandn %ymm9, %ymm0, %ymm4
vpxor %ymm7, %ymm4, %ymm4
vmovdqu %ymm4, 160(%rsi)
vpandn %ymm1, %ymm9, %ymm4
vpxor %ymm0, %ymm4, %ymm4
vpandn %ymm0, %ymm7, %ymm7
vmovdqu %ymm4, 192(%rsi)
vpandn %ymm13, %ymm1, %ymm0
vpxor %ymm13, %ymm7, %ymm13
vpxor 416(%rdi), %ymm10, %ymm4
vpsrlq $27, %ymm3, %ymm1
vpxor %ymm9, %ymm0, %ymm9
vmovdqu %ymm13, 288(%rsi)
vpsllq $37, %ymm3, %ymm13
vpxor 608(%rdi), %ymm12, %ymm0
vpsllq $42, %ymm2, %ymm3
vpor %ymm13, %ymm1, %ymm13
vmovdqu %ymm9, 224(%rsi)
vpxor %ymm5, %ymm15, %ymm1
vpsrlq $22, %ymm2, %ymm7
vpsrlq $3, %ymm4, %ymm9
vpor %ymm3, %ymm7, %ymm2
vpsllq $61, %ymm4, %ymm5
vpsllq $54, %ymm1, %ymm3
vpor %ymm5, %ymm9, %ymm4
vpsrlq $10, %ymm1, %ymm1
vpsrlq $20, %ymm0, %ymm9
vpandn %ymm2, %ymm13, %ymm5
vpor %ymm3, %ymm1, %ymm3
vpsllq $44, %ymm0, %ymm1
vpandn %ymm4, %ymm2, %ymm7
vpor %ymm1, %ymm9, %ymm1
vpxor %ymm13, %ymm7, %ymm7
vpandn %ymm13, %ymm3, %ymm13
vpxor %ymm3, %ymm5, %ymm0
vmovdqu %ymm7, 320(%rsi)
vpandn %ymm3, %ymm1, %ymm7
vpxor %ymm1, %ymm13, %ymm13
vpandn %ymm1, %ymm4, %ymm3
vpxor 128(%rdi), %ymm12, %ymm5
vpxor %ymm4, %ymm7, %ymm4
vpxor %ymm2, %ymm3, %ymm1
vmovdqu %ymm13, 416(%rsi)
vpxor 160(%rdi), %ymm15, %ymm13
vpxor 352(%rdi), %ymm14, %ymm9
vmovdqu %ymm4, 384(%rsi)
vpsllq $63, %ymm5, %ymm4
vpsrlq $1, %ymm5, %ymm7
vpor %ymm4, %ymm7, %ymm4
vmovdqu %ymm0, 448(%rsi)
vpsllq $46, %ymm9, %ymm7
vpshufb 640(%rsi), %ymm13, %ymm13
vpsrlq $18, %ymm9, %ymm2
vpor %ymm7, %ymm2, %ymm2
vmovdqu %ymm1, 352(%rsi)
vpxor 544(%rdi), %ymm11, %ymm3
vpxor %ymm8, %ymm10, %ymm5
vpsllq $28, %ymm5, %ymm9
vpsrlq $36, %ymm5, %ymm8
vpandn %ymm2, %ymm13, %ymm7
vpandn %ymm13, %ymm4, %ymm0
vpor %ymm9, %ymm8, %ymm8
vpxor %ymm4, %ymm7, %ymm5
vpsllq $51, %ymm3, %ymm7
vpsrlq $13, %ymm3, %ymm1
vpor %ymm7, %ymm1, %ymm3
vpandn %ymm4, %ymm8, %ymm7
vpxor %ymm8, %ymm0, %ymm1
vpxor 0(%rsi), %ymm5, %ymm4
vmovdqu %ymm5, 480(%rsi)
vpandn %ymm8, %ymm3, %ymm5
vpxor %ymm3, %ymm7, %ymm9
vpandn %ymm3, %ymm2, %ymm7
vpxor 128(%rsi), %ymm1, %ymm3
vmovdqu %ymm1, 608(%rsi)
vpxor %ymm2, %ymm5, %ymm2
vpxor %ymm13, %ymm7, %ymm13
vpxor 96(%rsi), %ymm9, %ymm1
vpxor 160(%rsi), %ymm4, %ymm7
vmovdqu %ymm9, 576(%rsi)
vpxor 64(%rsi), %ymm2, %ymm8
vpxor 288(%rsi), %ymm3, %ymm9
vmovdqu %ymm13, 512(%rsi)
vpxor 32(%rsi), %ymm13, %ymm13
vpxor 256(%rsi), %ymm1, %ymm3
vmovdqu %ymm2, 544(%rsi)
vpxor 64(%rdi), %ymm11, %ymm11
vpxor 448(%rdi), %ymm12, %ymm12
vpxor 256(%rdi), %ymm10, %ymm10
vpxor 224(%rsi), %ymm8, %ymm0
vpsllq $34, %ymm11, %ymm2
vpsrlq $30, %ymm11, %ymm11
vpxor 192(%rsi), %ymm13, %ymm13
vpxor 480(%rdi), %ymm15, %ymm15
vpor %ymm2, %ymm11, %ymm11
vpsllq $27, %ymm10, %ymm2
vpsrlq $37, %ymm10, %ymm10
vpxor 416(%rsi), %ymm3, %ymm1
vpor %ymm2, %ymm10, %ymm10
vpsrlq $51, %ymm15, %ymm5
vpsllq $13, %ymm15, %ymm15
vpxor 384(%rsi), %ymm0, %ymm2
vpxor 448(%rsi), %ymm9, %ymm9
vpxor 320(%rsi), %ymm7, %ymm3
vpor %ymm15, %ymm5, %ymm15
vpsllq $11, %ymm12, %ymm0
vpsrlq $53, %ymm12, %ymm12
vpxor 352(%rsi), %ymm13, %ymm13
vpxor %ymm6, %ymm14, %ymm14
vpandn %ymm10, %ymm11, %ymm7
vpor %ymm0, %ymm12, %ymm12
vpsrlq $26, %ymm14, %ymm5
vpsllq $38, %ymm14, %ymm14
vpor %ymm14, %ymm5, %ymm14
vpandn %ymm15, %ymm12, %ymm5
vpandn %ymm12, %ymm10, %ymm6
vpxor %ymm10, %ymm5, %ymm10
vpxor %ymm11, %ymm6, %ymm4
vpandn %ymm11, %ymm14, %ymm11
vpxor %ymm14, %ymm7, %ymm8
vpandn %ymm14, %ymm15, %ymm14
vpxor %ymm15, %ymm11, %ymm15
vpxor %ymm8, %ymm9, %ymm11
vpxor %ymm10, %ymm13, %ymm13
vpxor %ymm12, %ymm14, %ymm14
vpxor %ymm15, %ymm1, %ymm12
vpxor %ymm4, %ymm3, %ymm7
vpsrlq $63, %ymm11, %ymm6
vpxor %ymm14, %ymm2, %ymm3
vpsrlq $63, %ymm12, %ymm2
vpsrlq $63, %ymm13, %ymm1
vpaddq %ymm12, %ymm12, %ymm5
vpxor %ymm13, %ymm2, %ymm2
vpaddq %ymm13, %ymm13, %ymm13
vpxor %ymm11, %ymm1, %ymm0
vpxor %ymm3, %ymm6, %ymm1
vpxor %ymm5, %ymm2, %ymm6
vpxor %ymm13, %ymm0, %ymm13
vpaddq %ymm11, %ymm11, %ymm11
vpsrlq $63, %ymm3, %ymm9
vpxor %ymm11, %ymm1, %ymm0
vpxor %ymm7, %ymm9, %ymm11
vpaddq %ymm3, %ymm3, %ymm1
vpsrlq $63, %ymm7, %ymm5
vpxor %ymm1, %ymm11, %ymm11
vpxor %ymm12, %ymm5, %ymm12
vpxor 384(%rsi), %ymm6, %ymm1
vpaddq %ymm7, %ymm7, %ymm7
vpxor %ymm7, %ymm12, %ymm12
vpxor 192(%rsi), %ymm11, %ymm3
vpxor 0(%rsi), %ymm13, %ymm2
vpxor %ymm8, %ymm12, %ymm7
vpxor 576(%rsi), %ymm0, %ymm8
vpsrlq $57, %ymm1, %ymm5
vpsllq $28, %ymm2, %ymm9
vpsrlq $36, %ymm2, %ymm2
vpor %ymm9, %ymm2, %ymm9
vpshufb 640(%rsi), %ymm3, %ymm2
vpsllq $7, %ymm1, %ymm3
vpor %ymm3, %ymm5, %ymm3
vpsrlq $15, %ymm8, %ymm1
vpsllq $49, %ymm8, %ymm5
vpor %ymm5, %ymm1, %ymm1
vpsllq $42, %ymm7, %ymm5
vpsrlq $22, %ymm7, %ymm7
vpor %ymm5, %ymm7, %ymm8
vpxor 288(%rsi), %ymm12, %ymm5
vpandn %ymm1, %ymm3, %ymm7
vpxor %ymm2, %ymm7, %ymm7
vmovdqu %ymm7, 32(%rdi)
vpandn %ymm8, %ymm1, %ymm7
vpxor %ymm3, %ymm7, %ymm7
vmovdqu %ymm7, 64(%rdi)
vpandn %ymm9, %ymm8, %ymm7
vpxor %ymm1, %ymm7, %ymm1
vmovdqu %ymm1, 96(%rdi)
vpandn %ymm3, %ymm2, %ymm3
vpshufb 736(%rsi), %ymm5, %ymm7
vpandn %ymm2, %ymm9, %ymm2
vpxor %ymm14, %ymm6, %ymm14
vpxor %ymm9, %ymm3, %ymm5
vpxor %ymm8, %ymm2, %ymm8
vpxor 320(%rsi), %ymm13, %ymm1
vpxor 96(%rsi), %ymm0, %ymm9
vmovdqu %ymm8, 128(%rdi)
vpxor 512(%rsi), %ymm11, %ymm3
vmovdqu 32(%rdx), %ymm8
vpxor %ymm8, %ymm5, %ymm5
vpshufb 672(%rsi), %ymm9, %ymm8
vpsllq $25, %ymm14, %ymm2
vmovdqu %ymm5, 0(%rdi)
vpsrlq $39, %ymm14, %ymm14
vpsllq $31, %ymm1, %ymm5
vpor %ymm2, %ymm14, %ymm14
vpsrlq $33, %ymm1, %ymm1
vpsrlq $55, %ymm3, %ymm9
vpor %ymm5, %ymm1, %ymm1
vpsllq $9, %ymm3, %ymm2
vpandn %ymm8, %ymm14, %ymm5
vpor %ymm2, %ymm9, %ymm2
vpxor 32(%rsi), %ymm11, %ymm3
vpandn %ymm1, %ymm7, %ymm9
vpxor %ymm8, %ymm9, %ymm9
vmovdqu %ymm9, 160(%rdi)
vpandn %ymm2, %ymm1, %ymm9
vpxor %ymm7, %ymm9, %ymm9
vpandn %ymm7, %ymm8, %ymm8
vmovdqu %ymm9, 192(%rdi)
vpxor %ymm14, %ymm8, %ymm8
vpandn %ymm14, %ymm2, %ymm14
vpxor %ymm2, %ymm5, %ymm9
vpxor 224(%rsi), %ymm6, %ymm7
vpxor %ymm1, %ymm14, %ymm14
vmovdqu %ymm9, 256(%rdi)
vpxor 608(%rsi), %ymm12, %ymm1
vpxor 416(%rsi), %ymm0, %ymm9
vpsrlq $35, %ymm3, %ymm2
vmovdqu %ymm14, 224(%rdi)
vpxor %ymm4, %ymm13, %ymm14
vpsllq $29, %ymm3, %ymm5
vpsllq $34, %ymm7, %ymm4
vpor %ymm5, %ymm2, %ymm5
vmovdqu %ymm8, 288(%rdi)
vpsrlq $30, %ymm7, %ymm2
vpsrlq $11, %ymm9, %ymm8
vpor %ymm4, %ymm2, %ymm4
vpsllq $53, %ymm9, %ymm2
vpsllq $46, %ymm14, %ymm9
vpor %ymm2, %ymm8, %ymm7
vpsrlq $18, %ymm14, %ymm14
vpsllq $36, %ymm1, %ymm2
vpandn %ymm4, %ymm5, %ymm8
vpor %ymm9, %ymm14, %ymm14
vpsrlq $28, %ymm1, %ymm1
vpandn %ymm7, %ymm4, %ymm3
vpor %ymm2, %ymm1, %ymm2
vpxor %ymm5, %ymm3, %ymm9
vpandn %ymm5, %ymm14, %ymm5
vpxor %ymm14, %ymm8, %ymm8
vmovdqu %ymm9, 320(%rdi)
vpandn %ymm14, %ymm2, %ymm14
vpxor %ymm2, %ymm5, %ymm9
vpandn %ymm2, %ymm7, %ymm2
vpxor 352(%rsi), %ymm11, %ymm1
vpxor %ymm4, %ymm2, %ymm2
vpxor %ymm7, %ymm14, %ymm14
vmovdqu %ymm8, 448(%rdi)
vpxor 128(%rsi), %ymm12, %ymm7
vpxor 544(%rsi), %ymm6, %ymm5
vmovdqu %ymm9, 416(%rdi)
vpsllq $38, %ymm1, %ymm8
vpsrlq $26, %ymm1, %ymm9
vpxor 160(%rsi), %ymm13, %ymm1
vpor %ymm8, %ymm9, %ymm8
vmovdqu %ymm2, 352(%rdi)
vpsrlq $21, %ymm5, %ymm4
vpsllq $43, %ymm5, %ymm9
vpor %ymm9, %ymm4, %ymm9
vmovdqu %ymm14, 384(%rdi)
vpxor %ymm15, %ymm0, %ymm14
vpsllq $55, %ymm7, %ymm15
vpsrlq $9, %ymm7, %ymm2
vpor %ymm15, %ymm2, %ymm15
vpsrlq $44, %ymm14, %ymm5
vpsllq $20, %ymm14, %ymm14
vpandn %ymm8, %ymm1, %ymm3
vpor %ymm14, %ymm5, %ymm14
vpxor %ymm15, %ymm3, %ymm5
vpandn %ymm9, %ymm8, %ymm3
vpandn %ymm1, %ymm15, %ymm7
vpxor %ymm1, %ymm3, %ymm1
vpandn %ymm15, %ymm14, %ymm15
vpxor %ymm14, %ymm7, %ymm2
vpandn %ymm14, %ymm9, %ymm14
vmovdqu %ymm5, 480(%rdi)
vpxor %ymm9, %ymm15, %ymm15
vpxor %ymm8, %ymm14, %ymm14
vpxor 32(%rdi), %ymm1, %ymm7
vpxor 0(%rdi), %ymm5, %ymm9
vmovdqu %ymm1, 512(%rdi)
vpxor 64(%rdi), %ymm14, %ymm3
vpxor 96(%rdi), %ymm15, %ymm5
vmovdqu %ymm15, 576(%rdi)
vpxor 192(%rdi), %ymm7, %ymm15
vpxor 160(%rdi), %ymm9, %ymm9
vmovdqu %ymm14, 544(%rdi)
vpxor 64(%rsi), %ymm6, %ymm14
vpxor 128(%rdi), %ymm2, %ymm7
vmovdqu %ymm2, 608(%rdi)
vpxor 448(%rsi), %ymm12, %ymm12
vpxor 256(%rsi), %ymm0, %ymm4
vpxor 288(%rdi), %ymm7, %ymm0
vpxor 224(%rdi), %ymm3, %ymm2
vpsllq $26, %ymm14, %ymm1
vpsrlq $38, %ymm14, %ymm14
vpor %ymm1, %ymm14, %ymm14
vpxor 480(%rsi), %ymm13, %ymm13
vpsllq $19, %ymm4, %ymm3
vpxor 256(%rdi), %ymm5, %ymm6
vpsrlq $45, %ymm4, %ymm8
vpxor 448(%rdi), %ymm0, %ymm7
vpxor 384(%rdi), %ymm2, %ymm2
vpsrlq $61, %ymm12, %ymm5
vpor %ymm3, %ymm8, %ymm4
vpsllq $3, %ymm12, %ymm12
vpxor 320(%rdi), %ymm9, %ymm0
vpxor 352(%rdi), %ymm15, %ymm15
vpxor %ymm10, %ymm11, %ymm11
vpsrlq $59, %ymm13, %ymm10
vpor %ymm12, %ymm5, %ymm12
vpsllq $5, %ymm13, %ymm13
vpsllq $30, %ymm11, %ymm8
vpor %ymm13, %ymm10, %ymm10
vpxor 416(%rdi), %ymm6, %ymm13
vpsrlq $34, %ymm11, %ymm11
vpor %ymm8, %ymm11, %ymm11
vpandn %ymm10, %ymm12, %ymm6
vpandn %ymm12, %ymm4, %ymm5
vpandn %ymm4, %ymm14, %ymm3
vpxor %ymm4, %ymm6, %ymm6
vpxor %ymm11, %ymm3, %ymm9
vpxor %ymm14, %ymm5, %ymm5
vpandn %ymm14, %ymm11, %ymm14
vpandn %ymm11, %ymm10, %ymm11
vpxor %ymm10, %ymm14, %ymm8
vpxor %ymm6, %ymm15, %ymm1
vpxor %ymm9, %ymm7, %ymm4
vpxor %ymm12, %ymm11, %ymm7
vpxor %ymm8, %ymm13, %ymm3
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm7, %ymm2, %ymm2
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kH_30_1
.p2align 4
kH_30_1:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
movabs $361417177238079238, %rax
vmovq %rax, %xmm0
movabs $940138559942692622, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 704(%rsi)
movabs $72065316473275138, %rax
vmovq %rax, %xmm0
movabs $650786699177888522, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 736(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm1, %ymm10
vpsrlq $63, %ymm2, %ymm12
vpaddq %ymm2, %ymm2, %ymm14
vpaddq %ymm3, %ymm3, %ymm15
vpxor %ymm0, %ymm12, %ymm13
vpxor %ymm4, %ymm10, %ymm11
vpsrlq $63, %ymm3, %ymm10
vpaddq %ymm1, %ymm1, %ymm12
vpxor %ymm1, %ymm10, %ymm10
vpxor %ymm14, %ymm13, %ymm14
vpxor %ymm12, %ymm11, %ymm12
vpsrlq $63, %ymm4, %ymm13
vpxor %ymm15, %ymm10, %ymm10
vpxor %ymm2, %ymm13, %ymm11
vpaddq %ymm4, %ymm4, %ymm13
vpsrlq $63, %ymm0, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vpxor %ymm13, %ymm11, %ymm13
vpxor 384(%rdi), %ymm10, %ymm11
vpaddq %ymm0, %ymm0, %ymm1
vpxor %ymm1, %ymm15, %ymm15
vpxor 576(%rdi), %ymm13, %ymm3
vpxor 0(%rdi), %ymm12, %ymm2
vpxor %ymm9, %ymm15, %ymm4
vpxor 192(%rdi), %ymm14, %ymm1
vpsllq $15, %ymm11, %ymm0
vpsllq $36, %ymm2, %ymm9
vpsrlq $28, %ymm2, %ymm2
vpor %ymm9, %ymm2, %ymm9
vpshufb 704(%rsi), %ymm1, %ymm2
vpsrlq $49, %ymm11, %ymm11
vpor %ymm0, %ymm11, %ymm11
vpsllq $57, %ymm3, %ymm1
vpsrlq $7, %ymm3, %ymm3
vpor %ymm1, %ymm3, %ymm1
vpsllq $50, %ymm4, %ymm3
vpsrlq $14, %ymm4, %ymm0
vpor %ymm3, %ymm0, %ymm0
vpxor %ymm7, %ymm10, %ymm4
vpxor 288(%rdi), %ymm15, %ymm3
vpandn %ymm1, %ymm11, %ymm7
vpxor %ymm2, %ymm7, %ymm7
vmovdqu %ymm7, 32(%rsi)
vpandn %ymm0, %ymm1, %ymm7
vpxor %ymm11, %ymm7, %ymm7
vmovdqu %ymm7, 64(%rsi)
vpandn %ymm9, %ymm0, %ymm7
vpxor %ymm1, %ymm7, %ymm1
vmovdqu %ymm1, 96(%rsi)
vpandn %ymm11, %ymm2, %ymm11
vpandn %ymm2, %ymm9, %ymm7
vpshufb 672(%rsi), %ymm3, %ymm2
vpxor 512(%rdi), %ymm14, %ymm3
vpxor %ymm0, %ymm7, %ymm0
vpxor %ymm9, %ymm11, %ymm11
vpxor 320(%rdi), %ymm12, %ymm1
vpsllq $33, %ymm4, %ymm7
vmovdqu %ymm0, 128(%rsi)
vpsrlq $31, %ymm4, %ymm4
vmovdqu (%rdx), %ymm0
vpor %ymm7, %ymm4, %ymm9
vpxor %ymm0, %ymm11, %ymm11
vpsrlq $47, %ymm3, %ymm4
vpsllq $17, %ymm3, %ymm3
vpor %ymm3, %ymm4, %ymm4
vmovdqu %ymm11, 0(%rsi)
vpsrlq $25, %ymm1, %ymm11
vpsllq $39, %ymm1, %ymm7
vpxor 96(%rdi), %ymm13, %ymm0
vpor %ymm7, %ymm11, %ymm11
vpxor 608(%rdi), %ymm15, %ymm1
vpxor 416(%rdi), %ymm13, %ymm7
vpandn %ymm11, %ymm2, %ymm3
vpxor %ymm0, %ymm3, %ymm3
vmovdqu %ymm3, 160(%rsi)
vpandn %ymm4, %ymm11, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vmovdqu %ymm3, 192(%rsi)
vpandn %ymm9, %ymm4, %ymm3
vpxor %ymm11, %ymm3, %ymm11
vmovdqu %ymm11, 224(%rsi)
vpxor %ymm5, %ymm12, %ymm11
vpandn %ymm2, %ymm0, %ymm2
vpandn %ymm0, %ymm9, %ymm5
vpxor 32(%rdi), %ymm14, %ymm0
vpxor %ymm9, %ymm2, %ymm9
vpxor %ymm4, %ymm5, %ymm2
vpsrlq $20, %ymm1, %ymm3
vpsllq $44, %ymm1, %ymm4
vpor %ymm4, %ymm3, %ymm1
vmovdqu %ymm2, 256(%rsi)
vpsllq $54, %ymm11, %ymm4
vpsrlq $10, %ymm11, %ymm11
vpxor 224(%rdi), %ymm10, %ymm2
vpor %ymm4, %ymm11, %ymm11
vmovdqu %ymm9, 288(%rsi)
vpsllq $37, %ymm0, %ymm4
vpsrlq $27, %ymm0, %ymm0
vpor %ymm4, %ymm0, %ymm0
vpsrlq $3, %ymm7, %ymm9
vpsllq $61, %ymm7, %ymm3
vpandn %ymm11, %ymm1, %ymm5
vpor %ymm3, %ymm9, %ymm7
vpsrlq $22, %ymm2, %ymm9
vpsllq $42, %ymm2, %ymm4
vpxor 128(%rdi), %ymm15, %ymm3
vpor %ymm4, %ymm9, %ymm2
vpxor %ymm8, %ymm13, %ymm8
vpxor %ymm7, %ymm5, %ymm5
vpxor 544(%rdi), %ymm10, %ymm9
vmovdqu %ymm5, 384(%rsi)
vpxor 352(%rdi), %ymm14, %ymm5
vpandn %ymm7, %ymm2, %ymm4
vpxor %ymm0, %ymm4, %ymm4
vmovdqu %ymm4, 320(%rsi)
vpandn %ymm1, %ymm7, %ymm7
vpxor %ymm2, %ymm7, %ymm4
vmovdqu %ymm4, 352(%rsi)
vpandn %ymm2, %ymm0, %ymm7
vpandn %ymm0, %ymm11, %ymm2
vpxor 160(%rdi), %ymm12, %ymm0
vpxor %ymm1, %ymm2, %ymm2
vpxor %ymm11, %ymm7, %ymm11
vpsrlq $13, %ymm9, %ymm1
vpsllq $51, %ymm9, %ymm7
vpor %ymm7, %ymm1, %ymm4
vmovdqu %ymm2, 416(%rsi)
vpshufb 640(%rsi), %ymm0, %ymm0
vpsrlq $1, %ymm3, %ymm9
vpsllq $63, %ymm3, %ymm1
vpor %ymm1, %ymm9, %ymm7
vmovdqu %ymm11, 448(%rsi)
vpsllq $28, %ymm8, %ymm11
vpsrlq $36, %ymm8, %ymm2
vpor %ymm11, %ymm2, %ymm11
vpsrlq $18, %ymm5, %ymm9
vpsllq $46, %ymm5, %ymm1
vpandn %ymm0, %ymm7, %ymm5
vpor %ymm1, %ymm9, %ymm2
vpxor %ymm11, %ymm5, %ymm8
vpandn %ymm7, %ymm11, %ymm9
vpandn %ymm11, %ymm4, %ymm11
vpxor %ymm4, %ymm9, %ymm9
vpxor %ymm2, %ymm11, %ymm11
vpandn %ymm4, %ymm2, %ymm5
vpandn %ymm2, %ymm0, %ymm4
vmovdqu %ymm8, 608(%rsi)
vpxor %ymm7, %ymm4, %ymm7
vpxor %ymm0, %ymm5, %ymm4
vpxor 64(%rdi), %ymm10, %ymm10
vpxor 96(%rsi), %ymm9, %ymm5
vmovdqu %ymm9, 576(%rsi)
vpxor 64(%rsi), %ymm11, %ymm3
vpxor 128(%rsi), %ymm8, %ymm2
vmovdqu %ymm11, 544(%rsi)
vpxor 32(%rsi), %ymm4, %ymm11
vpxor 256(%rsi), %ymm5, %ymm0
vmovdqu %ymm4, 512(%rsi)
vpsllq $34, %ymm10, %ymm9
vpxor 224(%rsi), %ymm3, %ymm5
vpxor 288(%rsi), %ymm2, %ymm2
vmovdqu %ymm7, 480(%rsi)
vpsrlq $30, %ymm10, %ymm10
vpxor 480(%rdi), %ymm12, %ymm12
vpor %ymm9, %ymm10, %ymm10
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 256(%rdi), %ymm13, %ymm13
vpxor 0(%rsi), %ymm7, %ymm4
vpxor %ymm6, %ymm14, %ymm14
vpsrlq $26, %ymm14, %ymm1
vpsrlq $51, %ymm12, %ymm7
vpxor 416(%rsi), %ymm0, %ymm0
vpxor 192(%rsi), %ymm11, %ymm11
vpsllq $38, %ymm14, %ymm14
vpsllq $13, %ymm12, %ymm12
vpxor 160(%rsi), %ymm4, %ymm6
vpxor 384(%rsi), %ymm5, %ymm8
vpor %ymm14, %ymm1, %ymm14
vpor %ymm12, %ymm7, %ymm12
vpsrlq $53, %ymm15, %ymm9
vpsllq $27, %ymm13, %ymm3
vpsrlq $37, %ymm13, %ymm13
vpsllq $11, %ymm15, %ymm15
vpxor 320(%rsi), %ymm6, %ymm4
vpxor 448(%rsi), %ymm2, %ymm2
vpor %ymm3, %ymm13, %ymm7
vpor %ymm15, %ymm9, %ymm13
vpandn %ymm14, %ymm12, %ymm15
vpxor 352(%rsi), %ymm11, %ymm11
vpandn %ymm10, %ymm14, %ymm9
vpxor %ymm13, %ymm15, %ymm15
vpandn %ymm7, %ymm10, %ymm5
vpandn %ymm13, %ymm7, %ymm3
vpxor %ymm10, %ymm3, %ymm10
vpxor %ymm14, %ymm5, %ymm14
vpxor %ymm12, %ymm9, %ymm5
vpandn %ymm12, %ymm13, %ymm12
vpxor %ymm5, %ymm0, %ymm13
vpxor %ymm10, %ymm4, %ymm6
vpxor %ymm14, %ymm2, %ymm1
vpxor %ymm7, %ymm12, %ymm12
vpxor %ymm12, %ymm11, %ymm11
vpxor %ymm15, %ymm8, %ymm4
vpaddq %ymm13, %ymm13, %ymm7
vpsrlq $63, %ymm13, %ymm2
vpxor %ymm11, %ymm2, %ymm9
vpsrlq $63, %ymm4, %ymm0
vpsrlq $63, %ymm1, %ymm2
vpaddq %ymm4, %ymm4, %ymm8
vpxor %ymm4, %ymm2, %ymm3
vpxor %ymm7, %ymm9, %ymm4
vpxor %ymm6, %ymm0, %ymm7
vpaddq %ymm11, %ymm11, %ymm2
vpxor %ymm8, %ymm7, %ymm7
vpsrlq $63, %ymm11, %ymm11
vpsrlq $63, %ymm6, %ymm9
vpaddq %ymm6, %ymm6, %ymm6
vpxor %ymm13, %ymm9, %ymm13
vpxor %ymm1, %ymm11, %ymm11
vpaddq %ymm1, %ymm1, %ymm1
vpxor 192(%rsi), %ymm7, %ymm8
vpxor %ymm2, %ymm11, %ymm11
vpxor %ymm6, %ymm13, %ymm13
vpxor %ymm1, %ymm3, %ymm9
vpxor 384(%rsi), %ymm4, %ymm3
vpshufb 640(%rsi), %ymm8, %ymm2
vpxor %ymm14, %ymm13, %ymm14
vpxor 576(%rsi), %ymm9, %ymm8
vpsrlq $57, %ymm3, %ymm0
vpsllq $7, %ymm3, %ymm1
vpxor 0(%rsi), %ymm11, %ymm3
vpor %ymm1, %ymm0, %ymm0
vpsllq $42, %ymm14, %ymm6
vpsllq $28, %ymm3, %ymm1
vpsrlq $36, %ymm3, %ymm3
vpor %ymm1, %ymm3, %ymm1
vpsllq $49, %ymm8, %ymm3
vpsrlq $15, %ymm8, %ymm8
vpor %ymm3, %ymm8, %ymm8
vpsrlq $22, %ymm14, %ymm14
vpor %ymm6, %ymm14, %ymm14
vpxor %ymm15, %ymm4, %ymm15
vpxor 320(%rsi), %ymm11, %ymm6
vpandn %ymm8, %ymm0, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rdi)
vpandn %ymm14, %ymm8, %ymm3
vpxor %ymm0, %ymm3, %ymm3
vmovdqu %ymm3, 64(%rdi)
vpandn %ymm1, %ymm14, %ymm3
vpxor %ymm8, %ymm3, %ymm8
vmovdqu %ymm8, 96(%rdi)
vpandn %ymm0, %ymm2, %ymm8
vpandn %ymm2, %ymm1, %ymm2
vpxor 96(%rsi), %ymm9, %ymm3
vpxor %ymm1, %ymm8, %ymm8
vpxor %ymm14, %ymm2, %ymm14
vpxor 512(%rsi), %ymm7, %ymm1
vpxor 288(%rsi), %ymm13, %ymm2
vmovdqu %ymm14, 128(%rdi)
vpshufb 672(%rsi), %ymm3, %ymm14
vpsllq $25, %ymm15, %ymm3
vmovdqu 32(%rdx), %ymm0
vpxor %ymm0, %ymm8, %ymm0
vmovdqu %ymm0, 0(%rdi)
vpshufb 736(%rsi), %ymm2, %ymm2
vpsrlq $39, %ymm15, %ymm15
vpxor 32(%rsi), %ymm7, %ymm0
vpsllq $31, %ymm6, %ymm8
vpor %ymm3, %ymm15, %ymm15
vpsrlq $33, %ymm6, %ymm3
vpor %ymm8, %ymm3, %ymm3
vpsllq $9, %ymm1, %ymm8
vpsrlq $55, %ymm1, %ymm1
vpor %ymm8, %ymm1, %ymm6
vpxor 416(%rsi), %ymm9, %ymm1
vpandn %ymm3, %ymm2, %ymm8
vpxor %ymm14, %ymm8, %ymm8
vmovdqu %ymm8, 160(%rdi)
vpandn %ymm6, %ymm3, %ymm8
vpxor %ymm2, %ymm8, %ymm8
vmovdqu %ymm8, 192(%rdi)
vpandn %ymm15, %ymm6, %ymm8
vpxor %ymm3, %ymm8, %ymm8
vmovdqu %ymm8, 224(%rdi)
vpxor %ymm10, %ymm11, %ymm10
vpandn %ymm2, %ymm14, %ymm3
vpandn %ymm14, %ymm15, %ymm14
vpxor 224(%rsi), %ymm4, %ymm8
vpxor %ymm6, %ymm14, %ymm14
vpxor %ymm15, %ymm3, %ymm15
vpxor 608(%rsi), %ymm13, %ymm3
vpsrlq $11, %ymm1, %ymm6
vmovdqu %ymm14, 256(%rdi)
vpsllq $53, %ymm1, %ymm14
vpsrlq $18, %ymm10, %ymm1
vpor %ymm14, %ymm6, %ymm14
vmovdqu %ymm15, 288(%rdi)
vpsllq $46, %ymm10, %ymm10
vpsrlq $28, %ymm3, %ymm15
vpor %ymm10, %ymm1, %ymm10
vpsllq $36, %ymm3, %ymm1
vpsllq $34, %ymm8, %ymm2
vpor %ymm1, %ymm15, %ymm15
vpsrlq $30, %ymm8, %ymm3
vpsrlq $35, %ymm0, %ymm6
vpor %ymm2, %ymm3, %ymm2
vpsllq $29, %ymm0, %ymm8
vpandn %ymm15, %ymm14, %ymm3
vpandn %ymm10, %ymm15, %ymm0
vpor %ymm8, %ymm6, %ymm6
vpxor %ymm5, %ymm9, %ymm1
vpxor %ymm2, %ymm3, %ymm8
vpxor %ymm14, %ymm0, %ymm0
vmovdqu %ymm8, 352(%rdi)
vpandn %ymm14, %ymm2, %ymm14
vpandn %ymm2, %ymm6, %ymm5
vpxor 544(%rsi), %ymm4, %ymm2
vpxor 128(%rsi), %ymm13, %ymm8
vmovdqu %ymm0, 384(%rdi)
vpxor %ymm6, %ymm14, %ymm14
vpandn %ymm6, %ymm10, %ymm3
vpxor %ymm10, %ymm5, %ymm10
vpxor 352(%rsi), %ymm7, %ymm6
vmovdqu %ymm14, 320(%rdi)
vpxor %ymm15, %ymm3, %ymm14
vpsrlq $44, %ymm1, %ymm15
vpsllq $20, %ymm1, %ymm5
vpxor 160(%rsi), %ymm11, %ymm0
vpor %ymm5, %ymm15, %ymm15
vmovdqu %ymm10, 448(%rdi)
vpsrlq $9, %ymm8, %ymm10
vpsllq $55, %ymm8, %ymm3
vpor %ymm3, %ymm10, %ymm10
vmovdqu %ymm14, 416(%rdi)
vpsrlq $21, %ymm2, %ymm14
vpsllq $43, %ymm2, %ymm8
vpor %ymm8, %ymm14, %ymm14
vpsrlq $26, %ymm6, %ymm5
vpsllq $38, %ymm6, %ymm1
vpandn %ymm10, %ymm15, %ymm6
vpor %ymm1, %ymm5, %ymm5
vpxor %ymm14, %ymm6, %ymm1
vpandn %ymm15, %ymm14, %ymm6
vpandn %ymm0, %ymm10, %ymm3
vpxor %ymm15, %ymm3, %ymm15
vpandn %ymm14, %ymm5, %ymm14
vpxor %ymm5, %ymm6, %ymm8
vpandn %ymm5, %ymm0, %ymm2
vmovdqu %ymm1, 576(%rdi)
vpxor %ymm10, %ymm2, %ymm10
vpxor %ymm0, %ymm14, %ymm14
vpxor 128(%rdi), %ymm15, %ymm6
vpxor 64(%rsi), %ymm4, %ymm3
vmovdqu %ymm15, 608(%rdi)
vpxor 64(%rdi), %ymm8, %ymm15
vpxor 96(%rdi), %ymm1, %ymm4
vmovdqu %ymm8, 544(%rdi)
vpxor 0(%rdi), %ymm10, %ymm2
vpxor 288(%rdi), %ymm6, %ymm6
vmovdqu %ymm10, 480(%rdi)
vpsllq $26, %ymm3, %ymm10
vpsrlq $38, %ymm3, %ymm0
vpxor 256(%rsi), %ymm9, %ymm1
vpor %ymm10, %ymm0, %ymm10
vpxor 32(%rdi), %ymm14, %ymm8
vmovdqu %ymm14, 512(%rdi)
vpxor %ymm12, %ymm7, %ymm14
vpxor 480(%rsi), %ymm11, %ymm11
vpxor 448(%rsi), %ymm13, %ymm13
vpsllq $30, %ymm14, %ymm12
vpsrlq $34, %ymm14, %ymm14
vpsrlq $45, %ymm1, %ymm5
vpor %ymm12, %ymm14, %ymm14
vpxor 256(%rdi), %ymm4, %ymm12
vpxor 160(%rdi), %ymm2, %ymm0
vpxor 192(%rdi), %ymm8, %ymm4
vpsrlq $59, %ymm11, %ymm9
vpxor 224(%rdi), %ymm15, %ymm15
vpsllq $19, %ymm1, %ymm2
vpsllq $5, %ymm11, %ymm11
vpor %ymm2, %ymm5, %ymm8
vpsllq $3, %ymm13, %ymm5
vpxor 320(%rdi), %ymm0, %ymm2
vpor %ymm11, %ymm9, %ymm11
vpsrlq $61, %ymm13, %ymm13
vpxor 448(%rdi), %ymm6, %ymm3
vpxor 416(%rdi), %ymm12, %ymm12
vpor %ymm5, %ymm13, %ymm13
vpandn %ymm14, %ymm11, %ymm7
vpxor 352(%rdi), %ymm4, %ymm4
vpxor 384(%rdi), %ymm15, %ymm15
vpxor %ymm13, %ymm7, %ymm7
vpandn %ymm8, %ymm10, %ymm9
vpandn %ymm11, %ymm13, %ymm1
vpandn %ymm13, %ymm8, %ymm13
vpxor %ymm8, %ymm1, %ymm6
vpxor %ymm14, %ymm9, %ymm9
vpxor %ymm10, %ymm13, %ymm5
vpandn %ymm10, %ymm14, %ymm13
vpxor %ymm11, %ymm13, %ymm8
vpxor %ymm6, %ymm4, %ymm1
vpxor %ymm5, %ymm2, %ymm0
vpxor %ymm7, %ymm15, %ymm2
vpxor %ymm9, %ymm3, %ymm4
vpxor %ymm8, %ymm12, %ymm3
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret

.globl kH_45_1
.p2align 4
kH_45_1:
movabs $433757350076153863, %rax
vmovq %rax, %xmm0
movabs $1012478732780767247, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 640(%rsi)
movabs $1976943448883713, %rax
vmovq %rax, %xmm0
movabs $580698326153497097, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 672(%rsi)
movabs $361417177238079238, %rax
vmovq %rax, %xmm0
movabs $940138559942692622, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 704(%rsi)
movabs $72065316473275138, %rax
vmovq %rax, %xmm0
movabs $650786699177888522, %rax
vmovq %rax, %xmm1
vpunpcklqdq %xmm1, %xmm0, %xmm0
vperm2i128 $0, %ymm0, %ymm0, %ymm0
vmovdqu %ymm0, 736(%rsi)
vmovdqu 0(%rdi), %ymm0
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 480(%rdi), %ymm0, %ymm0
vpxor 640(%rdi), %ymm0, %ymm0
vmovdqu 32(%rdi), %ymm1
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 512(%rdi), %ymm1, %ymm1
vpxor 672(%rdi), %ymm1, %ymm1
vmovdqu 64(%rdi), %ymm2
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 544(%rdi), %ymm2, %ymm2
vpxor 704(%rdi), %ymm2, %ymm2
vmovdqu 96(%rdi), %ymm3
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 576(%rdi), %ymm3, %ymm3
vpxor 736(%rdi), %ymm3, %ymm3
vmovdqu 128(%rdi), %ymm4
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 608(%rdi), %ymm4, %ymm4
vpxor 768(%rdi), %ymm4, %ymm4
vmovdqu 640(%rdi), %ymm5
vmovdqu 672(%rdi), %ymm6
vmovdqu 704(%rdi), %ymm7
vmovdqu 736(%rdi), %ymm8
vmovdqu 768(%rdi), %ymm9
.p2align 6
1:
vpsrlq $63, %ymm3, %ymm12
vpsrlq $63, %ymm4, %ymm14
vpaddq %ymm4, %ymm4, %ymm13
vpaddq %ymm3, %ymm3, %ymm15
vpxor %ymm2, %ymm14, %ymm14
vpxor %ymm1, %ymm12, %ymm12
vpsrlq $63, %ymm1, %ymm11
vpxor %ymm4, %ymm11, %ymm11
vpxor %ymm15, %ymm12, %ymm15
vpxor %ymm13, %ymm14, %ymm10
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm14, %ymm11, %ymm12
vpsrlq $63, %ymm2, %ymm11
vpaddq %ymm2, %ymm2, %ymm14
vpsrlq $63, %ymm0, %ymm13
vpxor %ymm3, %ymm13, %ymm13
vpxor %ymm0, %ymm11, %ymm11
vpaddq %ymm0, %ymm0, %ymm0
vpxor 0(%rdi), %ymm12, %ymm3
vpxor %ymm14, %ymm11, %ymm14
vpxor %ymm0, %ymm13, %ymm13
vpxor 576(%rdi), %ymm10, %ymm11
vpxor 384(%rdi), %ymm15, %ymm0
vpxor %ymm9, %ymm13, %ymm2
vpxor 192(%rdi), %ymm14, %ymm9
vpsrlq $28, %ymm3, %ymm1
vpsllq $36, %ymm3, %ymm4
vpor %ymm4, %ymm1, %ymm4
vpxor %ymm7, %ymm15, %ymm1
vpsrlq $7, %ymm11, %ymm3
vpshufb 704(%rsi), %ymm9, %ymm9
vpsllq $15, %ymm0, %ymm7
vpsrlq $49, %ymm0, %ymm0
vpor %ymm7, %ymm0, %ymm7
vpsllq $57, %ymm11, %ymm11
vpor %ymm11, %ymm3, %ymm11
vpsrlq $14, %ymm2, %ymm0
vpsllq $50, %ymm2, %ymm3
vpor %ymm3, %ymm0, %ymm0
vpxor 512(%rdi), %ymm14, %ymm3
vpandn %ymm11, %ymm7, %ymm2
vpxor %ymm9, %ymm2, %ymm2
vmovdqu %ymm2, 32(%rsi)
vpandn %ymm0, %ymm11, %ymm2
vpxor %ymm7, %ymm2, %ymm2
vmovdqu %ymm2, 64(%rsi)
vpandn %ymm4, %ymm0, %ymm2
vpxor %ymm11, %ymm2, %ymm11
vmovdqu %ymm11, 96(%rsi)
vpandn %ymm7, %ymm9, %ymm11
vpandn %ymm9, %ymm4, %ymm9
vpxor 288(%rdi), %ymm13, %ymm2
vpxor %ymm4, %ymm11, %ymm11
vpxor %ymm0, %ymm9, %ymm0
vpxor 320(%rdi), %ymm12, %ymm4
vpsllq $33, %ymm1, %ymm9
vmovdqu %ymm0, 128(%rsi)
vpsrlq $31, %ymm1, %ymm0
vpshufb 672(%rsi), %ymm2, %ymm1
vpsrlq $47, %ymm3, %ymm2
vmovdqu (%rdx), %ymm7
vpor %ymm9, %ymm0, %ymm9
vpxor %ymm7, %ymm11, %ymm11
vpsllq $17, %ymm3, %ymm7
vpxor 96(%rdi), %ymm10, %ymm3
vpor %ymm7, %ymm2, %ymm0
vmovdqu %ymm11, 0(%rsi)
vpxor %ymm5, %ymm12, %ymm11
vpxor 608(%rdi), %ymm13, %ymm7
vpxor 32(%rdi), %ymm14, %ymm5
vpsllq $39, %ymm4, %ymm2
vpsrlq $25, %ymm4, %ymm4
vpor %ymm2, %ymm4, %ymm4
vpandn %ymm4, %ymm1, %ymm2
vpxor %ymm3, %ymm2, %ymm2
vmovdqu %ymm2, 160(%rsi)
vpandn %ymm0, %ymm4, %ymm2
vpxor %ymm1, %ymm2, %ymm2
vmovdqu %ymm2, 192(%rsi)
vpandn %ymm9, %ymm0, %ymm2
vpxor %ymm4, %ymm2, %ymm4
vmovdqu %ymm4, 224(%rsi)
vpandn %ymm1, %ymm3, %ymm1
vpandn %ymm3, %ymm9, %ymm2
vpxor 416(%rdi), %ymm10, %ymm3
vpxor %ymm0, %ymm2, %ymm4
vpxor %ymm9, %ymm1, %ymm2
vpxor 128(%rdi), %ymm13, %ymm1
vpxor 224(%rdi), %ymm15, %ymm9
vmovdqu %ymm4, 256(%rsi)
vpsrlq $20, %ymm7, %ymm0
vmovdqu %ymm2, 288(%rsi)
vpsllq $44, %ymm7, %ymm4
vpxor 544(%rdi), %ymm15, %ymm7
vpsllq $37, %ymm5, %ymm2
vpor %ymm4, %ymm0, %ymm4
vpsrlq $27, %ymm5, %ymm5
vpor %ymm2, %ymm5, %ymm2
vpxor %ymm8, %ymm10, %ymm5
vpsrlq $10, %ymm11, %ymm8
vpsllq $42, %ymm9, %ymm0
vpsrlq $22, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm9
vpsllq $61, %ymm3, %ymm0
vpsrlq $3, %ymm3, %ymm3
vpor %ymm0, %ymm3, %ymm0
vpsllq $54, %ymm11, %ymm11
vpor %ymm11, %ymm8, %ymm11
vpxor 352(%rdi), %ymm14, %ymm3
vpandn %ymm0, %ymm9, %ymm8
vpxor %ymm2, %ymm8, %ymm8
vmovdqu %ymm8, 320(%rsi)
vpandn %ymm4, %ymm0, %ymm8
vpxor %ymm9, %ymm8, %ymm8
vmovdqu %ymm8, 352(%rsi)
vpandn %ymm11, %ymm4, %ymm8
vpxor %ymm0, %ymm8, %ymm8
vmovdqu %ymm8, 384(%rsi)
vpandn %ymm9, %ymm2, %ymm0
vpandn %ymm2, %ymm11, %ymm2
vpxor 160(%rdi), %ymm12, %ymm8
vpxor %ymm4, %ymm2, %ymm2
vpxor %ymm11, %ymm0, %ymm11
vpsllq $51, %ymm7, %ymm9
vpsrlq $13, %ymm7, %ymm4
vpor %ymm9, %ymm4, %ymm9
vmovdqu %ymm2, 416(%rsi)
vpshufb 640(%rsi), %ymm8, %ymm4
vpsllq $28, %ymm5, %ymm0
vpsrlq $36, %ymm5, %ymm2
vpor %ymm0, %ymm2, %ymm0
vmovdqu %ymm11, 448(%rsi)
vpsrlq $1, %ymm1, %ymm11
vpsllq $63, %ymm1, %ymm5
vpor %ymm5, %ymm11, %ymm11
vpsrlq $18, %ymm3, %ymm5
vpsllq $46, %ymm3, %ymm3
vpxor 64(%rdi), %ymm15, %ymm15
vpor %ymm3, %ymm5, %ymm2
vpandn %ymm0, %ymm9, %ymm3
vpxor 480(%rdi), %ymm12, %ymm12
vpxor 256(%rdi), %ymm10, %ymm10
vpxor %ymm2, %ymm3, %ymm8
vpxor 448(%rdi), %ymm13, %ymm13
vpandn %ymm11, %ymm0, %ymm5
vpandn %ymm2, %ymm4, %ymm7
vpxor %ymm9, %ymm5, %ymm1
vpandn %ymm9, %ymm2, %ymm5
vpxor %ymm11, %ymm7, %ymm9
vpxor %ymm6, %ymm14, %ymm14
vmovdqu %ymm8, 544(%rsi)
vpandn %ymm4, %ymm11, %ymm11
vpxor %ymm4, %ymm5, %ymm3
vpxor 64(%rsi), %ymm8, %ymm4
vpxor 96(%rsi), %ymm1, %ymm8
vmovdqu %ymm1, 576(%rsi)
vpxor %ymm0, %ymm11, %ymm11
vpxor 0(%rsi), %ymm9, %ymm6
vpxor 32(%rsi), %ymm3, %ymm1
vpsllq $34, %ymm15, %ymm0
vmovdqu %ymm3, 512(%rsi)
vpxor 224(%rsi), %ymm4, %ymm7
vpxor 256(%rsi), %ymm8, %ymm3
vpsrlq $30, %ymm15, %ymm15
vpsrlq $51, %ymm12, %ymm5
vmovdqu %ymm11, 608(%rsi)
vpor %ymm0, %ymm15, %ymm15
vpxor 128(%rsi), %ymm11, %ymm11
vpsllq $13, %ymm12, %ymm12
vpxor 192(%rsi), %ymm1, %ymm1
vmovdqu %ymm9, 480(%rsi)
vpsllq $38, %ymm14, %ymm9
vpor %ymm12, %ymm5, %ymm12
vpsrlq $26, %ymm14, %ymm14
vpxor 160(%rsi), %ymm6, %ymm8
vpsrlq $53, %ymm13, %ymm5
vpor %ymm9, %ymm14, %ymm14
vpsllq $11, %ymm13, %ymm13
vpxor 288(%rsi), %ymm11, %ymm11
vpsllq $27, %ymm10, %ymm0
vpor %ymm13, %ymm5, %ymm13
vpsrlq $37, %ymm10, %ymm10
vpandn %ymm14, %ymm12, %ymm4
vpor %ymm0, %ymm10, %ymm10
vpxor 384(%rsi), %ymm7, %ymm9
vpandn %ymm15, %ymm14, %ymm0
vpxor 416(%rsi), %ymm3, %ymm7
vpxor 352(%rsi), %ymm1, %ymm2
vpxor %ymm13, %ymm4, %ymm4
vpxor 320(%rsi), %ymm8, %ymm6
vpxor %ymm12, %ymm0, %ymm3
vpandn %ymm12, %ymm13, %ymm12
vpxor 448(%rsi), %ymm11, %ymm11
vpandn %ymm13, %ymm10, %ymm13
vpxor %ymm3, %ymm7, %ymm5
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm10, %ymm15, %ymm10
vpxor %ymm15, %ymm13, %ymm15
vpxor %ymm4, %ymm9, %ymm13
vpxor %ymm14, %ymm10, %ymm14
vpxor %ymm15, %ymm6, %ymm10
vpsrlq $63, %ymm5, %ymm9
vpsrlq $63, %ymm13, %ymm0
vpxor %ymm12, %ymm2, %ymm2
vpxor %ymm14, %ymm11, %ymm11
vpxor %ymm10, %ymm0, %ymm0
vpaddq %ymm5, %ymm5, %ymm8
vpxor %ymm2, %ymm9, %ymm6
vpaddq %ymm13, %ymm13, %ymm1
vpsrlq $63, %ymm2, %ymm7
vpxor %ymm8, %ymm6, %ymm8
vpxor %ymm1, %ymm0, %ymm0
vpxor %ymm11, %ymm7, %ymm7
vpaddq %ymm2, %ymm2, %ymm6
vpxor %ymm6, %ymm7, %ymm7
vpsrlq $63, %ymm11, %ymm9
vpaddq %ymm11, %ymm11, %ymm11
vpsrlq $63, %ymm10, %ymm2
vpxor %ymm13, %ymm9, %ymm13
vpxor %ymm5, %ymm2, %ymm9
vpaddq %ymm10, %ymm10, %ymm10
vpxor 384(%rsi), %ymm8, %ymm5
vpxor %ymm11, %ymm13, %ymm2
vpxor %ymm10, %ymm9, %ymm11
vpxor 192(%rsi), %ymm0, %ymm10
vpxor 0(%rsi), %ymm7, %ymm13
vpxor %ymm14, %ymm11, %ymm14
vpxor 576(%rsi), %ymm2, %ymm6
vpsrlq $57, %ymm5, %ymm1
vpsllq $28, %ymm13, %ymm9
vpsrlq $36, %ymm13, %ymm13
vpor %ymm9, %ymm13, %ymm13
vpshufb 640(%rsi), %ymm10, %ymm10
vpsllq $7, %ymm5, %ymm5
vpor %ymm5, %ymm1, %ymm5
vpxor %ymm4, %ymm8, %ymm9
vpsllq $49, %ymm6, %ymm4
vpsrlq $15, %ymm6, %ymm6
vpor %ymm4, %ymm6, %ymm6
vpsllq $42, %ymm14, %ymm1
vpsrlq $22, %ymm14, %ymm14
vpor %ymm1, %ymm14, %ymm14
vpxor 512(%rsi), %ymm0, %ymm1
vpandn %ymm6, %ymm5, %ymm4
vpxor %ymm10, %ymm4, %ymm4
vmovdqu %ymm4, 32(%rdi)
vpandn %ymm14, %ymm6, %ymm4
vpxor %ymm5, %ymm4, %ymm4
vmovdqu %ymm4, 64(%rdi)
vpandn %ymm13, %ymm14, %ymm4
vpxor %ymm6, %ymm4, %ymm6
vmovdqu %ymm6, 96(%rdi)
vpandn %ymm5, %ymm10, %ymm6
vpandn %ymm10, %ymm13, %ymm10
vpxor 96(%rsi), %ymm2, %ymm4
vpxor %ymm13, %ymm6, %ymm13
vpxor %ymm14, %ymm10, %ymm10
vpxor 288(%rsi), %ymm11, %ymm14
vpxor 320(%rsi), %ymm7, %ymm5
vmovdqu %ymm10, 128(%rdi)
vpshufb 672(%rsi), %ymm4, %ymm10
vpsllq $9, %ymm1, %ymm6
vmovdqu 32(%rdx), %ymm4
vpxor %ymm4, %ymm13, %ymm13
vmovdqu %ymm13, 0(%rdi)
vpshufb 736(%rsi), %ymm14, %ymm13
vpsrlq $55, %ymm1, %ymm14
vpxor %ymm15, %ymm7, %ymm15
vpxor 608(%rsi), %ymm11, %ymm4
vpor %ymm6, %ymm14, %ymm14
vpxor 224(%rsi), %ymm8, %ymm1
vpsllq $31, %ymm5, %ymm6
vpsrlq $33, %ymm5, %ymm5
vpor %ymm6, %ymm5, %ymm5
vpsllq $25, %ymm9, %ymm6
vpsrlq $39, %ymm9, %ymm9
vpor %ymm6, %ymm9, %ymm9
vpandn %ymm5, %ymm13, %ymm6
vpxor %ymm10, %ymm6, %ymm6
vmovdqu %ymm6, 160(%rdi)
vpandn %ymm14, %ymm5, %ymm6
vpxor %ymm13, %ymm6, %ymm6
vmovdqu %ymm6, 192(%rdi)
vpandn %ymm9, %ymm14, %ymm6
vpxor %ymm5, %ymm6, %ymm5
vmovdqu %ymm5, 224(%rdi)
vpandn %ymm13, %ymm10, %ymm13
vpandn %ymm10, %ymm9, %ymm10
vpxor 416(%rsi), %ymm2, %ymm6
vpxor %ymm14, %ymm10, %ymm10
vpxor %ymm9, %ymm13, %ymm13
vpxor 32(%rsi), %ymm0, %ymm14
vpxor 352(%rsi), %ymm0, %ymm9
vmovdqu %ymm10, 256(%rdi)
vpxor 128(%rsi), %ymm11, %ymm10
vmovdqu %ymm13, 288(%rdi)
vpxor 544(%rsi), %ymm8, %ymm13
vpsllq $29, %ymm14, %ymm5
vpsrlq $35, %ymm14, %ymm14
vpor %ymm5, %ymm14, %ymm14
vpsllq $34, %ymm1, %ymm5
vpsrlq $30, %ymm1, %ymm1
vpor %ymm5, %ymm1, %ymm1
vpsllq $53, %ymm6, %ymm5
vpsrlq $11, %ymm6, %ymm6
vpor %ymm5, %ymm6, %ymm6
vpsllq $36, %ymm4, %ymm5
vpsrlq $28, %ymm4, %ymm4
vpor %ymm5, %ymm4, %ymm5
vpsllq $46, %ymm15, %ymm4
vpsrlq $18, %ymm15, %ymm15
vpor %ymm4, %ymm15, %ymm15
vpandn %ymm6, %ymm1, %ymm4
vpxor %ymm14, %ymm4, %ymm4
vmovdqu %ymm4, 320(%rdi)
vpandn %ymm5, %ymm6, %ymm4
vpxor %ymm1, %ymm4, %ymm4
vmovdqu %ymm4, 352(%rdi)
vpandn %ymm15, %ymm5, %ymm4
vpxor %ymm6, %ymm4, %ymm6
vmovdqu %ymm6, 384(%rdi)
vpxor %ymm3, %ymm2, %ymm3
vpandn %ymm1, %ymm14, %ymm4
vpandn %ymm14, %ymm15, %ymm14
vpxor 160(%rsi), %ymm7, %ymm6
vpxor %ymm15, %ymm4, %ymm15
vpxor %ymm5, %ymm14, %ymm14
vpsllq $38, %ymm9, %ymm4
vpsrlq $26, %ymm9, %ymm5
vpor %ymm4, %ymm5, %ymm9
vmovdqu %ymm15, 448(%rdi)
vpsrlq $9, %ymm10, %ymm15
vpsllq $55, %ymm10, %ymm10
vpor %ymm10, %ymm15, %ymm15
vmovdqu %ymm14, 416(%rdi)
vpsrlq $44, %ymm3, %ymm10
vpsllq $20, %ymm3, %ymm14
vpxor 64(%rsi), %ymm8, %ymm5
vpor %ymm14, %ymm10, %ymm14
vpsllq $43, %ymm13, %ymm10
vpsrlq $21, %ymm13, %ymm13
vpxor 448(%rsi), %ymm11, %ymm11
vpor %ymm10, %ymm13, %ymm10
vpandn %ymm15, %ymm14, %ymm13
vpxor 480(%rsi), %ymm7, %ymm3
vpxor 256(%rsi), %ymm2, %ymm2
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm14, %ymm10, %ymm4
vpandn %ymm10, %ymm9, %ymm10
vpandn %ymm9, %ymm6, %ymm8
vpxor %ymm9, %ymm4, %ymm4
vpxor %ymm6, %ymm10, %ymm10
vpandn %ymm6, %ymm15, %ymm7
vpxor %ymm15, %ymm8, %ymm15
vmovdqu %ymm13, 576(%rdi)
vpxor %ymm14, %ymm7, %ymm14
vpxor 96(%rdi), %ymm13, %ymm13
vpxor 64(%rdi), %ymm4, %ymm6
vpxor %ymm12, %ymm0, %ymm12
vmovdqu %ymm10, 512(%rdi)
vpxor 128(%rdi), %ymm14, %ymm9
vpxor 32(%rdi), %ymm10, %ymm10
vmovdqu %ymm4, 544(%rdi)
vpsllq $3, %ymm11, %ymm8
vpsrlq $61, %ymm11, %ymm11
vpor %ymm8, %ymm11, %ymm11
vpxor 0(%rdi), %ymm15, %ymm1
vpxor 256(%rdi), %ymm13, %ymm13
vmovdqu %ymm14, 608(%rdi)
vpsllq $26, %ymm5, %ymm14
vpxor 192(%rdi), %ymm10, %ymm10
vpsrlq $38, %ymm5, %ymm5
vpxor 224(%rdi), %ymm6, %ymm7
vmovdqu %ymm15, 480(%rdi)
vpsrlq $59, %ymm3, %ymm15
vpor %ymm14, %ymm5, %ymm14
vpsllq $30, %ymm12, %ymm6
vpsrlq $34, %ymm12, %ymm12
vpxor 160(%rdi), %ymm1, %ymm0
vpor %ymm6, %ymm12, %ymm12
vpsrlq $45, %ymm2, %ymm4
vpxor 288(%rdi), %ymm9, %ymm6
vpsllq $5, %ymm3, %ymm1
vpor %ymm1, %ymm15, %ymm15
vpsllq $19, %ymm2, %ymm9
vpxor 352(%rdi), %ymm10, %ymm10
vpandn %ymm14, %ymm12, %ymm2
vpor %ymm9, %ymm4, %ymm9
vpandn %ymm12, %ymm15, %ymm5
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 416(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm7, %ymm1
vpxor 448(%rdi), %ymm6, %ymm4
vpxor %ymm15, %ymm2, %ymm8
vpandn %ymm15, %ymm11, %ymm15
vpxor %ymm9, %ymm15, %ymm6
vpxor %ymm11, %ymm5, %ymm7
vpandn %ymm11, %ymm9, %ymm15
vpandn %ymm9, %ymm14, %ymm11
vpxor %ymm12, %ymm11, %ymm9
vpxor %ymm14, %ymm15, %ymm5
vpxor %ymm8, %ymm13, %ymm3
vpxor %ymm7, %ymm1, %ymm2
vpxor %ymm6, %ymm10, %ymm1
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm9, %ymm4, %ymm4
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
ret
