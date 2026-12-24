.text
.globl kA
.p2align 4
kA:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpsllq $1, %ymm12, %ymm10
vpsrlq $63, %ymm12, %ymm5
vpor %ymm10, %ymm5, %ymm5
vpxor %ymm15, %ymm5, %ymm5
vpsllq $1, %ymm13, %ymm10
vpsrlq $63, %ymm13, %ymm6
vpor %ymm10, %ymm6, %ymm6
vpxor %ymm11, %ymm6, %ymm6
vpsllq $1, %ymm14, %ymm10
vpsrlq $63, %ymm14, %ymm7
vpor %ymm10, %ymm7, %ymm7
vpxor %ymm12, %ymm7, %ymm7
vpsllq $1, %ymm15, %ymm10
vpsrlq $63, %ymm15, %ymm8
vpor %ymm10, %ymm8, %ymm8
vpxor %ymm13, %ymm8, %ymm8
vpsllq $1, %ymm11, %ymm10
vpsrlq $63, %ymm11, %ymm9
vpor %ymm10, %ymm9, %ymm9
vpxor %ymm14, %ymm9, %ymm9
vmovdqu 0(%rdi), %ymm0
vpxor %ymm5, %ymm0, %ymm0
vmovdqu 192(%rdi), %ymm1
vpxor %ymm6, %ymm1, %ymm1
vpsllq $44, %ymm1, %ymm10
vpsrlq $20, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 384(%rdi), %ymm2
vpxor %ymm7, %ymm2, %ymm2
vpsllq $43, %ymm2, %ymm10
vpsrlq $21, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 576(%rdi), %ymm3
vpxor %ymm8, %ymm3, %ymm3
vpsllq $21, %ymm3, %ymm10
vpsrlq $43, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 768(%rdi), %ymm4
vpxor %ymm9, %ymm4, %ymm4
vpsllq $14, %ymm4, %ymm10
vpsrlq $50, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpxor (%rdx), %ymm11, %ymm11
vmovdqu %ymm11, 0(%rsi)
vpandn %ymm3, %ymm2, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vmovdqu %ymm12, 32(%rsi)
vpandn %ymm4, %ymm3, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vmovdqu %ymm13, 64(%rsi)
vpandn %ymm0, %ymm4, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vmovdqu %ymm14, 96(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rsi)
vmovdqu 96(%rdi), %ymm0
vpxor %ymm8, %ymm0, %ymm0
vpsllq $28, %ymm0, %ymm10
vpsrlq $36, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vmovdqu 288(%rdi), %ymm1
vpxor %ymm9, %ymm1, %ymm1
vpsllq $20, %ymm1, %ymm10
vpsrlq $44, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 320(%rdi), %ymm2
vpxor %ymm5, %ymm2, %ymm2
vpsllq $3, %ymm2, %ymm10
vpsrlq $61, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 512(%rdi), %ymm3
vpxor %ymm6, %ymm3, %ymm3
vpsllq $45, %ymm3, %ymm10
vpsrlq $19, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 704(%rdi), %ymm4
vpxor %ymm7, %ymm4, %ymm4
vpsllq $61, %ymm4, %ymm10
vpsrlq $3, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 160(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 192(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 224(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 256(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 288(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vmovdqu 32(%rdi), %ymm0
vpxor %ymm6, %ymm0, %ymm0
vpsllq $1, %ymm0, %ymm10
vpsrlq $63, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vmovdqu 224(%rdi), %ymm1
vpxor %ymm7, %ymm1, %ymm1
vpsllq $6, %ymm1, %ymm10
vpsrlq $58, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 416(%rdi), %ymm2
vpxor %ymm8, %ymm2, %ymm2
vpsllq $25, %ymm2, %ymm10
vpsrlq $39, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 608(%rdi), %ymm3
vpxor %ymm9, %ymm3, %ymm3
vpsllq $8, %ymm3, %ymm10
vpsrlq $56, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 640(%rdi), %ymm4
vpxor %ymm5, %ymm4, %ymm4
vpsllq $18, %ymm4, %ymm10
vpsrlq $46, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 320(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 352(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 384(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 416(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 448(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vmovdqu 128(%rdi), %ymm0
vpxor %ymm9, %ymm0, %ymm0
vpsllq $27, %ymm0, %ymm10
vpsrlq $37, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vmovdqu 160(%rdi), %ymm1
vpxor %ymm5, %ymm1, %ymm1
vpsllq $36, %ymm1, %ymm10
vpsrlq $28, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 352(%rdi), %ymm2
vpxor %ymm6, %ymm2, %ymm2
vpsllq $10, %ymm2, %ymm10
vpsrlq $54, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 544(%rdi), %ymm3
vpxor %ymm7, %ymm3, %ymm3
vpsllq $15, %ymm3, %ymm10
vpsrlq $49, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 736(%rdi), %ymm4
vpxor %ymm8, %ymm4, %ymm4
vpsllq $56, %ymm4, %ymm10
vpsrlq $8, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 480(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 512(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 544(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 576(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 608(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vmovdqu 64(%rdi), %ymm0
vpxor %ymm7, %ymm0, %ymm0
vpsllq $62, %ymm0, %ymm10
vpsrlq $2, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vmovdqu 256(%rdi), %ymm1
vpxor %ymm8, %ymm1, %ymm1
vpsllq $55, %ymm1, %ymm10
vpsrlq $9, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 448(%rdi), %ymm2
vpxor %ymm9, %ymm2, %ymm2
vpsllq $39, %ymm2, %ymm10
vpsrlq $25, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 480(%rdi), %ymm3
vpxor %ymm5, %ymm3, %ymm3
vpsllq $41, %ymm3, %ymm10
vpsrlq $23, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 672(%rdi), %ymm4
vpxor %ymm6, %ymm4, %ymm4
vpsllq $2, %ymm4, %ymm10
vpsrlq $62, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 640(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 672(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 704(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 736(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 768(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpsllq $1, %ymm12, %ymm10
vpsrlq $63, %ymm12, %ymm5
vpor %ymm10, %ymm5, %ymm5
vpxor %ymm15, %ymm5, %ymm5
vpsllq $1, %ymm13, %ymm10
vpsrlq $63, %ymm13, %ymm6
vpor %ymm10, %ymm6, %ymm6
vpxor %ymm11, %ymm6, %ymm6
vpsllq $1, %ymm14, %ymm10
vpsrlq $63, %ymm14, %ymm7
vpor %ymm10, %ymm7, %ymm7
vpxor %ymm12, %ymm7, %ymm7
vpsllq $1, %ymm15, %ymm10
vpsrlq $63, %ymm15, %ymm8
vpor %ymm10, %ymm8, %ymm8
vpxor %ymm13, %ymm8, %ymm8
vpsllq $1, %ymm11, %ymm10
vpsrlq $63, %ymm11, %ymm9
vpor %ymm10, %ymm9, %ymm9
vpxor %ymm14, %ymm9, %ymm9
vmovdqu 0(%rsi), %ymm0
vpxor %ymm5, %ymm0, %ymm0
vmovdqu 192(%rsi), %ymm1
vpxor %ymm6, %ymm1, %ymm1
vpsllq $44, %ymm1, %ymm10
vpsrlq $20, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 384(%rsi), %ymm2
vpxor %ymm7, %ymm2, %ymm2
vpsllq $43, %ymm2, %ymm10
vpsrlq $21, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 576(%rsi), %ymm3
vpxor %ymm8, %ymm3, %ymm3
vpsllq $21, %ymm3, %ymm10
vpsrlq $43, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 768(%rsi), %ymm4
vpxor %ymm9, %ymm4, %ymm4
vpsllq $14, %ymm4, %ymm10
vpsrlq $50, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpxor 32(%rdx), %ymm11, %ymm11
vmovdqu %ymm11, 0(%rdi)
vpandn %ymm3, %ymm2, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vmovdqu %ymm12, 32(%rdi)
vpandn %ymm4, %ymm3, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vmovdqu %ymm13, 64(%rdi)
vpandn %ymm0, %ymm4, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vmovdqu %ymm14, 96(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rdi)
vmovdqu 96(%rsi), %ymm0
vpxor %ymm8, %ymm0, %ymm0
vpsllq $28, %ymm0, %ymm10
vpsrlq $36, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vmovdqu 288(%rsi), %ymm1
vpxor %ymm9, %ymm1, %ymm1
vpsllq $20, %ymm1, %ymm10
vpsrlq $44, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 320(%rsi), %ymm2
vpxor %ymm5, %ymm2, %ymm2
vpsllq $3, %ymm2, %ymm10
vpsrlq $61, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 512(%rsi), %ymm3
vpxor %ymm6, %ymm3, %ymm3
vpsllq $45, %ymm3, %ymm10
vpsrlq $19, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 704(%rsi), %ymm4
vpxor %ymm7, %ymm4, %ymm4
vpsllq $61, %ymm4, %ymm10
vpsrlq $3, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 160(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 192(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 224(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 256(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 288(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vmovdqu 32(%rsi), %ymm0
vpxor %ymm6, %ymm0, %ymm0
vpsllq $1, %ymm0, %ymm10
vpsrlq $63, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vmovdqu 224(%rsi), %ymm1
vpxor %ymm7, %ymm1, %ymm1
vpsllq $6, %ymm1, %ymm10
vpsrlq $58, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 416(%rsi), %ymm2
vpxor %ymm8, %ymm2, %ymm2
vpsllq $25, %ymm2, %ymm10
vpsrlq $39, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 608(%rsi), %ymm3
vpxor %ymm9, %ymm3, %ymm3
vpsllq $8, %ymm3, %ymm10
vpsrlq $56, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 640(%rsi), %ymm4
vpxor %ymm5, %ymm4, %ymm4
vpsllq $18, %ymm4, %ymm10
vpsrlq $46, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 320(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 352(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 384(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 416(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 448(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vmovdqu 128(%rsi), %ymm0
vpxor %ymm9, %ymm0, %ymm0
vpsllq $27, %ymm0, %ymm10
vpsrlq $37, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vmovdqu 160(%rsi), %ymm1
vpxor %ymm5, %ymm1, %ymm1
vpsllq $36, %ymm1, %ymm10
vpsrlq $28, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 352(%rsi), %ymm2
vpxor %ymm6, %ymm2, %ymm2
vpsllq $10, %ymm2, %ymm10
vpsrlq $54, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 544(%rsi), %ymm3
vpxor %ymm7, %ymm3, %ymm3
vpsllq $15, %ymm3, %ymm10
vpsrlq $49, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 736(%rsi), %ymm4
vpxor %ymm8, %ymm4, %ymm4
vpsllq $56, %ymm4, %ymm10
vpsrlq $8, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 480(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 512(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 544(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 576(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 608(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vmovdqu 64(%rsi), %ymm0
vpxor %ymm7, %ymm0, %ymm0
vpsllq $62, %ymm0, %ymm10
vpsrlq $2, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vmovdqu 256(%rsi), %ymm1
vpxor %ymm8, %ymm1, %ymm1
vpsllq $55, %ymm1, %ymm10
vpsrlq $9, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vmovdqu 448(%rsi), %ymm2
vpxor %ymm9, %ymm2, %ymm2
vpsllq $39, %ymm2, %ymm10
vpsrlq $25, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vmovdqu 480(%rsi), %ymm3
vpxor %ymm5, %ymm3, %ymm3
vpsllq $41, %ymm3, %ymm10
vpsrlq $23, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vmovdqu 672(%rsi), %ymm4
vpxor %ymm6, %ymm4, %ymm4
vpsllq $2, %ymm4, %ymm10
vpsrlq $62, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 640(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 672(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 704(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 736(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 768(%rdi)
vpxor %ymm10, %ymm15, %ymm15
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kB
.p2align 4
kB:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpaddq %ymm12, %ymm12, %ymm10
vpsrlq $63, %ymm12, %ymm5
vpor %ymm10, %ymm5, %ymm5
vpxor %ymm15, %ymm5, %ymm5
vpaddq %ymm13, %ymm13, %ymm10
vpsrlq $63, %ymm13, %ymm6
vpor %ymm10, %ymm6, %ymm6
vpxor %ymm11, %ymm6, %ymm6
vpaddq %ymm14, %ymm14, %ymm10
vpsrlq $63, %ymm14, %ymm7
vpor %ymm10, %ymm7, %ymm7
vpxor %ymm12, %ymm7, %ymm7
vpaddq %ymm15, %ymm15, %ymm10
vpsrlq $63, %ymm15, %ymm8
vpor %ymm10, %ymm8, %ymm8
vpxor %ymm13, %ymm8, %ymm8
vpaddq %ymm11, %ymm11, %ymm10
vpsrlq $63, %ymm11, %ymm9
vpor %ymm10, %ymm9, %ymm9
vpxor %ymm14, %ymm9, %ymm9
vpxor 0(%rdi), %ymm5, %ymm0
vpxor 192(%rdi), %ymm6, %ymm1
vpsllq $44, %ymm1, %ymm10
vpsrlq $20, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 384(%rdi), %ymm7, %ymm2
vpsllq $43, %ymm2, %ymm10
vpsrlq $21, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 576(%rdi), %ymm8, %ymm3
vpsllq $21, %ymm3, %ymm10
vpsrlq $43, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 768(%rdi), %ymm9, %ymm4
vpsllq $14, %ymm4, %ymm10
vpsrlq $50, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpxor (%rdx), %ymm11, %ymm11
vmovdqu %ymm11, 0(%rsi)
vpandn %ymm3, %ymm2, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vmovdqu %ymm12, 32(%rsi)
vpandn %ymm4, %ymm3, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vmovdqu %ymm13, 64(%rsi)
vpandn %ymm0, %ymm4, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vmovdqu %ymm14, 96(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rsi)
vpxor 96(%rdi), %ymm8, %ymm0
vpsllq $28, %ymm0, %ymm10
vpsrlq $36, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 288(%rdi), %ymm9, %ymm1
vpsllq $20, %ymm1, %ymm10
vpsrlq $44, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 320(%rdi), %ymm5, %ymm2
vpsllq $3, %ymm2, %ymm10
vpsrlq $61, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 512(%rdi), %ymm6, %ymm3
vpsllq $45, %ymm3, %ymm10
vpsrlq $19, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 704(%rdi), %ymm7, %ymm4
vpsllq $61, %ymm4, %ymm10
vpsrlq $3, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 160(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 192(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 224(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 256(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 288(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 32(%rdi), %ymm6, %ymm0
vpaddq %ymm0, %ymm0, %ymm10
vpsrlq $63, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 224(%rdi), %ymm7, %ymm1
vpsllq $6, %ymm1, %ymm10
vpsrlq $58, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 416(%rdi), %ymm8, %ymm2
vpsllq $25, %ymm2, %ymm10
vpsrlq $39, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 608(%rdi), %ymm9, %ymm3
vpsllq $8, %ymm3, %ymm10
vpsrlq $56, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 640(%rdi), %ymm5, %ymm4
vpsllq $18, %ymm4, %ymm10
vpsrlq $46, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 320(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 352(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 384(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 416(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 448(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 128(%rdi), %ymm9, %ymm0
vpsllq $27, %ymm0, %ymm10
vpsrlq $37, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 160(%rdi), %ymm5, %ymm1
vpsllq $36, %ymm1, %ymm10
vpsrlq $28, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 352(%rdi), %ymm6, %ymm2
vpsllq $10, %ymm2, %ymm10
vpsrlq $54, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 544(%rdi), %ymm7, %ymm3
vpsllq $15, %ymm3, %ymm10
vpsrlq $49, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 736(%rdi), %ymm8, %ymm4
vpsllq $56, %ymm4, %ymm10
vpsrlq $8, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 480(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 512(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 544(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 576(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 608(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 64(%rdi), %ymm7, %ymm0
vpsllq $62, %ymm0, %ymm10
vpsrlq $2, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 256(%rdi), %ymm8, %ymm1
vpsllq $55, %ymm1, %ymm10
vpsrlq $9, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 448(%rdi), %ymm9, %ymm2
vpsllq $39, %ymm2, %ymm10
vpsrlq $25, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 480(%rdi), %ymm5, %ymm3
vpsllq $41, %ymm3, %ymm10
vpsrlq $23, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 672(%rdi), %ymm6, %ymm4
vpsllq $2, %ymm4, %ymm10
vpsrlq $62, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 640(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 672(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 704(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 736(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 768(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpaddq %ymm12, %ymm12, %ymm10
vpsrlq $63, %ymm12, %ymm5
vpor %ymm10, %ymm5, %ymm5
vpxor %ymm15, %ymm5, %ymm5
vpaddq %ymm13, %ymm13, %ymm10
vpsrlq $63, %ymm13, %ymm6
vpor %ymm10, %ymm6, %ymm6
vpxor %ymm11, %ymm6, %ymm6
vpaddq %ymm14, %ymm14, %ymm10
vpsrlq $63, %ymm14, %ymm7
vpor %ymm10, %ymm7, %ymm7
vpxor %ymm12, %ymm7, %ymm7
vpaddq %ymm15, %ymm15, %ymm10
vpsrlq $63, %ymm15, %ymm8
vpor %ymm10, %ymm8, %ymm8
vpxor %ymm13, %ymm8, %ymm8
vpaddq %ymm11, %ymm11, %ymm10
vpsrlq $63, %ymm11, %ymm9
vpor %ymm10, %ymm9, %ymm9
vpxor %ymm14, %ymm9, %ymm9
vpxor 0(%rsi), %ymm5, %ymm0
vpxor 192(%rsi), %ymm6, %ymm1
vpsllq $44, %ymm1, %ymm10
vpsrlq $20, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 384(%rsi), %ymm7, %ymm2
vpsllq $43, %ymm2, %ymm10
vpsrlq $21, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 576(%rsi), %ymm8, %ymm3
vpsllq $21, %ymm3, %ymm10
vpsrlq $43, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 768(%rsi), %ymm9, %ymm4
vpsllq $14, %ymm4, %ymm10
vpsrlq $50, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpxor 32(%rdx), %ymm11, %ymm11
vmovdqu %ymm11, 0(%rdi)
vpandn %ymm3, %ymm2, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vmovdqu %ymm12, 32(%rdi)
vpandn %ymm4, %ymm3, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vmovdqu %ymm13, 64(%rdi)
vpandn %ymm0, %ymm4, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vmovdqu %ymm14, 96(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rdi)
vpxor 96(%rsi), %ymm8, %ymm0
vpsllq $28, %ymm0, %ymm10
vpsrlq $36, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 288(%rsi), %ymm9, %ymm1
vpsllq $20, %ymm1, %ymm10
vpsrlq $44, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 320(%rsi), %ymm5, %ymm2
vpsllq $3, %ymm2, %ymm10
vpsrlq $61, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 512(%rsi), %ymm6, %ymm3
vpsllq $45, %ymm3, %ymm10
vpsrlq $19, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 704(%rsi), %ymm7, %ymm4
vpsllq $61, %ymm4, %ymm10
vpsrlq $3, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 160(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 192(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 224(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 256(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 288(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 32(%rsi), %ymm6, %ymm0
vpaddq %ymm0, %ymm0, %ymm10
vpsrlq $63, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 224(%rsi), %ymm7, %ymm1
vpsllq $6, %ymm1, %ymm10
vpsrlq $58, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 416(%rsi), %ymm8, %ymm2
vpsllq $25, %ymm2, %ymm10
vpsrlq $39, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 608(%rsi), %ymm9, %ymm3
vpsllq $8, %ymm3, %ymm10
vpsrlq $56, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 640(%rsi), %ymm5, %ymm4
vpsllq $18, %ymm4, %ymm10
vpsrlq $46, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 320(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 352(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 384(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 416(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 448(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 128(%rsi), %ymm9, %ymm0
vpsllq $27, %ymm0, %ymm10
vpsrlq $37, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 160(%rsi), %ymm5, %ymm1
vpsllq $36, %ymm1, %ymm10
vpsrlq $28, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 352(%rsi), %ymm6, %ymm2
vpsllq $10, %ymm2, %ymm10
vpsrlq $54, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 544(%rsi), %ymm7, %ymm3
vpsllq $15, %ymm3, %ymm10
vpsrlq $49, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 736(%rsi), %ymm8, %ymm4
vpsllq $56, %ymm4, %ymm10
vpsrlq $8, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 480(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 512(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 544(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 576(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 608(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 64(%rsi), %ymm7, %ymm0
vpsllq $62, %ymm0, %ymm10
vpsrlq $2, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 256(%rsi), %ymm8, %ymm1
vpsllq $55, %ymm1, %ymm10
vpsrlq $9, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 448(%rsi), %ymm9, %ymm2
vpsllq $39, %ymm2, %ymm10
vpsrlq $25, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 480(%rsi), %ymm5, %ymm3
vpsllq $41, %ymm3, %ymm10
vpsrlq $23, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 672(%rsi), %ymm6, %ymm4
vpsllq $2, %ymm4, %ymm10
vpsrlq $62, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 640(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 672(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 704(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 736(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 768(%rdi)
vpxor %ymm10, %ymm15, %ymm15
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kBs
.p2align 4
kBs:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpaddq %ymm12, %ymm12, %ymm10
vpsrlq $63, %ymm12, %ymm5
vpor %ymm10, %ymm5, %ymm5
vpxor %ymm15, %ymm5, %ymm5
vpaddq %ymm13, %ymm13, %ymm10
vpsrlq $63, %ymm13, %ymm6
vpor %ymm10, %ymm6, %ymm6
vpxor %ymm11, %ymm6, %ymm6
vpaddq %ymm14, %ymm14, %ymm10
vpsrlq $63, %ymm14, %ymm7
vpor %ymm10, %ymm7, %ymm7
vpxor %ymm12, %ymm7, %ymm7
vpaddq %ymm15, %ymm15, %ymm10
vpsrlq $63, %ymm15, %ymm8
vpor %ymm10, %ymm8, %ymm8
vpxor %ymm13, %ymm8, %ymm8
vpaddq %ymm11, %ymm11, %ymm10
vpsrlq $63, %ymm11, %ymm9
vpor %ymm10, %ymm9, %ymm9
vpxor %ymm14, %ymm9, %ymm9
vpxor 0(%rdi), %ymm5, %ymm0
vpxor 192(%rdi), %ymm6, %ymm1
vpsllq $44, %ymm1, %ymm10
vpsrlq $20, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 384(%rdi), %ymm7, %ymm2
vpsllq $43, %ymm2, %ymm10
vpsrlq $21, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 576(%rdi), %ymm8, %ymm3
vpsllq $21, %ymm3, %ymm10
vpsrlq $43, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 768(%rdi), %ymm9, %ymm4
vpsllq $14, %ymm4, %ymm10
vpsrlq $50, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpxor (%rdx), %ymm11, %ymm11
vmovdqu %ymm11, 0(%rsi)
vpandn %ymm3, %ymm2, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vmovdqu %ymm12, 32(%rsi)
vpandn %ymm4, %ymm3, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vmovdqu %ymm13, 64(%rsi)
vpandn %ymm0, %ymm4, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vmovdqu %ymm14, 96(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rsi)
vpxor 96(%rdi), %ymm8, %ymm0
vpsllq $28, %ymm0, %ymm10
vpsrlq $36, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 288(%rdi), %ymm9, %ymm1
vpsllq $20, %ymm1, %ymm10
vpsrlq $44, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 320(%rdi), %ymm5, %ymm2
vpsllq $3, %ymm2, %ymm10
vpsrlq $61, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 512(%rdi), %ymm6, %ymm3
vpsllq $45, %ymm3, %ymm10
vpsrlq $19, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 704(%rdi), %ymm7, %ymm4
vpsllq $61, %ymm4, %ymm10
vpsrlq $3, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 160(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 192(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 224(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 256(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 288(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 32(%rdi), %ymm6, %ymm0
vpaddq %ymm0, %ymm0, %ymm10
vpsrlq $63, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 224(%rdi), %ymm7, %ymm1
vpsllq $6, %ymm1, %ymm10
vpsrlq $58, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 416(%rdi), %ymm8, %ymm2
vpsllq $25, %ymm2, %ymm10
vpsrlq $39, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 608(%rdi), %ymm9, %ymm3
vpshufb kb_b1(%rip), %ymm3, %ymm3
vpxor 640(%rdi), %ymm5, %ymm4
vpsllq $18, %ymm4, %ymm10
vpsrlq $46, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 320(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 352(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 384(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 416(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 448(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 128(%rdi), %ymm9, %ymm0
vpsllq $27, %ymm0, %ymm10
vpsrlq $37, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 160(%rdi), %ymm5, %ymm1
vpsllq $36, %ymm1, %ymm10
vpsrlq $28, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 352(%rdi), %ymm6, %ymm2
vpsllq $10, %ymm2, %ymm10
vpsrlq $54, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 544(%rdi), %ymm7, %ymm3
vpsllq $15, %ymm3, %ymm10
vpsrlq $49, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 736(%rdi), %ymm8, %ymm4
vpshufb kb_b7(%rip), %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 480(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 512(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 544(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 576(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 608(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 64(%rdi), %ymm7, %ymm0
vpsllq $62, %ymm0, %ymm10
vpsrlq $2, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 256(%rdi), %ymm8, %ymm1
vpsllq $55, %ymm1, %ymm10
vpsrlq $9, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 448(%rdi), %ymm9, %ymm2
vpsllq $39, %ymm2, %ymm10
vpsrlq $25, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 480(%rdi), %ymm5, %ymm3
vpsllq $41, %ymm3, %ymm10
vpsrlq $23, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 672(%rdi), %ymm6, %ymm4
vpsllq $2, %ymm4, %ymm10
vpsrlq $62, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 640(%rsi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 672(%rsi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 704(%rsi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 736(%rsi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 768(%rsi)
vpxor %ymm10, %ymm15, %ymm15
vpaddq %ymm12, %ymm12, %ymm10
vpsrlq $63, %ymm12, %ymm5
vpor %ymm10, %ymm5, %ymm5
vpxor %ymm15, %ymm5, %ymm5
vpaddq %ymm13, %ymm13, %ymm10
vpsrlq $63, %ymm13, %ymm6
vpor %ymm10, %ymm6, %ymm6
vpxor %ymm11, %ymm6, %ymm6
vpaddq %ymm14, %ymm14, %ymm10
vpsrlq $63, %ymm14, %ymm7
vpor %ymm10, %ymm7, %ymm7
vpxor %ymm12, %ymm7, %ymm7
vpaddq %ymm15, %ymm15, %ymm10
vpsrlq $63, %ymm15, %ymm8
vpor %ymm10, %ymm8, %ymm8
vpxor %ymm13, %ymm8, %ymm8
vpaddq %ymm11, %ymm11, %ymm10
vpsrlq $63, %ymm11, %ymm9
vpor %ymm10, %ymm9, %ymm9
vpxor %ymm14, %ymm9, %ymm9
vpxor 0(%rsi), %ymm5, %ymm0
vpxor 192(%rsi), %ymm6, %ymm1
vpsllq $44, %ymm1, %ymm10
vpsrlq $20, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 384(%rsi), %ymm7, %ymm2
vpsllq $43, %ymm2, %ymm10
vpsrlq $21, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 576(%rsi), %ymm8, %ymm3
vpsllq $21, %ymm3, %ymm10
vpsrlq $43, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 768(%rsi), %ymm9, %ymm4
vpsllq $14, %ymm4, %ymm10
vpsrlq $50, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpxor 32(%rdx), %ymm11, %ymm11
vmovdqu %ymm11, 0(%rdi)
vpandn %ymm3, %ymm2, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vmovdqu %ymm12, 32(%rdi)
vpandn %ymm4, %ymm3, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vmovdqu %ymm13, 64(%rdi)
vpandn %ymm0, %ymm4, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vmovdqu %ymm14, 96(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rdi)
vpxor 96(%rsi), %ymm8, %ymm0
vpsllq $28, %ymm0, %ymm10
vpsrlq $36, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 288(%rsi), %ymm9, %ymm1
vpsllq $20, %ymm1, %ymm10
vpsrlq $44, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 320(%rsi), %ymm5, %ymm2
vpsllq $3, %ymm2, %ymm10
vpsrlq $61, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 512(%rsi), %ymm6, %ymm3
vpsllq $45, %ymm3, %ymm10
vpsrlq $19, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 704(%rsi), %ymm7, %ymm4
vpsllq $61, %ymm4, %ymm10
vpsrlq $3, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 160(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 192(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 224(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 256(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 288(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 32(%rsi), %ymm6, %ymm0
vpaddq %ymm0, %ymm0, %ymm10
vpsrlq $63, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 224(%rsi), %ymm7, %ymm1
vpsllq $6, %ymm1, %ymm10
vpsrlq $58, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 416(%rsi), %ymm8, %ymm2
vpsllq $25, %ymm2, %ymm10
vpsrlq $39, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 608(%rsi), %ymm9, %ymm3
vpshufb kb_b1(%rip), %ymm3, %ymm3
vpxor 640(%rsi), %ymm5, %ymm4
vpsllq $18, %ymm4, %ymm10
vpsrlq $46, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 320(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 352(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 384(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 416(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 448(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 128(%rsi), %ymm9, %ymm0
vpsllq $27, %ymm0, %ymm10
vpsrlq $37, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 160(%rsi), %ymm5, %ymm1
vpsllq $36, %ymm1, %ymm10
vpsrlq $28, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 352(%rsi), %ymm6, %ymm2
vpsllq $10, %ymm2, %ymm10
vpsrlq $54, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 544(%rsi), %ymm7, %ymm3
vpsllq $15, %ymm3, %ymm10
vpsrlq $49, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 736(%rsi), %ymm8, %ymm4
vpshufb kb_b7(%rip), %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 480(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 512(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 544(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 576(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 608(%rdi)
vpxor %ymm10, %ymm15, %ymm15
vpxor 64(%rsi), %ymm7, %ymm0
vpsllq $62, %ymm0, %ymm10
vpsrlq $2, %ymm0, %ymm0
vpor %ymm10, %ymm0, %ymm0
vpxor 256(%rsi), %ymm8, %ymm1
vpsllq $55, %ymm1, %ymm10
vpsrlq $9, %ymm1, %ymm1
vpor %ymm10, %ymm1, %ymm1
vpxor 448(%rsi), %ymm9, %ymm2
vpsllq $39, %ymm2, %ymm10
vpsrlq $25, %ymm2, %ymm2
vpor %ymm10, %ymm2, %ymm2
vpxor 480(%rsi), %ymm5, %ymm3
vpsllq $41, %ymm3, %ymm10
vpsrlq $23, %ymm3, %ymm3
vpor %ymm10, %ymm3, %ymm3
vpxor 672(%rsi), %ymm6, %ymm4
vpsllq $2, %ymm4, %ymm10
vpsrlq $62, %ymm4, %ymm4
vpor %ymm10, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm10
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm10, 640(%rdi)
vpxor %ymm10, %ymm11, %ymm11
vpandn %ymm3, %ymm2, %ymm10
vpxor %ymm1, %ymm10, %ymm10
vmovdqu %ymm10, 672(%rdi)
vpxor %ymm10, %ymm12, %ymm12
vpandn %ymm4, %ymm3, %ymm10
vpxor %ymm2, %ymm10, %ymm10
vmovdqu %ymm10, 704(%rdi)
vpxor %ymm10, %ymm13, %ymm13
vpandn %ymm0, %ymm4, %ymm10
vpxor %ymm3, %ymm10, %ymm10
vmovdqu %ymm10, 736(%rdi)
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm1, %ymm0, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm10, 768(%rdi)
vpxor %ymm10, %ymm15, %ymm15
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kC
.p2align 4
kC:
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
vpxor %ymm4, %ymm10, %ymm10
vpaddq %ymm1, %ymm1, %ymm15
vpxor %ymm15, %ymm10, %ymm10
vpsrlq $63, %ymm2, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpaddq %ymm2, %ymm2, %ymm15
vpxor %ymm15, %ymm11, %ymm11
vpsrlq $63, %ymm3, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vpaddq %ymm3, %ymm3, %ymm15
vpxor %ymm15, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm15, %ymm13, %ymm13
vpsrlq $63, %ymm0, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vpaddq %ymm0, %ymm0, %ymm15
vpxor %ymm15, %ymm14, %ymm14
vpxor 0(%rdi), %ymm10, %ymm0
vpxor 192(%rdi), %ymm11, %ymm1
vpsllq $44, %ymm1, %ymm15
vpsrlq $20, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 384(%rdi), %ymm12, %ymm2
vpsllq $43, %ymm2, %ymm15
vpsrlq $21, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 576(%rdi), %ymm13, %ymm3
vpsllq $21, %ymm3, %ymm15
vpsrlq $43, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm9, %ymm14, %ymm4
vpsllq $14, %ymm4, %ymm15
vpsrlq $50, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vpxor (%rdx), %ymm15, %ymm15
vmovdqu %ymm15, 0(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 32(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 64(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 96(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rsi)
vpxor 96(%rdi), %ymm13, %ymm0
vpsllq $28, %ymm0, %ymm15
vpsrlq $36, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 288(%rdi), %ymm14, %ymm1
vpsllq $20, %ymm1, %ymm15
vpsrlq $44, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 320(%rdi), %ymm10, %ymm2
vpsllq $3, %ymm2, %ymm15
vpsrlq $61, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 512(%rdi), %ymm11, %ymm3
vpsllq $45, %ymm3, %ymm15
vpsrlq $19, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm7, %ymm12, %ymm4
vpsllq $61, %ymm4, %ymm15
vpsrlq $3, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 224(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 256(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 288(%rsi)
vpxor 32(%rdi), %ymm11, %ymm0
vpaddq %ymm0, %ymm0, %ymm15
vpsrlq $63, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 224(%rdi), %ymm12, %ymm1
vpsllq $6, %ymm1, %ymm15
vpsrlq $58, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 416(%rdi), %ymm13, %ymm2
vpsllq $25, %ymm2, %ymm15
vpsrlq $39, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 608(%rdi), %ymm14, %ymm3
vpsllq $8, %ymm3, %ymm15
vpsrlq $56, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm5, %ymm10, %ymm4
vpsllq $18, %ymm4, %ymm15
vpsrlq $46, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 416(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 448(%rsi)
vpxor 128(%rdi), %ymm14, %ymm9
vpsllq $27, %ymm9, %ymm0
vpsrlq $37, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm9
vpxor 160(%rdi), %ymm10, %ymm7
vpsllq $36, %ymm7, %ymm1
vpsrlq $28, %ymm7, %ymm7
vpor %ymm1, %ymm7, %ymm7
vpxor 352(%rdi), %ymm11, %ymm5
vpsllq $10, %ymm5, %ymm2
vpsrlq $54, %ymm5, %ymm5
vpor %ymm2, %ymm5, %ymm5
vpxor 544(%rdi), %ymm12, %ymm15
vpsllq $15, %ymm15, %ymm3
vpsrlq $49, %ymm15, %ymm15
vpor %ymm3, %ymm15, %ymm15
vpxor %ymm8, %ymm13, %ymm8
vpsllq $56, %ymm8, %ymm4
vpsrlq $8, %ymm8, %ymm8
vpor %ymm4, %ymm8, %ymm8
vpandn %ymm5, %ymm7, %ymm0
vpxor %ymm9, %ymm0, %ymm0
vmovdqu %ymm0, 480(%rsi)
vpandn %ymm15, %ymm5, %ymm1
vpxor %ymm7, %ymm1, %ymm1
vmovdqu %ymm1, 512(%rsi)
vpandn %ymm8, %ymm15, %ymm2
vpxor %ymm5, %ymm2, %ymm2
vmovdqu %ymm2, 544(%rsi)
vpandn %ymm9, %ymm8, %ymm3
vpxor %ymm15, %ymm3, %ymm3
vmovdqu %ymm3, 576(%rsi)
vpandn %ymm7, %ymm9, %ymm4
vpxor %ymm8, %ymm4, %ymm4
vmovdqu %ymm4, 608(%rsi)
vpxor 0(%rsi), %ymm0, %ymm0
vpxor 32(%rsi), %ymm1, %ymm1
vpxor 64(%rsi), %ymm2, %ymm2
vpxor 96(%rsi), %ymm3, %ymm3
vpxor 128(%rsi), %ymm4, %ymm4
vpxor 160(%rsi), %ymm0, %ymm0
vpxor 192(%rsi), %ymm1, %ymm1
vpxor 224(%rsi), %ymm2, %ymm2
vpxor 256(%rsi), %ymm3, %ymm3
vpxor 288(%rsi), %ymm4, %ymm4
vpxor 320(%rsi), %ymm0, %ymm0
vpxor 352(%rsi), %ymm1, %ymm1
vpxor 384(%rsi), %ymm2, %ymm2
vpxor 416(%rsi), %ymm3, %ymm3
vpxor 448(%rsi), %ymm4, %ymm4
vpxor 64(%rdi), %ymm12, %ymm12
vpsllq $62, %ymm12, %ymm15
vpsrlq $2, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpxor 256(%rdi), %ymm13, %ymm13
vpsllq $55, %ymm13, %ymm15
vpsrlq $9, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm13
vpxor 448(%rdi), %ymm14, %ymm14
vpsllq $39, %ymm14, %ymm15
vpsrlq $25, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm14
vpxor 480(%rdi), %ymm10, %ymm10
vpsllq $41, %ymm10, %ymm15
vpsrlq $23, %ymm10, %ymm10
vpor %ymm15, %ymm10, %ymm10
vpxor %ymm6, %ymm11, %ymm11
vpsllq $2, %ymm11, %ymm15
vpsrlq $62, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm11
vpandn %ymm14, %ymm13, %ymm5
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm10, %ymm14, %ymm6
vpxor %ymm13, %ymm6, %ymm6
vpandn %ymm11, %ymm10, %ymm7
vpxor %ymm14, %ymm7, %ymm7
vpandn %ymm12, %ymm11, %ymm8
vpxor %ymm10, %ymm8, %ymm8
vpandn %ymm13, %ymm12, %ymm9
vpxor %ymm11, %ymm9, %ymm9
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm9, %ymm4, %ymm4
vpsrlq $63, %ymm1, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vpaddq %ymm1, %ymm1, %ymm15
vpxor %ymm15, %ymm10, %ymm10
vpsrlq $63, %ymm2, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpaddq %ymm2, %ymm2, %ymm15
vpxor %ymm15, %ymm11, %ymm11
vpsrlq $63, %ymm3, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vpaddq %ymm3, %ymm3, %ymm15
vpxor %ymm15, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm15, %ymm13, %ymm13
vpsrlq $63, %ymm0, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vpaddq %ymm0, %ymm0, %ymm15
vpxor %ymm15, %ymm14, %ymm14
vpxor 0(%rsi), %ymm10, %ymm0
vpxor 192(%rsi), %ymm11, %ymm1
vpsllq $44, %ymm1, %ymm15
vpsrlq $20, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 384(%rsi), %ymm12, %ymm2
vpsllq $43, %ymm2, %ymm15
vpsrlq $21, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 576(%rsi), %ymm13, %ymm3
vpsllq $21, %ymm3, %ymm15
vpsrlq $43, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm9, %ymm14, %ymm4
vpsllq $14, %ymm4, %ymm15
vpsrlq $50, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vpxor 32(%rdx), %ymm15, %ymm15
vmovdqu %ymm15, 0(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 32(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 64(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 96(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rdi)
vpxor 96(%rsi), %ymm13, %ymm0
vpsllq $28, %ymm0, %ymm15
vpsrlq $36, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 288(%rsi), %ymm14, %ymm1
vpsllq $20, %ymm1, %ymm15
vpsrlq $44, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 320(%rsi), %ymm10, %ymm2
vpsllq $3, %ymm2, %ymm15
vpsrlq $61, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 512(%rsi), %ymm11, %ymm3
vpsllq $45, %ymm3, %ymm15
vpsrlq $19, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm7, %ymm12, %ymm4
vpsllq $61, %ymm4, %ymm15
vpsrlq $3, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 224(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 256(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 288(%rdi)
vpxor 32(%rsi), %ymm11, %ymm0
vpaddq %ymm0, %ymm0, %ymm15
vpsrlq $63, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 224(%rsi), %ymm12, %ymm1
vpsllq $6, %ymm1, %ymm15
vpsrlq $58, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 416(%rsi), %ymm13, %ymm2
vpsllq $25, %ymm2, %ymm15
vpsrlq $39, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 608(%rsi), %ymm14, %ymm3
vpsllq $8, %ymm3, %ymm15
vpsrlq $56, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm5, %ymm10, %ymm4
vpsllq $18, %ymm4, %ymm15
vpsrlq $46, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 416(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 448(%rdi)
vpxor 128(%rsi), %ymm14, %ymm9
vpsllq $27, %ymm9, %ymm0
vpsrlq $37, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm9
vpxor 160(%rsi), %ymm10, %ymm7
vpsllq $36, %ymm7, %ymm1
vpsrlq $28, %ymm7, %ymm7
vpor %ymm1, %ymm7, %ymm7
vpxor 352(%rsi), %ymm11, %ymm5
vpsllq $10, %ymm5, %ymm2
vpsrlq $54, %ymm5, %ymm5
vpor %ymm2, %ymm5, %ymm5
vpxor 544(%rsi), %ymm12, %ymm15
vpsllq $15, %ymm15, %ymm3
vpsrlq $49, %ymm15, %ymm15
vpor %ymm3, %ymm15, %ymm15
vpxor %ymm8, %ymm13, %ymm8
vpsllq $56, %ymm8, %ymm4
vpsrlq $8, %ymm8, %ymm8
vpor %ymm4, %ymm8, %ymm8
vpandn %ymm5, %ymm7, %ymm0
vpxor %ymm9, %ymm0, %ymm0
vmovdqu %ymm0, 480(%rdi)
vpandn %ymm15, %ymm5, %ymm1
vpxor %ymm7, %ymm1, %ymm1
vmovdqu %ymm1, 512(%rdi)
vpandn %ymm8, %ymm15, %ymm2
vpxor %ymm5, %ymm2, %ymm2
vmovdqu %ymm2, 544(%rdi)
vpandn %ymm9, %ymm8, %ymm3
vpxor %ymm15, %ymm3, %ymm3
vmovdqu %ymm3, 576(%rdi)
vpandn %ymm7, %ymm9, %ymm4
vpxor %ymm8, %ymm4, %ymm4
vmovdqu %ymm4, 608(%rdi)
vpxor 0(%rdi), %ymm0, %ymm0
vpxor 32(%rdi), %ymm1, %ymm1
vpxor 64(%rdi), %ymm2, %ymm2
vpxor 96(%rdi), %ymm3, %ymm3
vpxor 128(%rdi), %ymm4, %ymm4
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 64(%rsi), %ymm12, %ymm12
vpsllq $62, %ymm12, %ymm15
vpsrlq $2, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpxor 256(%rsi), %ymm13, %ymm13
vpsllq $55, %ymm13, %ymm15
vpsrlq $9, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm13
vpxor 448(%rsi), %ymm14, %ymm14
vpsllq $39, %ymm14, %ymm15
vpsrlq $25, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm14
vpxor 480(%rsi), %ymm10, %ymm10
vpsllq $41, %ymm10, %ymm15
vpsrlq $23, %ymm10, %ymm10
vpor %ymm15, %ymm10, %ymm10
vpxor %ymm6, %ymm11, %ymm11
vpsllq $2, %ymm11, %ymm15
vpsrlq $62, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm11
vpandn %ymm14, %ymm13, %ymm5
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm10, %ymm14, %ymm6
vpxor %ymm13, %ymm6, %ymm6
vpandn %ymm11, %ymm10, %ymm7
vpxor %ymm14, %ymm7, %ymm7
vpandn %ymm12, %ymm11, %ymm8
vpxor %ymm10, %ymm8, %ymm8
vpandn %ymm13, %ymm12, %ymm9
vpxor %ymm11, %ymm9, %ymm9
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm9, %ymm4, %ymm4
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kCs
.p2align 4
kCs:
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
vpxor %ymm4, %ymm10, %ymm10
vpaddq %ymm1, %ymm1, %ymm15
vpxor %ymm15, %ymm10, %ymm10
vpsrlq $63, %ymm2, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpaddq %ymm2, %ymm2, %ymm15
vpxor %ymm15, %ymm11, %ymm11
vpsrlq $63, %ymm3, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vpaddq %ymm3, %ymm3, %ymm15
vpxor %ymm15, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm15, %ymm13, %ymm13
vpsrlq $63, %ymm0, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vpaddq %ymm0, %ymm0, %ymm15
vpxor %ymm15, %ymm14, %ymm14
vpxor 0(%rdi), %ymm10, %ymm0
vpxor 192(%rdi), %ymm11, %ymm1
vpsllq $44, %ymm1, %ymm15
vpsrlq $20, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 384(%rdi), %ymm12, %ymm2
vpsllq $43, %ymm2, %ymm15
vpsrlq $21, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 576(%rdi), %ymm13, %ymm3
vpsllq $21, %ymm3, %ymm15
vpsrlq $43, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm9, %ymm14, %ymm4
vpsllq $14, %ymm4, %ymm15
vpsrlq $50, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vpxor (%rdx), %ymm15, %ymm15
vmovdqu %ymm15, 0(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 32(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 64(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 96(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rsi)
vpxor 96(%rdi), %ymm13, %ymm0
vpsllq $28, %ymm0, %ymm15
vpsrlq $36, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 288(%rdi), %ymm14, %ymm1
vpsllq $20, %ymm1, %ymm15
vpsrlq $44, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 320(%rdi), %ymm10, %ymm2
vpsllq $3, %ymm2, %ymm15
vpsrlq $61, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 512(%rdi), %ymm11, %ymm3
vpsllq $45, %ymm3, %ymm15
vpsrlq $19, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm7, %ymm12, %ymm4
vpsllq $61, %ymm4, %ymm15
vpsrlq $3, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 224(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 256(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 288(%rsi)
vpxor 32(%rdi), %ymm11, %ymm0
vpaddq %ymm0, %ymm0, %ymm15
vpsrlq $63, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 224(%rdi), %ymm12, %ymm1
vpsllq $6, %ymm1, %ymm15
vpsrlq $58, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 416(%rdi), %ymm13, %ymm2
vpsllq $25, %ymm2, %ymm15
vpsrlq $39, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 608(%rdi), %ymm14, %ymm3
vpshufb kb_b1(%rip), %ymm3, %ymm3
vpxor %ymm5, %ymm10, %ymm4
vpsllq $18, %ymm4, %ymm15
vpsrlq $46, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 416(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 448(%rsi)
vpxor 128(%rdi), %ymm14, %ymm9
vpsllq $27, %ymm9, %ymm0
vpsrlq $37, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm9
vpxor 160(%rdi), %ymm10, %ymm7
vpsllq $36, %ymm7, %ymm1
vpsrlq $28, %ymm7, %ymm7
vpor %ymm1, %ymm7, %ymm7
vpxor 352(%rdi), %ymm11, %ymm5
vpsllq $10, %ymm5, %ymm2
vpsrlq $54, %ymm5, %ymm5
vpor %ymm2, %ymm5, %ymm5
vpxor 544(%rdi), %ymm12, %ymm15
vpsllq $15, %ymm15, %ymm3
vpsrlq $49, %ymm15, %ymm15
vpor %ymm3, %ymm15, %ymm15
vpxor %ymm8, %ymm13, %ymm8
vpshufb kb_b7(%rip), %ymm8, %ymm8
vpandn %ymm5, %ymm7, %ymm0
vpxor %ymm9, %ymm0, %ymm0
vmovdqu %ymm0, 480(%rsi)
vpandn %ymm15, %ymm5, %ymm1
vpxor %ymm7, %ymm1, %ymm1
vmovdqu %ymm1, 512(%rsi)
vpandn %ymm8, %ymm15, %ymm2
vpxor %ymm5, %ymm2, %ymm2
vmovdqu %ymm2, 544(%rsi)
vpandn %ymm9, %ymm8, %ymm3
vpxor %ymm15, %ymm3, %ymm3
vmovdqu %ymm3, 576(%rsi)
vpandn %ymm7, %ymm9, %ymm4
vpxor %ymm8, %ymm4, %ymm4
vmovdqu %ymm4, 608(%rsi)
vpxor 0(%rsi), %ymm0, %ymm0
vpxor 32(%rsi), %ymm1, %ymm1
vpxor 64(%rsi), %ymm2, %ymm2
vpxor 96(%rsi), %ymm3, %ymm3
vpxor 128(%rsi), %ymm4, %ymm4
vpxor 160(%rsi), %ymm0, %ymm0
vpxor 192(%rsi), %ymm1, %ymm1
vpxor 224(%rsi), %ymm2, %ymm2
vpxor 256(%rsi), %ymm3, %ymm3
vpxor 288(%rsi), %ymm4, %ymm4
vpxor 320(%rsi), %ymm0, %ymm0
vpxor 352(%rsi), %ymm1, %ymm1
vpxor 384(%rsi), %ymm2, %ymm2
vpxor 416(%rsi), %ymm3, %ymm3
vpxor 448(%rsi), %ymm4, %ymm4
vpxor 64(%rdi), %ymm12, %ymm12
vpsllq $62, %ymm12, %ymm15
vpsrlq $2, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpxor 256(%rdi), %ymm13, %ymm13
vpsllq $55, %ymm13, %ymm15
vpsrlq $9, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm13
vpxor 448(%rdi), %ymm14, %ymm14
vpsllq $39, %ymm14, %ymm15
vpsrlq $25, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm14
vpxor 480(%rdi), %ymm10, %ymm10
vpsllq $41, %ymm10, %ymm15
vpsrlq $23, %ymm10, %ymm10
vpor %ymm15, %ymm10, %ymm10
vpxor %ymm6, %ymm11, %ymm11
vpsllq $2, %ymm11, %ymm15
vpsrlq $62, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm11
vpandn %ymm14, %ymm13, %ymm5
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm10, %ymm14, %ymm6
vpxor %ymm13, %ymm6, %ymm6
vpandn %ymm11, %ymm10, %ymm7
vpxor %ymm14, %ymm7, %ymm7
vpandn %ymm12, %ymm11, %ymm8
vpxor %ymm10, %ymm8, %ymm8
vpandn %ymm13, %ymm12, %ymm9
vpxor %ymm11, %ymm9, %ymm9
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm9, %ymm4, %ymm4
vpsrlq $63, %ymm1, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vpaddq %ymm1, %ymm1, %ymm15
vpxor %ymm15, %ymm10, %ymm10
vpsrlq $63, %ymm2, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpaddq %ymm2, %ymm2, %ymm15
vpxor %ymm15, %ymm11, %ymm11
vpsrlq $63, %ymm3, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vpaddq %ymm3, %ymm3, %ymm15
vpxor %ymm15, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm15, %ymm13, %ymm13
vpsrlq $63, %ymm0, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vpaddq %ymm0, %ymm0, %ymm15
vpxor %ymm15, %ymm14, %ymm14
vpxor 0(%rsi), %ymm10, %ymm0
vpxor 192(%rsi), %ymm11, %ymm1
vpsllq $44, %ymm1, %ymm15
vpsrlq $20, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 384(%rsi), %ymm12, %ymm2
vpsllq $43, %ymm2, %ymm15
vpsrlq $21, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 576(%rsi), %ymm13, %ymm3
vpsllq $21, %ymm3, %ymm15
vpsrlq $43, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm9, %ymm14, %ymm4
vpsllq $14, %ymm4, %ymm15
vpsrlq $50, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vpxor 32(%rdx), %ymm15, %ymm15
vmovdqu %ymm15, 0(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 32(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 64(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 96(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rdi)
vpxor 96(%rsi), %ymm13, %ymm0
vpsllq $28, %ymm0, %ymm15
vpsrlq $36, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 288(%rsi), %ymm14, %ymm1
vpsllq $20, %ymm1, %ymm15
vpsrlq $44, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 320(%rsi), %ymm10, %ymm2
vpsllq $3, %ymm2, %ymm15
vpsrlq $61, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 512(%rsi), %ymm11, %ymm3
vpsllq $45, %ymm3, %ymm15
vpsrlq $19, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm7, %ymm12, %ymm4
vpsllq $61, %ymm4, %ymm15
vpsrlq $3, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 224(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 256(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 288(%rdi)
vpxor 32(%rsi), %ymm11, %ymm0
vpaddq %ymm0, %ymm0, %ymm15
vpsrlq $63, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 224(%rsi), %ymm12, %ymm1
vpsllq $6, %ymm1, %ymm15
vpsrlq $58, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 416(%rsi), %ymm13, %ymm2
vpsllq $25, %ymm2, %ymm15
vpsrlq $39, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 608(%rsi), %ymm14, %ymm3
vpshufb kb_b1(%rip), %ymm3, %ymm3
vpxor %ymm5, %ymm10, %ymm4
vpsllq $18, %ymm4, %ymm15
vpsrlq $46, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 416(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 448(%rdi)
vpxor 128(%rsi), %ymm14, %ymm9
vpsllq $27, %ymm9, %ymm0
vpsrlq $37, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm9
vpxor 160(%rsi), %ymm10, %ymm7
vpsllq $36, %ymm7, %ymm1
vpsrlq $28, %ymm7, %ymm7
vpor %ymm1, %ymm7, %ymm7
vpxor 352(%rsi), %ymm11, %ymm5
vpsllq $10, %ymm5, %ymm2
vpsrlq $54, %ymm5, %ymm5
vpor %ymm2, %ymm5, %ymm5
vpxor 544(%rsi), %ymm12, %ymm15
vpsllq $15, %ymm15, %ymm3
vpsrlq $49, %ymm15, %ymm15
vpor %ymm3, %ymm15, %ymm15
vpxor %ymm8, %ymm13, %ymm8
vpshufb kb_b7(%rip), %ymm8, %ymm8
vpandn %ymm5, %ymm7, %ymm0
vpxor %ymm9, %ymm0, %ymm0
vmovdqu %ymm0, 480(%rdi)
vpandn %ymm15, %ymm5, %ymm1
vpxor %ymm7, %ymm1, %ymm1
vmovdqu %ymm1, 512(%rdi)
vpandn %ymm8, %ymm15, %ymm2
vpxor %ymm5, %ymm2, %ymm2
vmovdqu %ymm2, 544(%rdi)
vpandn %ymm9, %ymm8, %ymm3
vpxor %ymm15, %ymm3, %ymm3
vmovdqu %ymm3, 576(%rdi)
vpandn %ymm7, %ymm9, %ymm4
vpxor %ymm8, %ymm4, %ymm4
vmovdqu %ymm4, 608(%rdi)
vpxor 0(%rdi), %ymm0, %ymm0
vpxor 32(%rdi), %ymm1, %ymm1
vpxor 64(%rdi), %ymm2, %ymm2
vpxor 96(%rdi), %ymm3, %ymm3
vpxor 128(%rdi), %ymm4, %ymm4
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 64(%rsi), %ymm12, %ymm12
vpsllq $62, %ymm12, %ymm15
vpsrlq $2, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpxor 256(%rsi), %ymm13, %ymm13
vpsllq $55, %ymm13, %ymm15
vpsrlq $9, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm13
vpxor 448(%rsi), %ymm14, %ymm14
vpsllq $39, %ymm14, %ymm15
vpsrlq $25, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm14
vpxor 480(%rsi), %ymm10, %ymm10
vpsllq $41, %ymm10, %ymm15
vpsrlq $23, %ymm10, %ymm10
vpor %ymm15, %ymm10, %ymm10
vpxor %ymm6, %ymm11, %ymm11
vpsllq $2, %ymm11, %ymm15
vpsrlq $62, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm11
vpandn %ymm14, %ymm13, %ymm5
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm10, %ymm14, %ymm6
vpxor %ymm13, %ymm6, %ymm6
vpandn %ymm11, %ymm10, %ymm7
vpxor %ymm14, %ymm7, %ymm7
vpandn %ymm12, %ymm11, %ymm8
vpxor %ymm10, %ymm8, %ymm8
vpandn %ymm13, %ymm12, %ymm9
vpxor %ymm11, %ymm9, %ymm9
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm9, %ymm4, %ymm4
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kD
.p2align 4
kD:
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
vpxor %ymm4, %ymm10, %ymm10
vpaddq %ymm1, %ymm1, %ymm15
vpxor %ymm15, %ymm10, %ymm10
vpsrlq $63, %ymm2, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpaddq %ymm2, %ymm2, %ymm15
vpxor %ymm15, %ymm11, %ymm11
vpsrlq $63, %ymm3, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vpaddq %ymm3, %ymm3, %ymm15
vpxor %ymm15, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm15, %ymm13, %ymm13
vpsrlq $63, %ymm0, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vpaddq %ymm0, %ymm0, %ymm15
vpxor %ymm15, %ymm14, %ymm14
vpxor 0(%rdi), %ymm10, %ymm0
vpsllq $36, %ymm0, %ymm15
vpsrlq $28, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 192(%rdi), %ymm11, %ymm1
vpshufb kb_b2(%rip), %ymm1, %ymm1
vpxor 384(%rdi), %ymm12, %ymm2
vpsllq $15, %ymm2, %ymm15
vpsrlq $49, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 576(%rdi), %ymm13, %ymm3
vpsllq $57, %ymm3, %ymm15
vpsrlq $7, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm9, %ymm14, %ymm4
vpsllq $50, %ymm4, %ymm15
vpsrlq $14, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vpxor (%rdx), %ymm15, %ymm15
vmovdqu %ymm15, 0(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 32(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 64(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 96(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rsi)
vpxor 96(%rdi), %ymm13, %ymm0
vpxor 288(%rdi), %ymm14, %ymm1
vpshufb kb_b7(%rip), %ymm1, %ymm1
vpxor 320(%rdi), %ymm10, %ymm2
vpsllq $39, %ymm2, %ymm15
vpsrlq $25, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 512(%rdi), %ymm11, %ymm3
vpsllq $17, %ymm3, %ymm15
vpsrlq $47, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm7, %ymm12, %ymm4
vpsllq $33, %ymm4, %ymm15
vpsrlq $31, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 224(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 256(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 288(%rsi)
vpxor 32(%rdi), %ymm11, %ymm0
vpsllq $37, %ymm0, %ymm15
vpsrlq $27, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 224(%rdi), %ymm12, %ymm1
vpsllq $42, %ymm1, %ymm15
vpsrlq $22, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 416(%rdi), %ymm13, %ymm2
vpsllq $61, %ymm2, %ymm15
vpsrlq $3, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 608(%rdi), %ymm14, %ymm3
vpsllq $44, %ymm3, %ymm15
vpsrlq $20, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm5, %ymm10, %ymm4
vpsllq $54, %ymm4, %ymm15
vpsrlq $10, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rsi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rsi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rsi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 416(%rsi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 448(%rsi)
vpxor 128(%rdi), %ymm14, %ymm9
vpsllq $63, %ymm9, %ymm0
vpsrlq $1, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm9
vpxor 160(%rdi), %ymm10, %ymm7
vpshufb kb_b1(%rip), %ymm7, %ymm7
vpxor 352(%rdi), %ymm11, %ymm5
vpsllq $46, %ymm5, %ymm2
vpsrlq $18, %ymm5, %ymm5
vpor %ymm2, %ymm5, %ymm5
vpxor 544(%rdi), %ymm12, %ymm15
vpsllq $51, %ymm15, %ymm3
vpsrlq $13, %ymm15, %ymm15
vpor %ymm3, %ymm15, %ymm15
vpxor %ymm8, %ymm13, %ymm8
vpsllq $28, %ymm8, %ymm4
vpsrlq $36, %ymm8, %ymm8
vpor %ymm4, %ymm8, %ymm8
vpandn %ymm5, %ymm7, %ymm0
vpxor %ymm9, %ymm0, %ymm0
vmovdqu %ymm0, 480(%rsi)
vpandn %ymm15, %ymm5, %ymm1
vpxor %ymm7, %ymm1, %ymm1
vmovdqu %ymm1, 512(%rsi)
vpandn %ymm8, %ymm15, %ymm2
vpxor %ymm5, %ymm2, %ymm2
vmovdqu %ymm2, 544(%rsi)
vpandn %ymm9, %ymm8, %ymm3
vpxor %ymm15, %ymm3, %ymm3
vmovdqu %ymm3, 576(%rsi)
vpandn %ymm7, %ymm9, %ymm4
vpxor %ymm8, %ymm4, %ymm4
vmovdqu %ymm4, 608(%rsi)
vpxor 0(%rsi), %ymm0, %ymm0
vpxor 32(%rsi), %ymm1, %ymm1
vpxor 64(%rsi), %ymm2, %ymm2
vpxor 96(%rsi), %ymm3, %ymm3
vpxor 128(%rsi), %ymm4, %ymm4
vpxor 160(%rsi), %ymm0, %ymm0
vpxor 192(%rsi), %ymm1, %ymm1
vpxor 224(%rsi), %ymm2, %ymm2
vpxor 256(%rsi), %ymm3, %ymm3
vpxor 288(%rsi), %ymm4, %ymm4
vpxor 320(%rsi), %ymm0, %ymm0
vpxor 352(%rsi), %ymm1, %ymm1
vpxor 384(%rsi), %ymm2, %ymm2
vpxor 416(%rsi), %ymm3, %ymm3
vpxor 448(%rsi), %ymm4, %ymm4
vpxor 64(%rdi), %ymm12, %ymm12
vpsllq $34, %ymm12, %ymm15
vpsrlq $30, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpxor 256(%rdi), %ymm13, %ymm13
vpsllq $27, %ymm13, %ymm15
vpsrlq $37, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm13
vpxor 448(%rdi), %ymm14, %ymm14
vpsllq $11, %ymm14, %ymm15
vpsrlq $53, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm14
vpxor 480(%rdi), %ymm10, %ymm10
vpsllq $13, %ymm10, %ymm15
vpsrlq $51, %ymm10, %ymm10
vpor %ymm15, %ymm10, %ymm10
vpxor %ymm6, %ymm11, %ymm11
vpsllq $38, %ymm11, %ymm15
vpsrlq $26, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm11
vpandn %ymm14, %ymm13, %ymm5
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm10, %ymm14, %ymm6
vpxor %ymm13, %ymm6, %ymm6
vpandn %ymm11, %ymm10, %ymm7
vpxor %ymm14, %ymm7, %ymm7
vpandn %ymm12, %ymm11, %ymm8
vpxor %ymm10, %ymm8, %ymm8
vpandn %ymm13, %ymm12, %ymm9
vpxor %ymm11, %ymm9, %ymm9
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm9, %ymm4, %ymm4
vpsrlq $63, %ymm1, %ymm10
vpxor %ymm4, %ymm10, %ymm10
vpaddq %ymm1, %ymm1, %ymm15
vpxor %ymm15, %ymm10, %ymm10
vpsrlq $63, %ymm2, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vpaddq %ymm2, %ymm2, %ymm15
vpxor %ymm15, %ymm11, %ymm11
vpsrlq $63, %ymm3, %ymm12
vpxor %ymm1, %ymm12, %ymm12
vpaddq %ymm3, %ymm3, %ymm15
vpxor %ymm15, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm15, %ymm13, %ymm13
vpsrlq $63, %ymm0, %ymm14
vpxor %ymm3, %ymm14, %ymm14
vpaddq %ymm0, %ymm0, %ymm15
vpxor %ymm15, %ymm14, %ymm14
vpxor 0(%rsi), %ymm10, %ymm0
vpsllq $28, %ymm0, %ymm15
vpsrlq $36, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 192(%rsi), %ymm11, %ymm1
vpshufb kb_b1(%rip), %ymm1, %ymm1
vpxor 384(%rsi), %ymm12, %ymm2
vpsllq $7, %ymm2, %ymm15
vpsrlq $57, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 576(%rsi), %ymm13, %ymm3
vpsllq $49, %ymm3, %ymm15
vpsrlq $15, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm9, %ymm14, %ymm4
vpsllq $42, %ymm4, %ymm15
vpsrlq $22, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vpxor 32(%rdx), %ymm15, %ymm15
vmovdqu %ymm15, 0(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 32(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 64(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 96(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 128(%rdi)
vpxor 96(%rsi), %ymm13, %ymm0
vpshufb kb_b7(%rip), %ymm0, %ymm0
vpxor 288(%rsi), %ymm14, %ymm1
vpshufb kb_b6(%rip), %ymm1, %ymm1
vpxor 320(%rsi), %ymm10, %ymm2
vpsllq $31, %ymm2, %ymm15
vpsrlq $33, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 512(%rsi), %ymm11, %ymm3
vpsllq $9, %ymm3, %ymm15
vpsrlq $55, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm7, %ymm12, %ymm4
vpsllq $25, %ymm4, %ymm15
vpsrlq $39, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 224(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 256(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 288(%rdi)
vpxor 32(%rsi), %ymm11, %ymm0
vpsllq $29, %ymm0, %ymm15
vpsrlq $35, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpxor 224(%rsi), %ymm12, %ymm1
vpsllq $34, %ymm1, %ymm15
vpsrlq $30, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpxor 416(%rsi), %ymm13, %ymm2
vpsllq $53, %ymm2, %ymm15
vpsrlq $11, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpxor 608(%rsi), %ymm14, %ymm3
vpsllq $36, %ymm3, %ymm15
vpsrlq $28, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor %ymm5, %ymm10, %ymm4
vpsllq $46, %ymm4, %ymm15
vpsrlq $18, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm2, %ymm1, %ymm15
vpxor %ymm0, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rdi)
vpandn %ymm3, %ymm2, %ymm15
vpxor %ymm1, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rdi)
vpandn %ymm4, %ymm3, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rdi)
vpandn %ymm0, %ymm4, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 416(%rdi)
vpandn %ymm1, %ymm0, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 448(%rdi)
vpxor 128(%rsi), %ymm14, %ymm9
vpsllq $55, %ymm9, %ymm0
vpsrlq $9, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm9
vpxor 160(%rsi), %ymm10, %ymm7
vpxor 352(%rsi), %ymm11, %ymm5
vpsllq $38, %ymm5, %ymm2
vpsrlq $26, %ymm5, %ymm5
vpor %ymm2, %ymm5, %ymm5
vpxor 544(%rsi), %ymm12, %ymm15
vpsllq $43, %ymm15, %ymm3
vpsrlq $21, %ymm15, %ymm15
vpor %ymm3, %ymm15, %ymm15
vpxor %ymm8, %ymm13, %ymm8
vpsllq $20, %ymm8, %ymm4
vpsrlq $44, %ymm8, %ymm8
vpor %ymm4, %ymm8, %ymm8
vpandn %ymm5, %ymm7, %ymm0
vpxor %ymm9, %ymm0, %ymm0
vmovdqu %ymm0, 480(%rdi)
vpandn %ymm15, %ymm5, %ymm1
vpxor %ymm7, %ymm1, %ymm1
vmovdqu %ymm1, 512(%rdi)
vpandn %ymm8, %ymm15, %ymm2
vpxor %ymm5, %ymm2, %ymm2
vmovdqu %ymm2, 544(%rdi)
vpandn %ymm9, %ymm8, %ymm3
vpxor %ymm15, %ymm3, %ymm3
vmovdqu %ymm3, 576(%rdi)
vpandn %ymm7, %ymm9, %ymm4
vpxor %ymm8, %ymm4, %ymm4
vmovdqu %ymm4, 608(%rdi)
vpxor 0(%rdi), %ymm0, %ymm0
vpxor 32(%rdi), %ymm1, %ymm1
vpxor 64(%rdi), %ymm2, %ymm2
vpxor 96(%rdi), %ymm3, %ymm3
vpxor 128(%rdi), %ymm4, %ymm4
vpxor 160(%rdi), %ymm0, %ymm0
vpxor 192(%rdi), %ymm1, %ymm1
vpxor 224(%rdi), %ymm2, %ymm2
vpxor 256(%rdi), %ymm3, %ymm3
vpxor 288(%rdi), %ymm4, %ymm4
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 352(%rdi), %ymm1, %ymm1
vpxor 384(%rdi), %ymm2, %ymm2
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 64(%rsi), %ymm12, %ymm12
vpsllq $26, %ymm12, %ymm15
vpsrlq $38, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpxor 256(%rsi), %ymm13, %ymm13
vpsllq $19, %ymm13, %ymm15
vpsrlq $45, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm13
vpxor 448(%rsi), %ymm14, %ymm14
vpsllq $3, %ymm14, %ymm15
vpsrlq $61, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm14
vpxor 480(%rsi), %ymm10, %ymm10
vpsllq $5, %ymm10, %ymm15
vpsrlq $59, %ymm10, %ymm10
vpor %ymm15, %ymm10, %ymm10
vpxor %ymm6, %ymm11, %ymm11
vpsllq $30, %ymm11, %ymm15
vpsrlq $34, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm11
vpandn %ymm14, %ymm13, %ymm5
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm10, %ymm14, %ymm6
vpxor %ymm13, %ymm6, %ymm6
vpandn %ymm11, %ymm10, %ymm7
vpxor %ymm14, %ymm7, %ymm7
vpandn %ymm12, %ymm11, %ymm8
vpxor %ymm10, %ymm8, %ymm8
vpandn %ymm13, %ymm12, %ymm9
vpxor %ymm11, %ymm9, %ymm9
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm9, %ymm4, %ymm4
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.section .rodata
.p2align 5
.globl kb_b1
kb_b1: .byte 7,0,1,2,3,4,5,6,15,8,9,10,11,12,13,14,7,0,1,2,3,4,5,6,15,8,9,10,11,12,13,14
.globl kb_b2
kb_b2: .byte 6,7,0,1,2,3,4,5,14,15,8,9,10,11,12,13,6,7,0,1,2,3,4,5,14,15,8,9,10,11,12,13
.globl kb_b3
kb_b3: .byte 5,6,7,0,1,2,3,4,13,14,15,8,9,10,11,12,5,6,7,0,1,2,3,4,13,14,15,8,9,10,11,12
.globl kb_b4
kb_b4: .byte 4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11
.globl kb_b5
kb_b5: .byte 3,4,5,6,7,0,1,2,11,12,13,14,15,8,9,10,3,4,5,6,7,0,1,2,11,12,13,14,15,8,9,10
.globl kb_b6
kb_b6: .byte 2,3,4,5,6,7,0,1,10,11,12,13,14,15,8,9,2,3,4,5,6,7,0,1,10,11,12,13,14,15,8,9
.globl kb_b7
kb_b7: .byte 1,2,3,4,5,6,7,0,9,10,11,12,13,14,15,8,1,2,3,4,5,6,7,0,9,10,11,12,13,14,15,8
.text
.globl kB_12_7
.p2align 4
kB_12_7:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpaddq %ymm13, %ymm13, %ymm4
vpsrlq $63, %ymm13, %ymm0
vpaddq %ymm14, %ymm14, %ymm10
vpsrlq $63, %ymm14, %ymm1
vpor %ymm4, %ymm0, %ymm2
vpor %ymm10, %ymm1, %ymm10
vpaddq %ymm12, %ymm12, %ymm5
vpsrlq $63, %ymm12, %ymm8
vpxor %ymm11, %ymm2, %ymm2
vpxor %ymm12, %ymm10, %ymm1
vpor %ymm5, %ymm8, %ymm6
vpaddq %ymm15, %ymm15, %ymm8
vpxor %ymm15, %ymm6, %ymm7
vpxor 192(%rdi), %ymm2, %ymm10
vpsrlq $63, %ymm15, %ymm6
vpxor 384(%rdi), %ymm1, %ymm0
vpaddq %ymm11, %ymm11, %ymm9
vpsrlq $63, %ymm11, %ymm3
vpxor 0(%rdi), %ymm7, %ymm4
vpor %ymm8, %ymm6, %ymm11
vpor %ymm9, %ymm3, %ymm5
vpxor %ymm13, %ymm11, %ymm8
vpxor %ymm14, %ymm5, %ymm5
vpxor 576(%rdi), %ymm8, %ymm9
vpxor 768(%rdi), %ymm5, %ymm3
vpsllq $44, %ymm10, %ymm6
vpsrlq $20, %ymm10, %ymm10
vpsllq $43, %ymm0, %ymm14
vpor %ymm6, %ymm10, %ymm10
vpsrlq $21, %ymm0, %ymm0
vpor %ymm14, %ymm0, %ymm0
vpandn %ymm0, %ymm10, %ymm6
vpsllq $21, %ymm9, %ymm15
vpsrlq $43, %ymm9, %ymm9
vpxor %ymm4, %ymm6, %ymm6
vpor %ymm15, %ymm9, %ymm9
vpsllq $14, %ymm3, %ymm15
vpsrlq $50, %ymm3, %ymm3
vpor %ymm15, %ymm3, %ymm3
vpxor (%rdx), %ymm6, %ymm6
vpandn %ymm9, %ymm0, %ymm15
vpandn %ymm10, %ymm4, %ymm13
vpxor %ymm10, %ymm15, %ymm10
vpandn %ymm4, %ymm3, %ymm4
vpandn %ymm3, %ymm9, %ymm11
vpxor %ymm3, %ymm13, %ymm3
vpxor %ymm0, %ymm11, %ymm0
vpxor %ymm9, %ymm4, %ymm9
vmovdqu %ymm10, 32(%rsi)
vmovdqu %ymm9, 96(%rsi)
vmovdqu %ymm0, 64(%rsi)
vmovdqu %ymm6, 0(%rsi)
vpxor 96(%rdi), %ymm8, %ymm4
vpxor 320(%rdi), %ymm7, %ymm12
vpxor 288(%rdi), %ymm5, %ymm13
vmovdqu %ymm3, 128(%rsi)
vpxor 512(%rdi), %ymm2, %ymm11
vpsllq $28, %ymm4, %ymm15
vpsrlq $36, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpxor 704(%rdi), %ymm1, %ymm15
vpsllq $20, %ymm13, %ymm14
vpsrlq $44, %ymm13, %ymm13
vpor %ymm14, %ymm13, %ymm14
vpsllq $3, %ymm12, %ymm13
vpsrlq $61, %ymm12, %ymm12
vpor %ymm13, %ymm12, %ymm13
vpsllq $45, %ymm11, %ymm12
vpsrlq $19, %ymm11, %ymm11
vpor %ymm12, %ymm11, %ymm12
vpsllq $61, %ymm15, %ymm11
vpsrlq $3, %ymm15, %ymm15
vpor %ymm11, %ymm15, %ymm11
vpandn %ymm13, %ymm14, %ymm15
vpxor %ymm4, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rsi)
vpxor %ymm15, %ymm6, %ymm6
vpandn %ymm12, %ymm13, %ymm15
vpxor %ymm14, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rsi)
vpxor %ymm15, %ymm10, %ymm10
vpandn %ymm11, %ymm12, %ymm15
vpxor %ymm13, %ymm15, %ymm13
vmovdqu %ymm13, 224(%rsi)
vpxor %ymm13, %ymm0, %ymm0
vpxor 32(%rdi), %ymm2, %ymm15
vpandn %ymm4, %ymm11, %ymm13
vpandn %ymm14, %ymm4, %ymm4
vpxor %ymm12, %ymm13, %ymm12
vpxor %ymm11, %ymm4, %ymm4
vpxor 224(%rdi), %ymm1, %ymm14
vpxor %ymm12, %ymm9, %ymm9
vmovdqu %ymm12, 256(%rsi)
vpxor 416(%rdi), %ymm8, %ymm11
vpxor %ymm4, %ymm3, %ymm3
vmovdqu %ymm4, 288(%rsi)
vpxor 608(%rdi), %ymm5, %ymm4
vpaddq %ymm15, %ymm15, %ymm13
vpsrlq $63, %ymm15, %ymm12
vpor %ymm13, %ymm12, %ymm12
vpxor 640(%rdi), %ymm7, %ymm15
vpsllq $6, %ymm14, %ymm13
vpsrlq $58, %ymm14, %ymm14
vpor %ymm13, %ymm14, %ymm14
vpsllq $25, %ymm11, %ymm13
vpsrlq $39, %ymm11, %ymm11
vpor %ymm13, %ymm11, %ymm11
vpsllq $8, %ymm4, %ymm13
vpsrlq $56, %ymm4, %ymm4
vpor %ymm13, %ymm4, %ymm4
vpsllq $18, %ymm15, %ymm13
vpsrlq $46, %ymm15, %ymm15
vpor %ymm13, %ymm15, %ymm13
vpandn %ymm11, %ymm14, %ymm15
vpxor %ymm12, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rsi)
vpxor %ymm15, %ymm6, %ymm6
vpandn %ymm4, %ymm11, %ymm15
vpxor %ymm14, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rsi)
vpxor %ymm15, %ymm10, %ymm10
vpandn %ymm13, %ymm4, %ymm15
vpxor %ymm11, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rsi)
vpxor %ymm15, %ymm0, %ymm0
vpxor 128(%rdi), %ymm5, %ymm15
vpandn %ymm12, %ymm13, %ymm11
vpandn %ymm14, %ymm12, %ymm14
vpxor %ymm4, %ymm11, %ymm4
vpxor %ymm13, %ymm14, %ymm14
vpxor 160(%rdi), %ymm7, %ymm13
vpxor %ymm4, %ymm9, %ymm9
vmovdqu %ymm4, 416(%rsi)
vpxor 352(%rdi), %ymm2, %ymm4
vpxor %ymm14, %ymm3, %ymm3
vmovdqu %ymm14, 448(%rsi)
vpxor 544(%rdi), %ymm1, %ymm12
vpsllq $27, %ymm15, %ymm11
vpsrlq $37, %ymm15, %ymm15
vpor %ymm11, %ymm15, %ymm11
vpxor 736(%rdi), %ymm8, %ymm15
vpsllq $36, %ymm13, %ymm14
vpsrlq $28, %ymm13, %ymm13
vpor %ymm14, %ymm13, %ymm14
vpsllq $10, %ymm4, %ymm13
vpsrlq $54, %ymm4, %ymm4
vpor %ymm13, %ymm4, %ymm4
vpsllq $15, %ymm12, %ymm13
vpsrlq $49, %ymm12, %ymm12
vpor %ymm13, %ymm12, %ymm12
vpsllq $56, %ymm15, %ymm13
vpsrlq $8, %ymm15, %ymm15
vpor %ymm13, %ymm15, %ymm15
vpandn %ymm4, %ymm14, %ymm13
vpxor %ymm11, %ymm13, %ymm13
vmovdqu %ymm13, 480(%rsi)
vpxor %ymm13, %ymm6, %ymm6
vpandn %ymm12, %ymm4, %ymm13
vpxor %ymm14, %ymm13, %ymm13
vmovdqu %ymm13, 512(%rsi)
vpxor %ymm13, %ymm10, %ymm10
vpandn %ymm15, %ymm12, %ymm13
vpxor %ymm4, %ymm13, %ymm4
vmovdqu %ymm4, 544(%rsi)
vpxor %ymm4, %ymm0, %ymm4
vpxor 64(%rdi), %ymm1, %ymm1
vpandn %ymm14, %ymm11, %ymm0
vpandn %ymm11, %ymm15, %ymm14
vpxor %ymm12, %ymm14, %ymm13
vpxor 256(%rdi), %ymm8, %ymm8
vpxor %ymm15, %ymm0, %ymm0
vpxor %ymm13, %ymm9, %ymm9
vmovdqu %ymm13, 576(%rsi)
vpxor 448(%rdi), %ymm5, %ymm5
vpxor %ymm0, %ymm3, %ymm3
vmovdqu %ymm0, 608(%rsi)
vpxor 480(%rdi), %ymm7, %ymm7
vpsllq $62, %ymm1, %ymm15
vpsrlq $2, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm0
vpxor 672(%rdi), %ymm2, %ymm2
vpsllq $55, %ymm8, %ymm1
vpsrlq $9, %ymm8, %ymm8
vpsllq $39, %ymm5, %ymm12
vpor %ymm1, %ymm8, %ymm1
vpsrlq $25, %ymm5, %ymm5
vpsllq $41, %ymm7, %ymm8
vpor %ymm12, %ymm5, %ymm5
vpsrlq $23, %ymm7, %ymm7
vpor %ymm8, %ymm7, %ymm8
vpandn %ymm5, %ymm1, %ymm7
vpandn %ymm8, %ymm5, %ymm13
vpxor %ymm0, %ymm7, %ymm7
vpxor %ymm1, %ymm13, %ymm15
vpxor %ymm7, %ymm6, %ymm13
vmovdqu %ymm7, 640(%rsi)
vpxor %ymm15, %ymm10, %ymm6
vmovdqu %ymm15, 672(%rsi)
vpsllq $2, %ymm2, %ymm7
vpsrlq $62, %ymm2, %ymm10
vpor %ymm7, %ymm10, %ymm10
vpandn %ymm1, %ymm0, %ymm7
vpandn %ymm10, %ymm8, %ymm2
vpandn %ymm0, %ymm10, %ymm0
vpxor %ymm10, %ymm7, %ymm1
vpaddq %ymm6, %ymm6, %ymm10
vpxor %ymm5, %ymm2, %ymm5
vpxor %ymm8, %ymm0, %ymm7
vpsrlq $63, %ymm6, %ymm0
vpxor %ymm1, %ymm3, %ymm8
vmovdqu %ymm1, 768(%rsi)
vpxor %ymm5, %ymm4, %ymm4
vpxor %ymm7, %ymm9, %ymm1
vmovdqu %ymm5, 704(%rsi)
vpor %ymm10, %ymm0, %ymm10
vpaddq %ymm4, %ymm4, %ymm3
vpsrlq $63, %ymm4, %ymm2
vpxor %ymm8, %ymm10, %ymm5
vmovdqu %ymm7, 736(%rsi)
vpaddq %ymm1, %ymm1, %ymm7
vpsrlq $63, %ymm1, %ymm10
vpor %ymm3, %ymm2, %ymm3
vpaddq %ymm8, %ymm8, %ymm9
vpsrlq $63, %ymm8, %ymm0
vpor %ymm7, %ymm10, %ymm7
vpxor %ymm13, %ymm3, %ymm3
vpxor 0(%rsi), %ymm5, %ymm2
vpaddq %ymm13, %ymm13, %ymm8
vpxor %ymm6, %ymm7, %ymm10
vpxor 192(%rsi), %ymm3, %ymm7
vpsrlq $63, %ymm13, %ymm6
vpor %ymm9, %ymm0, %ymm9
vpxor 384(%rsi), %ymm10, %ymm0
vpor %ymm8, %ymm6, %ymm6
vpxor %ymm4, %ymm9, %ymm8
vpxor %ymm1, %ymm6, %ymm9
vpxor 576(%rsi), %ymm8, %ymm4
vpxor 768(%rsi), %ymm9, %ymm6
vpsllq $44, %ymm7, %ymm1
vpsrlq $20, %ymm7, %ymm7
vpsllq $43, %ymm0, %ymm14
vpor %ymm1, %ymm7, %ymm1
vpsrlq $21, %ymm0, %ymm0
vpor %ymm14, %ymm0, %ymm7
vpsllq $21, %ymm4, %ymm0
vpsrlq $43, %ymm4, %ymm4
vpandn %ymm7, %ymm1, %ymm15
vpor %ymm0, %ymm4, %ymm0
vpsllq $14, %ymm6, %ymm4
vpsrlq $50, %ymm6, %ymm6
vpxor %ymm2, %ymm15, %ymm13
vpor %ymm4, %ymm6, %ymm4
vpandn %ymm1, %ymm2, %ymm6
vpandn %ymm0, %ymm7, %ymm12
vpxor 32(%rdx), %ymm13, %ymm13
vpxor %ymm1, %ymm12, %ymm1
vpandn %ymm2, %ymm4, %ymm2
vpxor %ymm4, %ymm6, %ymm6
vpandn %ymm4, %ymm0, %ymm4
vpxor %ymm0, %ymm2, %ymm0
vmovdqu %ymm1, 32(%rdi)
vpxor %ymm7, %ymm4, %ymm4
vmovdqu %ymm0, 96(%rdi)
vmovdqu %ymm4, 64(%rdi)
vmovdqu %ymm13, 0(%rdi)
vpxor 96(%rsi), %ymm8, %ymm2
vpxor 288(%rsi), %ymm9, %ymm7
vpxor 320(%rsi), %ymm5, %ymm12
vmovdqu %ymm6, 128(%rdi)
vpxor 512(%rsi), %ymm3, %ymm15
vpsllq $28, %ymm2, %ymm14
vpsrlq $36, %ymm2, %ymm2
vpor %ymm14, %ymm2, %ymm2
vpxor 704(%rsi), %ymm10, %ymm11
vpsllq $20, %ymm7, %ymm14
vpsrlq $44, %ymm7, %ymm7
vpor %ymm14, %ymm7, %ymm7
vpsllq $3, %ymm12, %ymm14
vpsrlq $61, %ymm12, %ymm12
vpor %ymm14, %ymm12, %ymm14
vpsllq $45, %ymm15, %ymm12
vpsrlq $19, %ymm15, %ymm15
vpor %ymm12, %ymm15, %ymm15
vpsllq $61, %ymm11, %ymm12
vpsrlq $3, %ymm11, %ymm11
vpor %ymm12, %ymm11, %ymm12
vpandn %ymm14, %ymm7, %ymm11
vpxor %ymm2, %ymm11, %ymm11
vmovdqu %ymm11, 160(%rdi)
vpxor %ymm11, %ymm13, %ymm13
vpandn %ymm15, %ymm14, %ymm11
vpxor %ymm7, %ymm11, %ymm11
vmovdqu %ymm11, 192(%rdi)
vpxor %ymm11, %ymm1, %ymm1
vpandn %ymm12, %ymm15, %ymm11
vpxor %ymm14, %ymm11, %ymm14
vmovdqu %ymm14, 224(%rdi)
vpxor %ymm14, %ymm4, %ymm4
vpandn %ymm7, %ymm2, %ymm7
vpandn %ymm2, %ymm12, %ymm2
vpxor 32(%rsi), %ymm3, %ymm14
vpxor %ymm15, %ymm2, %ymm2
vpxor %ymm12, %ymm7, %ymm7
vpxor 224(%rsi), %ymm10, %ymm12
vpxor %ymm2, %ymm0, %ymm0
vmovdqu %ymm2, 256(%rdi)
vpxor 416(%rsi), %ymm8, %ymm2
vpxor %ymm7, %ymm6, %ymm6
vmovdqu %ymm7, 288(%rdi)
vpxor 608(%rsi), %ymm9, %ymm7
vpaddq %ymm14, %ymm14, %ymm11
vpsrlq $63, %ymm14, %ymm15
vpor %ymm11, %ymm15, %ymm14
vpxor 640(%rsi), %ymm5, %ymm11
vpsllq $6, %ymm12, %ymm15
vpsrlq $58, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpsllq $25, %ymm2, %ymm15
vpsrlq $39, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpsllq $8, %ymm7, %ymm15
vpsrlq $56, %ymm7, %ymm7
vpor %ymm15, %ymm7, %ymm7
vpsllq $18, %ymm11, %ymm15
vpsrlq $46, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm11
vpandn %ymm2, %ymm12, %ymm15
vpxor %ymm14, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rdi)
vpxor %ymm15, %ymm13, %ymm13
vpandn %ymm7, %ymm2, %ymm15
vpxor %ymm12, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rdi)
vpxor %ymm15, %ymm1, %ymm1
vpandn %ymm11, %ymm7, %ymm15
vpxor %ymm2, %ymm15, %ymm2
vmovdqu %ymm2, 384(%rdi)
vpxor %ymm2, %ymm4, %ymm2
vpandn %ymm12, %ymm14, %ymm4
vpandn %ymm14, %ymm11, %ymm14
vpxor 128(%rsi), %ymm9, %ymm12
vpxor %ymm7, %ymm14, %ymm7
vpxor %ymm11, %ymm4, %ymm4
vpxor 160(%rsi), %ymm5, %ymm11
vpxor %ymm7, %ymm0, %ymm0
vmovdqu %ymm7, 416(%rdi)
vpxor 352(%rsi), %ymm3, %ymm7
vpxor %ymm4, %ymm6, %ymm6
vmovdqu %ymm4, 448(%rdi)
vpxor 544(%rsi), %ymm10, %ymm4
vpsllq $27, %ymm12, %ymm14
vpsrlq $37, %ymm12, %ymm15
vpor %ymm14, %ymm15, %ymm15
vpxor 736(%rsi), %ymm8, %ymm14
vpsllq $36, %ymm11, %ymm12
vpsrlq $28, %ymm11, %ymm11
vpor %ymm12, %ymm11, %ymm12
vpsllq $10, %ymm7, %ymm11
vpsrlq $54, %ymm7, %ymm7
vpor %ymm11, %ymm7, %ymm7
vpsllq $15, %ymm4, %ymm11
vpsrlq $49, %ymm4, %ymm4
vpor %ymm11, %ymm4, %ymm4
vpsllq $56, %ymm14, %ymm11
vpsrlq $8, %ymm14, %ymm14
vpor %ymm11, %ymm14, %ymm14
vpandn %ymm7, %ymm12, %ymm11
vpxor %ymm15, %ymm11, %ymm11
vmovdqu %ymm11, 480(%rdi)
vpxor %ymm11, %ymm13, %ymm13
vpandn %ymm4, %ymm7, %ymm11
vpxor %ymm12, %ymm11, %ymm11
vmovdqu %ymm11, 512(%rdi)
vpxor %ymm11, %ymm1, %ymm1
vpandn %ymm14, %ymm4, %ymm11
vpxor %ymm7, %ymm11, %ymm7
vmovdqu %ymm7, 544(%rdi)
vpxor %ymm7, %ymm2, %ymm7
vpxor 64(%rsi), %ymm10, %ymm2
vpandn %ymm12, %ymm15, %ymm10
vpandn %ymm15, %ymm14, %ymm12
vpxor 256(%rsi), %ymm8, %ymm8
vpxor %ymm4, %ymm12, %ymm4
vpxor %ymm14, %ymm10, %ymm10
vpxor %ymm10, %ymm6, %ymm6
vmovdqu %ymm10, 608(%rdi)
vpxor %ymm4, %ymm0, %ymm10
vmovdqu %ymm4, 576(%rdi)
vpxor 448(%rsi), %ymm9, %ymm0
vpxor 480(%rsi), %ymm5, %ymm9
vpsllq $62, %ymm2, %ymm4
vpsrlq $2, %ymm2, %ymm5
vpsllq $55, %ymm8, %ymm2
vpor %ymm4, %ymm5, %ymm4
vpxor 672(%rsi), %ymm3, %ymm3
vpsrlq $9, %ymm8, %ymm8
vpor %ymm2, %ymm8, %ymm2
vpsllq $39, %ymm0, %ymm8
vpsrlq $25, %ymm0, %ymm0
vpsllq $41, %ymm9, %ymm5
vpor %ymm8, %ymm0, %ymm8
vpsrlq $23, %ymm9, %ymm0
vpor %ymm5, %ymm0, %ymm5
vpandn %ymm8, %ymm2, %ymm0
vpandn %ymm5, %ymm8, %ymm9
vpxor %ymm4, %ymm0, %ymm0
vpxor %ymm2, %ymm9, %ymm9
vmovdqu %ymm0, 640(%rdi)
vpxor %ymm0, %ymm13, %ymm11
vmovdqu %ymm9, 672(%rdi)
vpxor %ymm9, %ymm1, %ymm12
vpsllq $2, %ymm3, %ymm9
vpsrlq $62, %ymm3, %ymm3
vpor %ymm9, %ymm3, %ymm1
vpandn %ymm2, %ymm4, %ymm2
vpandn %ymm4, %ymm1, %ymm9
vpandn %ymm1, %ymm5, %ymm3
vpxor %ymm1, %ymm2, %ymm0
vpxor %ymm5, %ymm9, %ymm4
vpxor %ymm8, %ymm3, %ymm3
vmovdqu %ymm0, 768(%rdi)
vpxor %ymm0, %ymm6, %ymm15
vmovdqu %ymm3, 704(%rdi)
vpxor %ymm3, %ymm7, %ymm13
vpxor %ymm4, %ymm10, %ymm14
vmovdqu %ymm4, 736(%rdi)
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kB_20_7
.p2align 4
kB_20_7:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpaddq %ymm13, %ymm13, %ymm8
vpsrlq $63, %ymm13, %ymm1
vpaddq %ymm14, %ymm14, %ymm0
vpsrlq $63, %ymm14, %ymm9
vpor %ymm8, %ymm1, %ymm8
vpor %ymm0, %ymm9, %ymm10
vpaddq %ymm12, %ymm12, %ymm7
vpsrlq $63, %ymm12, %ymm1
vpxor %ymm11, %ymm8, %ymm4
vpxor %ymm12, %ymm10, %ymm8
vpor %ymm7, %ymm1, %ymm2
vpaddq %ymm15, %ymm15, %ymm10
vpxor 192(%rdi), %ymm4, %ymm5
vpxor %ymm15, %ymm2, %ymm1
vpxor 384(%rdi), %ymm8, %ymm3
vpsrlq $63, %ymm15, %ymm9
vpaddq %ymm11, %ymm11, %ymm2
vpsrlq $63, %ymm11, %ymm7
vpxor 0(%rdi), %ymm1, %ymm0
vpor %ymm10, %ymm9, %ymm6
vpor %ymm2, %ymm7, %ymm10
vpxor %ymm13, %ymm6, %ymm9
vpxor %ymm14, %ymm10, %ymm6
vpxor 576(%rdi), %ymm9, %ymm7
vpxor 768(%rdi), %ymm6, %ymm10
vpsllq $44, %ymm5, %ymm2
vpsrlq $20, %ymm5, %ymm5
vpsllq $43, %ymm3, %ymm13
vpor %ymm2, %ymm5, %ymm5
vpsrlq $21, %ymm3, %ymm3
vpor %ymm13, %ymm3, %ymm2
vpandn %ymm2, %ymm5, %ymm3
vpsllq $21, %ymm7, %ymm13
vpsrlq $43, %ymm7, %ymm7
vpandn %ymm5, %ymm0, %ymm15
vpor %ymm13, %ymm7, %ymm7
vpxor 96(%rdi), %ymm9, %ymm14
vpxor %ymm0, %ymm3, %ymm3
vpsllq $14, %ymm10, %ymm13
vpxor (%rdx), %ymm3, %ymm3
vpsrlq $50, %ymm10, %ymm10
vpandn %ymm7, %ymm2, %ymm12
vpor %ymm13, %ymm10, %ymm10
vpxor %ymm5, %ymm12, %ymm5
vpxor 288(%rdi), %ymm6, %ymm12
vpandn %ymm0, %ymm10, %ymm0
vpxor %ymm10, %ymm15, %ymm15
vpandn %ymm10, %ymm7, %ymm10
vmovdqu %ymm5, 32(%rsi)
vpxor %ymm2, %ymm10, %ymm2
vpxor %ymm7, %ymm0, %ymm0
vmovdqu %ymm15, 128(%rsi)
vmovdqu %ymm0, 96(%rsi)
vmovdqu %ymm2, 64(%rsi)
vpsllq $28, %ymm14, %ymm7
vpsrlq $36, %ymm14, %ymm14
vpor %ymm7, %ymm14, %ymm10
vmovdqu %ymm3, 0(%rsi)
vpxor 512(%rdi), %ymm4, %ymm7
vpxor 704(%rdi), %ymm8, %ymm13
vpxor 320(%rdi), %ymm1, %ymm11
vpsllq $20, %ymm12, %ymm14
vpsrlq $44, %ymm12, %ymm12
vpor %ymm14, %ymm12, %ymm12
vpsllq $3, %ymm11, %ymm14
vpsrlq $61, %ymm11, %ymm11
vpor %ymm14, %ymm11, %ymm14
vpsllq $45, %ymm7, %ymm11
vpsrlq $19, %ymm7, %ymm7
vpor %ymm11, %ymm7, %ymm7
vpsllq $61, %ymm13, %ymm11
vpsrlq $3, %ymm13, %ymm13
vpor %ymm11, %ymm13, %ymm13
vpandn %ymm14, %ymm12, %ymm11
vpxor %ymm10, %ymm11, %ymm11
vmovdqu %ymm11, 160(%rsi)
vpxor %ymm11, %ymm3, %ymm3
vpandn %ymm7, %ymm14, %ymm11
vpxor %ymm12, %ymm11, %ymm11
vmovdqu %ymm11, 192(%rsi)
vpxor %ymm11, %ymm5, %ymm5
vpandn %ymm13, %ymm7, %ymm11
vpxor %ymm14, %ymm11, %ymm11
vmovdqu %ymm11, 224(%rsi)
vpxor %ymm11, %ymm2, %ymm2
vpxor 32(%rdi), %ymm4, %ymm14
vpandn %ymm10, %ymm13, %ymm11
vpandn %ymm12, %ymm10, %ymm10
vpxor %ymm7, %ymm11, %ymm7
vpxor %ymm13, %ymm10, %ymm10
vpxor 608(%rdi), %ymm6, %ymm13
vpxor 416(%rdi), %ymm9, %ymm12
vmovdqu %ymm7, 256(%rsi)
vpxor %ymm7, %ymm0, %ymm7
vpxor 640(%rdi), %ymm1, %ymm0
vmovdqu %ymm10, 288(%rsi)
vpxor %ymm10, %ymm15, %ymm10
vpxor 224(%rdi), %ymm8, %ymm15
vpaddq %ymm14, %ymm14, %ymm11
vpsrlq $63, %ymm14, %ymm14
vpor %ymm11, %ymm14, %ymm11
vpsllq $6, %ymm15, %ymm14
vpsrlq $58, %ymm15, %ymm15
vpor %ymm14, %ymm15, %ymm14
vpsllq $25, %ymm12, %ymm15
vpsrlq $39, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm15
vpsllq $8, %ymm13, %ymm12
vpsrlq $56, %ymm13, %ymm13
vpor %ymm12, %ymm13, %ymm13
vpsllq $18, %ymm0, %ymm12
vpsrlq $46, %ymm0, %ymm0
vpor %ymm12, %ymm0, %ymm0
vpandn %ymm15, %ymm14, %ymm12
vpxor %ymm11, %ymm12, %ymm12
vmovdqu %ymm12, 320(%rsi)
vpxor %ymm12, %ymm3, %ymm3
vpandn %ymm13, %ymm15, %ymm12
vpxor %ymm14, %ymm12, %ymm12
vmovdqu %ymm12, 352(%rsi)
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm0, %ymm13, %ymm12
vpxor %ymm15, %ymm12, %ymm15
vmovdqu %ymm15, 384(%rsi)
vpxor %ymm15, %ymm2, %ymm2
vpxor 128(%rdi), %ymm6, %ymm15
vpandn %ymm11, %ymm0, %ymm12
vpandn %ymm14, %ymm11, %ymm11
vpxor %ymm13, %ymm12, %ymm12
vpxor %ymm0, %ymm11, %ymm0
vpxor 544(%rdi), %ymm8, %ymm11
vpxor 352(%rdi), %ymm4, %ymm14
vmovdqu %ymm12, 416(%rsi)
vpxor %ymm12, %ymm7, %ymm7
vpxor 736(%rdi), %ymm9, %ymm13
vmovdqu %ymm0, 448(%rsi)
vpxor %ymm0, %ymm10, %ymm10
vpxor 160(%rdi), %ymm1, %ymm0
vpsllq $27, %ymm15, %ymm12
vpsrlq $37, %ymm15, %ymm15
vpor %ymm12, %ymm15, %ymm15
vpsllq $36, %ymm0, %ymm12
vpsrlq $28, %ymm0, %ymm0
vpor %ymm12, %ymm0, %ymm0
vpsllq $10, %ymm14, %ymm12
vpsrlq $54, %ymm14, %ymm14
vpor %ymm12, %ymm14, %ymm14
vpsllq $15, %ymm11, %ymm12
vpsrlq $49, %ymm11, %ymm11
vpor %ymm12, %ymm11, %ymm11
vpsllq $56, %ymm13, %ymm12
vpsrlq $8, %ymm13, %ymm13
vpor %ymm12, %ymm13, %ymm13
vpandn %ymm14, %ymm0, %ymm12
vpxor %ymm15, %ymm12, %ymm12
vmovdqu %ymm12, 480(%rsi)
vpxor %ymm12, %ymm3, %ymm3
vpandn %ymm11, %ymm14, %ymm12
vpxor %ymm0, %ymm12, %ymm12
vmovdqu %ymm12, 512(%rsi)
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm13, %ymm11, %ymm12
vpxor %ymm14, %ymm12, %ymm14
vmovdqu %ymm14, 544(%rsi)
vpxor %ymm14, %ymm2, %ymm2
vpxor 64(%rdi), %ymm8, %ymm8
vpxor 448(%rdi), %ymm6, %ymm6
vpandn %ymm0, %ymm15, %ymm0
vpxor 256(%rdi), %ymm9, %ymm9
vpandn %ymm15, %ymm13, %ymm15
vpxor 480(%rdi), %ymm1, %ymm1
vpxor %ymm13, %ymm0, %ymm0
vpxor %ymm11, %ymm15, %ymm15
vpxor %ymm0, %ymm10, %ymm10
vmovdqu %ymm0, 608(%rsi)
vpxor %ymm15, %ymm7, %ymm7
vmovdqu %ymm15, 576(%rsi)
vpxor 672(%rdi), %ymm4, %ymm13
vpsllq $62, %ymm8, %ymm4
vpsrlq $2, %ymm8, %ymm0
vpsllq $41, %ymm1, %ymm8
vpor %ymm4, %ymm0, %ymm4
vpsrlq $23, %ymm1, %ymm0
vpsllq $39, %ymm6, %ymm1
vpor %ymm8, %ymm0, %ymm8
vpsrlq $25, %ymm6, %ymm0
vpsllq $2, %ymm13, %ymm6
vpor %ymm1, %ymm0, %ymm0
vpsrlq $62, %ymm13, %ymm1
vpor %ymm6, %ymm1, %ymm6
vpsllq $55, %ymm9, %ymm1
vpsrlq $9, %ymm9, %ymm9
vpandn %ymm8, %ymm0, %ymm14
vpor %ymm1, %ymm9, %ymm9
vpandn %ymm6, %ymm8, %ymm1
vpandn %ymm4, %ymm6, %ymm15
vpxor %ymm8, %ymm15, %ymm8
vpxor %ymm0, %ymm1, %ymm1
vpandn %ymm0, %ymm9, %ymm0
vpxor %ymm9, %ymm14, %ymm15
vpxor %ymm1, %ymm2, %ymm2
vpxor %ymm8, %ymm7, %ymm7
vpxor %ymm4, %ymm0, %ymm0
vpandn %ymm9, %ymm4, %ymm4
vmovdqu %ymm1, 704(%rsi)
vpxor %ymm0, %ymm3, %ymm9
vpxor %ymm15, %ymm5, %ymm3
vpxor %ymm6, %ymm4, %ymm4
vmovdqu %ymm0, 640(%rsi)
vpaddq %ymm2, %ymm2, %ymm1
vpsrlq $63, %ymm2, %ymm0
vpaddq %ymm3, %ymm3, %ymm5
vpsrlq $63, %ymm3, %ymm6
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm4, 768(%rsi)
vpor %ymm5, %ymm6, %ymm4
vmovdqu %ymm8, 736(%rsi)
vpxor %ymm10, %ymm4, %ymm4
vmovdqu %ymm15, 672(%rsi)
vpaddq %ymm7, %ymm7, %ymm6
vpsrlq $63, %ymm7, %ymm5
vpor %ymm1, %ymm0, %ymm0
vpor %ymm6, %ymm5, %ymm8
vpxor %ymm9, %ymm0, %ymm5
vpxor 0(%rsi), %ymm4, %ymm1
vpaddq %ymm10, %ymm10, %ymm6
vpxor %ymm3, %ymm8, %ymm8
vpxor 192(%rsi), %ymm5, %ymm3
vpsrlq $63, %ymm10, %ymm10
vpaddq %ymm9, %ymm9, %ymm0
vpxor 384(%rsi), %ymm8, %ymm11
vpor %ymm6, %ymm10, %ymm10
vpsrlq $63, %ymm9, %ymm6
vpor %ymm0, %ymm6, %ymm6
vpxor %ymm2, %ymm10, %ymm9
vpxor %ymm7, %ymm6, %ymm6
vpxor 576(%rsi), %ymm9, %ymm0
vpxor 768(%rsi), %ymm6, %ymm7
vpsllq $44, %ymm3, %ymm2
vpsrlq $20, %ymm3, %ymm10
vpsllq $43, %ymm11, %ymm3
vpor %ymm2, %ymm10, %ymm14
vpsrlq $21, %ymm11, %ymm10
vpor %ymm3, %ymm10, %ymm3
vpandn %ymm3, %ymm14, %ymm10
vpsllq $21, %ymm0, %ymm2
vpsrlq $43, %ymm0, %ymm0
vpandn %ymm14, %ymm1, %ymm12
vpor %ymm2, %ymm0, %ymm0
vpxor 96(%rsi), %ymm9, %ymm2
vpxor %ymm1, %ymm10, %ymm10
vpsllq $14, %ymm7, %ymm13
vpxor 32(%rdx), %ymm10, %ymm10
vpsrlq $50, %ymm7, %ymm7
vpandn %ymm0, %ymm3, %ymm11
vpor %ymm13, %ymm7, %ymm7
vpxor %ymm14, %ymm11, %ymm11
vpxor 288(%rsi), %ymm6, %ymm13
vpandn %ymm1, %ymm7, %ymm1
vpxor %ymm7, %ymm12, %ymm12
vpandn %ymm7, %ymm0, %ymm7
vmovdqu %ymm11, 32(%rdi)
vpxor %ymm3, %ymm7, %ymm7
vpxor %ymm0, %ymm1, %ymm0
vmovdqu %ymm12, 128(%rdi)
vmovdqu %ymm0, 96(%rdi)
vmovdqu %ymm7, 64(%rdi)
vpsllq $28, %ymm2, %ymm3
vpsrlq $36, %ymm2, %ymm1
vpor %ymm3, %ymm1, %ymm3
vmovdqu %ymm10, 0(%rdi)
vpxor 320(%rsi), %ymm4, %ymm2
vpxor 512(%rsi), %ymm5, %ymm1
vpxor 704(%rsi), %ymm8, %ymm15
vpsllq $20, %ymm13, %ymm14
vpsrlq $44, %ymm13, %ymm13
vpor %ymm14, %ymm13, %ymm13
vpsllq $3, %ymm2, %ymm14
vpsrlq $61, %ymm2, %ymm2
vpor %ymm14, %ymm2, %ymm2
vpsllq $45, %ymm1, %ymm14
vpsrlq $19, %ymm1, %ymm1
vpor %ymm14, %ymm1, %ymm1
vpsllq $61, %ymm15, %ymm14
vpsrlq $3, %ymm15, %ymm15
vpor %ymm14, %ymm15, %ymm14
vpandn %ymm2, %ymm13, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rdi)
vpxor %ymm15, %ymm10, %ymm10
vpandn %ymm1, %ymm2, %ymm15
vpxor %ymm13, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rdi)
vpxor %ymm15, %ymm11, %ymm11
vpandn %ymm14, %ymm1, %ymm15
vpxor %ymm2, %ymm15, %ymm2
vmovdqu %ymm2, 224(%rdi)
vpxor %ymm2, %ymm7, %ymm7
vpandn %ymm13, %ymm3, %ymm2
vpandn %ymm3, %ymm14, %ymm3
vpxor 32(%rsi), %ymm5, %ymm13
vpxor %ymm1, %ymm3, %ymm1
vpxor %ymm14, %ymm2, %ymm3
vpxor 224(%rsi), %ymm8, %ymm2
vpxor 416(%rsi), %ymm9, %ymm14
vmovdqu %ymm1, 256(%rdi)
vpxor %ymm1, %ymm0, %ymm0
vpxor 608(%rsi), %ymm6, %ymm1
vmovdqu %ymm3, 288(%rdi)
vpxor %ymm3, %ymm12, %ymm3
vpxor 640(%rsi), %ymm4, %ymm12
vpaddq %ymm13, %ymm13, %ymm15
vpsrlq $63, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm13
vpsllq $6, %ymm2, %ymm15
vpsrlq $58, %ymm2, %ymm2
vpor %ymm15, %ymm2, %ymm2
vpsllq $25, %ymm14, %ymm15
vpsrlq $39, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm14
vpsllq $8, %ymm1, %ymm15
vpsrlq $56, %ymm1, %ymm1
vpor %ymm15, %ymm1, %ymm1
vpsllq $18, %ymm12, %ymm15
vpsrlq $46, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm15
vpandn %ymm14, %ymm2, %ymm12
vpxor %ymm13, %ymm12, %ymm12
vmovdqu %ymm12, 320(%rdi)
vpxor %ymm12, %ymm10, %ymm10
vpandn %ymm1, %ymm14, %ymm12
vpxor %ymm2, %ymm12, %ymm12
vmovdqu %ymm12, 352(%rdi)
vpxor %ymm12, %ymm11, %ymm11
vpandn %ymm15, %ymm1, %ymm12
vpxor %ymm14, %ymm12, %ymm12
vmovdqu %ymm12, 384(%rdi)
vpxor %ymm12, %ymm7, %ymm7
vpandn %ymm2, %ymm13, %ymm2
vpandn %ymm13, %ymm15, %ymm14
vpxor 128(%rsi), %ymm6, %ymm12
vpxor %ymm1, %ymm14, %ymm1
vpxor %ymm15, %ymm2, %ymm2
vpxor 160(%rsi), %ymm4, %ymm14
vpxor 352(%rsi), %ymm5, %ymm13
vmovdqu %ymm1, 416(%rdi)
vpxor %ymm1, %ymm0, %ymm0
vpxor 544(%rsi), %ymm8, %ymm1
vmovdqu %ymm2, 448(%rdi)
vpxor %ymm2, %ymm3, %ymm2
vpxor 736(%rsi), %ymm9, %ymm3
vpsllq $27, %ymm12, %ymm15
vpsrlq $37, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpsllq $36, %ymm14, %ymm15
vpsrlq $28, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm15
vpsllq $10, %ymm13, %ymm14
vpsrlq $54, %ymm13, %ymm13
vpor %ymm14, %ymm13, %ymm14
vpsllq $15, %ymm1, %ymm13
vpsrlq $49, %ymm1, %ymm1
vpor %ymm13, %ymm1, %ymm1
vpsllq $56, %ymm3, %ymm13
vpsrlq $8, %ymm3, %ymm3
vpor %ymm13, %ymm3, %ymm3
vpandn %ymm14, %ymm15, %ymm13
vpxor %ymm12, %ymm13, %ymm13
vmovdqu %ymm13, 480(%rdi)
vpxor %ymm13, %ymm10, %ymm10
vpandn %ymm1, %ymm14, %ymm13
vpxor %ymm15, %ymm13, %ymm13
vmovdqu %ymm13, 512(%rdi)
vpxor %ymm13, %ymm11, %ymm13
vpandn %ymm3, %ymm1, %ymm11
vpxor %ymm14, %ymm11, %ymm14
vmovdqu %ymm14, 544(%rdi)
vpxor %ymm14, %ymm7, %ymm7
vpxor 64(%rsi), %ymm8, %ymm8
vpxor 256(%rsi), %ymm9, %ymm9
vpandn %ymm15, %ymm12, %ymm11
vpxor 448(%rsi), %ymm6, %ymm6
vpandn %ymm12, %ymm3, %ymm14
vpxor 480(%rsi), %ymm4, %ymm4
vpxor %ymm3, %ymm11, %ymm3
vpxor %ymm1, %ymm14, %ymm1
vpxor %ymm3, %ymm2, %ymm2
vmovdqu %ymm3, 608(%rdi)
vpxor %ymm1, %ymm0, %ymm3
vmovdqu %ymm1, 576(%rdi)
vpxor 672(%rsi), %ymm5, %ymm5
vpsllq $62, %ymm8, %ymm0
vpsrlq $2, %ymm8, %ymm8
vpsllq $55, %ymm9, %ymm1
vpor %ymm0, %ymm8, %ymm0
vpsrlq $9, %ymm9, %ymm8
vpsllq $39, %ymm6, %ymm9
vpor %ymm1, %ymm8, %ymm8
vpsrlq $25, %ymm6, %ymm6
vpsllq $41, %ymm4, %ymm1
vpor %ymm9, %ymm6, %ymm6
vpsrlq $23, %ymm4, %ymm4
vpsllq $2, %ymm5, %ymm9
vpor %ymm1, %ymm4, %ymm4
vpsrlq $62, %ymm5, %ymm5
vpandn %ymm6, %ymm8, %ymm1
vpor %ymm9, %ymm5, %ymm5
vpandn %ymm4, %ymm6, %ymm9
vpxor %ymm0, %ymm1, %ymm1
vpandn %ymm8, %ymm0, %ymm14
vpxor %ymm8, %ymm9, %ymm8
vpandn %ymm0, %ymm5, %ymm9
vpxor %ymm5, %ymm14, %ymm0
vpandn %ymm5, %ymm4, %ymm5
vmovdqu %ymm1, 640(%rdi)
vpxor %ymm6, %ymm5, %ymm6
vpxor %ymm4, %ymm9, %ymm5
vpxor %ymm1, %ymm10, %ymm11
vmovdqu %ymm8, 672(%rdi)
vpxor %ymm8, %ymm13, %ymm12
vmovdqu %ymm6, 704(%rdi)
vpxor %ymm6, %ymm7, %ymm13
vpxor %ymm5, %ymm3, %ymm14
vpxor %ymm0, %ymm2, %ymm15
vmovdqu %ymm5, 736(%rdi)
vmovdqu %ymm0, 768(%rdi)
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kB_30_7
.p2align 4
kB_30_7:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpsrlq $63, %ymm14, %ymm8
vpaddq %ymm14, %ymm14, %ymm4
vpsrlq $63, %ymm13, %ymm6
vpaddq %ymm13, %ymm13, %ymm10
vpor %ymm4, %ymm8, %ymm2
vpor %ymm10, %ymm6, %ymm3
vpaddq %ymm12, %ymm12, %ymm7
vpsrlq $63, %ymm12, %ymm9
vpxor %ymm12, %ymm2, %ymm2
vpxor %ymm11, %ymm3, %ymm10
vpor %ymm7, %ymm9, %ymm3
vpaddq %ymm15, %ymm15, %ymm5
vpxor 192(%rdi), %ymm10, %ymm6
vpxor 384(%rdi), %ymm2, %ymm9
vpxor %ymm15, %ymm3, %ymm0
vpsrlq $63, %ymm15, %ymm8
vpaddq %ymm11, %ymm11, %ymm4
vpsrlq $63, %ymm11, %ymm3
vpxor 0(%rdi), %ymm0, %ymm1
vpor %ymm5, %ymm8, %ymm5
vpor %ymm4, %ymm3, %ymm3
vpxor %ymm13, %ymm5, %ymm8
vpxor %ymm14, %ymm3, %ymm3
vpxor 576(%rdi), %ymm8, %ymm7
vpxor 768(%rdi), %ymm3, %ymm5
vpsrlq $21, %ymm9, %ymm4
vpsllq $44, %ymm6, %ymm13
vpsrlq $20, %ymm6, %ymm6
vpsllq $43, %ymm9, %ymm9
vpxor 96(%rdi), %ymm8, %ymm15
vpor %ymm9, %ymm4, %ymm9
vpor %ymm13, %ymm6, %ymm4
vpxor 288(%rdi), %ymm3, %ymm6
vpandn %ymm9, %ymm4, %ymm13
vpsllq $21, %ymm7, %ymm14
vpsrlq $43, %ymm7, %ymm7
vpxor 320(%rdi), %ymm0, %ymm12
vpor %ymm14, %ymm7, %ymm7
vpxor %ymm1, %ymm13, %ymm13
vpsrlq $50, %ymm5, %ymm14
vpsllq $14, %ymm5, %ymm5
vpor %ymm5, %ymm14, %ymm5
vpxor (%rdx), %ymm13, %ymm13
vpxor 512(%rdi), %ymm10, %ymm11
vmovdqu %ymm13, 0(%rsi)
vpandn %ymm7, %ymm9, %ymm14
vpxor %ymm4, %ymm14, %ymm14
vmovdqu %ymm14, 32(%rsi)
vpandn %ymm4, %ymm1, %ymm4
vpandn %ymm1, %ymm5, %ymm1
vpxor %ymm7, %ymm1, %ymm1
vpandn %ymm5, %ymm7, %ymm7
vpxor %ymm5, %ymm4, %ymm5
vpxor %ymm9, %ymm7, %ymm7
vpxor 704(%rdi), %ymm2, %ymm4
vmovdqu %ymm7, 64(%rsi)
vmovdqu %ymm1, 96(%rsi)
vmovdqu %ymm5, 128(%rsi)
vpsllq $28, %ymm15, %ymm9
vpsrlq $36, %ymm15, %ymm15
vpor %ymm9, %ymm15, %ymm9
vpsllq $20, %ymm6, %ymm15
vpsrlq $44, %ymm6, %ymm6
vpor %ymm15, %ymm6, %ymm6
vpsllq $3, %ymm12, %ymm15
vpsrlq $61, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpsllq $45, %ymm11, %ymm15
vpsrlq $19, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm11
vpsllq $61, %ymm4, %ymm15
vpsrlq $3, %ymm4, %ymm4
vpor %ymm15, %ymm4, %ymm4
vpandn %ymm12, %ymm6, %ymm15
vpxor %ymm9, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rsi)
vpxor %ymm15, %ymm13, %ymm15
vpandn %ymm11, %ymm12, %ymm13
vpxor %ymm6, %ymm13, %ymm13
vmovdqu %ymm13, 192(%rsi)
vpxor %ymm13, %ymm14, %ymm14
vpandn %ymm4, %ymm11, %ymm13
vpxor %ymm12, %ymm13, %ymm13
vmovdqu %ymm13, 224(%rsi)
vpxor %ymm13, %ymm7, %ymm7
vpxor 640(%rdi), %ymm0, %ymm12
vpandn %ymm9, %ymm4, %ymm13
vpandn %ymm6, %ymm9, %ymm9
vpxor %ymm11, %ymm13, %ymm6
vpxor %ymm4, %ymm9, %ymm9
vpxor 32(%rdi), %ymm10, %ymm4
vpxor 608(%rdi), %ymm3, %ymm13
vmovdqu %ymm6, 256(%rsi)
vpxor %ymm6, %ymm1, %ymm1
vpxor 224(%rdi), %ymm2, %ymm6
vmovdqu %ymm9, 288(%rsi)
vpxor %ymm9, %ymm5, %ymm5
vpxor 416(%rdi), %ymm8, %ymm9
vpaddq %ymm4, %ymm4, %ymm11
vpsrlq $63, %ymm4, %ymm4
vpor %ymm11, %ymm4, %ymm4
vpsllq $6, %ymm6, %ymm11
vpsrlq $58, %ymm6, %ymm6
vpor %ymm11, %ymm6, %ymm6
vpsllq $25, %ymm9, %ymm11
vpsrlq $39, %ymm9, %ymm9
vpor %ymm11, %ymm9, %ymm9
vpsllq $8, %ymm13, %ymm11
vpsrlq $56, %ymm13, %ymm13
vpor %ymm11, %ymm13, %ymm11
vpsllq $18, %ymm12, %ymm13
vpsrlq $46, %ymm12, %ymm12
vpor %ymm13, %ymm12, %ymm12
vpandn %ymm9, %ymm6, %ymm13
vpxor %ymm4, %ymm13, %ymm13
vmovdqu %ymm13, 320(%rsi)
vpxor %ymm13, %ymm15, %ymm13
vpandn %ymm11, %ymm9, %ymm15
vpxor %ymm6, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rsi)
vpxor %ymm15, %ymm14, %ymm15
vpandn %ymm12, %ymm11, %ymm14
vpxor %ymm9, %ymm14, %ymm9
vmovdqu %ymm9, 384(%rsi)
vpxor %ymm9, %ymm7, %ymm9
vpxor 544(%rdi), %ymm2, %ymm7
vpandn %ymm4, %ymm12, %ymm14
vpandn %ymm6, %ymm4, %ymm4
vpxor %ymm11, %ymm14, %ymm6
vpxor %ymm12, %ymm4, %ymm4
vpxor 128(%rdi), %ymm3, %ymm14
vpxor 736(%rdi), %ymm8, %ymm11
vmovdqu %ymm6, 416(%rsi)
vpxor %ymm6, %ymm1, %ymm1
vpxor 352(%rdi), %ymm10, %ymm6
vmovdqu %ymm4, 448(%rsi)
vpxor %ymm4, %ymm5, %ymm4
vpxor 160(%rdi), %ymm0, %ymm5
vpsllq $27, %ymm14, %ymm12
vpsrlq $37, %ymm14, %ymm14
vpor %ymm12, %ymm14, %ymm14
vpsllq $36, %ymm5, %ymm12
vpsrlq $28, %ymm5, %ymm5
vpor %ymm12, %ymm5, %ymm5
vpsllq $10, %ymm6, %ymm12
vpsrlq $54, %ymm6, %ymm6
vpor %ymm12, %ymm6, %ymm6
vpsllq $15, %ymm7, %ymm12
vpsrlq $49, %ymm7, %ymm7
vpor %ymm12, %ymm7, %ymm7
vpsllq $56, %ymm11, %ymm12
vpsrlq $8, %ymm11, %ymm11
vpor %ymm12, %ymm11, %ymm12
vpandn %ymm6, %ymm5, %ymm11
vpxor %ymm14, %ymm11, %ymm11
vmovdqu %ymm11, 480(%rsi)
vpxor %ymm11, %ymm13, %ymm11
vpandn %ymm7, %ymm6, %ymm13
vpxor %ymm5, %ymm13, %ymm13
vmovdqu %ymm13, 512(%rsi)
vpxor %ymm13, %ymm15, %ymm13
vpandn %ymm12, %ymm7, %ymm15
vpxor %ymm6, %ymm15, %ymm6
vmovdqu %ymm6, 544(%rsi)
vpxor %ymm6, %ymm9, %ymm9
vpxor 480(%rdi), %ymm0, %ymm6
vpxor 672(%rdi), %ymm10, %ymm10
vpandn %ymm5, %ymm14, %ymm0
vpxor 64(%rdi), %ymm2, %ymm5
vpxor 448(%rdi), %ymm3, %ymm3
vpandn %ymm14, %ymm12, %ymm2
vpxor %ymm12, %ymm0, %ymm0
vpxor 256(%rdi), %ymm8, %ymm8
vpxor %ymm7, %ymm2, %ymm7
vpxor %ymm0, %ymm4, %ymm2
vmovdqu %ymm0, 608(%rsi)
vpxor %ymm7, %ymm1, %ymm1
vmovdqu %ymm7, 576(%rsi)
vpsllq $2, %ymm10, %ymm4
vpsrlq $23, %ymm6, %ymm0
vpsllq $41, %ymm6, %ymm7
vpsrlq $62, %ymm10, %ymm10
vpor %ymm4, %ymm10, %ymm4
vpor %ymm7, %ymm0, %ymm10
vpsrlq $2, %ymm5, %ymm6
vpsllq $62, %ymm5, %ymm0
vpsrlq $25, %ymm3, %ymm5
vpor %ymm0, %ymm6, %ymm0
vpsllq $39, %ymm3, %ymm6
vpandn %ymm4, %ymm10, %ymm3
vpor %ymm6, %ymm5, %ymm6
vpsrlq $9, %ymm8, %ymm5
vpsllq $55, %ymm8, %ymm8
vpandn %ymm0, %ymm4, %ymm7
vpor %ymm8, %ymm5, %ymm8
vpxor %ymm10, %ymm7, %ymm5
vpxor %ymm6, %ymm3, %ymm7
vpandn %ymm10, %ymm6, %ymm10
vpandn %ymm6, %ymm8, %ymm6
vpxor %ymm5, %ymm1, %ymm1
vpxor %ymm7, %ymm9, %ymm3
vpxor %ymm8, %ymm10, %ymm10
vmovdqu %ymm7, 704(%rsi)
vpxor %ymm0, %ymm6, %ymm7
vpaddq %ymm1, %ymm1, %ymm6
vpandn %ymm8, %ymm0, %ymm9
vpsrlq $63, %ymm3, %ymm0
vmovdqu %ymm5, 736(%rsi)
vpsrlq $63, %ymm1, %ymm8
vpxor %ymm7, %ymm11, %ymm5
vpxor %ymm4, %ymm9, %ymm4
vpaddq %ymm3, %ymm3, %ymm9
vmovdqu %ymm7, 640(%rsi)
vpor %ymm6, %ymm8, %ymm7
vpxor %ymm10, %ymm13, %ymm6
vpor %ymm9, %ymm0, %ymm9
vpxor %ymm4, %ymm2, %ymm2
vmovdqu %ymm4, 768(%rsi)
vpsrlq $63, %ymm6, %ymm4
vpaddq %ymm6, %ymm6, %ymm0
vpxor %ymm5, %ymm9, %ymm8
vpxor %ymm6, %ymm7, %ymm7
vmovdqu %ymm10, 672(%rsi)
vpxor 192(%rsi), %ymm8, %ymm9
vpxor 384(%rsi), %ymm7, %ymm10
vpor %ymm0, %ymm4, %ymm0
vpaddq %ymm5, %ymm5, %ymm4
vpxor %ymm2, %ymm0, %ymm0
vpsrlq $63, %ymm5, %ymm6
vpsrlq $63, %ymm2, %ymm5
vpaddq %ymm2, %ymm2, %ymm2
vpxor 0(%rsi), %ymm0, %ymm14
vpor %ymm2, %ymm5, %ymm5
vpor %ymm4, %ymm6, %ymm2
vpxor %ymm1, %ymm2, %ymm6
vpxor %ymm3, %ymm5, %ymm5
vpxor 576(%rsi), %ymm5, %ymm2
vpxor 768(%rsi), %ymm6, %ymm3
vpsllq $44, %ymm9, %ymm4
vpsllq $43, %ymm10, %ymm1
vpsrlq $21, %ymm10, %ymm10
vpsrlq $20, %ymm9, %ymm9
vpxor 96(%rsi), %ymm5, %ymm12
vpor %ymm1, %ymm10, %ymm10
vpor %ymm4, %ymm9, %ymm4
vpxor 288(%rsi), %ymm6, %ymm9
vpandn %ymm10, %ymm4, %ymm1
vpandn %ymm4, %ymm14, %ymm15
vpxor %ymm14, %ymm1, %ymm1
vpsrlq $43, %ymm2, %ymm11
vpsllq $21, %ymm2, %ymm2
vpor %ymm2, %ymm11, %ymm2
vpxor 32(%rdx), %ymm1, %ymm1
vpxor 320(%rsi), %ymm0, %ymm11
vpsllq $14, %ymm3, %ymm13
vpsrlq $50, %ymm3, %ymm3
vpor %ymm13, %ymm3, %ymm3
vmovdqu %ymm1, 0(%rdi)
vpandn %ymm2, %ymm10, %ymm13
vpxor %ymm4, %ymm13, %ymm4
vmovdqu %ymm4, 32(%rdi)
vpandn %ymm3, %ymm2, %ymm13
vpxor %ymm10, %ymm13, %ymm10
vmovdqu %ymm10, 64(%rdi)
vpandn %ymm14, %ymm3, %ymm14
vpxor %ymm3, %ymm15, %ymm3
vpxor 512(%rsi), %ymm8, %ymm13
vpxor %ymm2, %ymm14, %ymm2
vpxor 704(%rsi), %ymm7, %ymm15
vmovdqu %ymm2, 96(%rdi)
vmovdqu %ymm3, 128(%rdi)
vpsllq $28, %ymm12, %ymm14
vpsrlq $36, %ymm12, %ymm12
vpor %ymm14, %ymm12, %ymm12
vpsllq $20, %ymm9, %ymm14
vpsrlq $44, %ymm9, %ymm9
vpor %ymm14, %ymm9, %ymm9
vpsllq $3, %ymm11, %ymm14
vpsrlq $61, %ymm11, %ymm11
vpor %ymm14, %ymm11, %ymm14
vpsllq $45, %ymm13, %ymm11
vpsrlq $19, %ymm13, %ymm13
vpor %ymm11, %ymm13, %ymm13
vpsllq $61, %ymm15, %ymm11
vpsrlq $3, %ymm15, %ymm15
vpor %ymm11, %ymm15, %ymm11
vpandn %ymm14, %ymm9, %ymm15
vpxor %ymm12, %ymm15, %ymm15
vmovdqu %ymm15, 160(%rdi)
vpxor %ymm15, %ymm1, %ymm1
vpandn %ymm13, %ymm14, %ymm15
vpxor %ymm9, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rdi)
vpxor %ymm15, %ymm4, %ymm4
vpandn %ymm11, %ymm13, %ymm15
vpxor %ymm14, %ymm15, %ymm14
vmovdqu %ymm14, 224(%rdi)
vpxor %ymm14, %ymm10, %ymm10
vpxor 224(%rsi), %ymm7, %ymm14
vpandn %ymm12, %ymm11, %ymm15
vpandn %ymm9, %ymm12, %ymm9
vpxor %ymm11, %ymm9, %ymm9
vpxor %ymm13, %ymm15, %ymm12
vpxor 32(%rsi), %ymm8, %ymm13
vpxor 608(%rsi), %ymm6, %ymm15
vmovdqu %ymm12, 256(%rdi)
vpxor %ymm12, %ymm2, %ymm2
vpxor 416(%rsi), %ymm5, %ymm11
vmovdqu %ymm9, 288(%rdi)
vpxor %ymm9, %ymm3, %ymm3
vpxor 640(%rsi), %ymm0, %ymm9
vpaddq %ymm13, %ymm13, %ymm12
vpsrlq $63, %ymm13, %ymm13
vpor %ymm12, %ymm13, %ymm13
vpsllq $6, %ymm14, %ymm12
vpsrlq $58, %ymm14, %ymm14
vpor %ymm12, %ymm14, %ymm12
vpsllq $25, %ymm11, %ymm14
vpsrlq $39, %ymm11, %ymm11
vpor %ymm14, %ymm11, %ymm11
vpsllq $8, %ymm15, %ymm14
vpsrlq $56, %ymm15, %ymm15
vpor %ymm14, %ymm15, %ymm14
vpsllq $18, %ymm9, %ymm15
vpsrlq $46, %ymm9, %ymm9
vpor %ymm15, %ymm9, %ymm9
vpandn %ymm11, %ymm12, %ymm15
vpxor %ymm13, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rdi)
vpxor %ymm15, %ymm1, %ymm1
vpandn %ymm14, %ymm11, %ymm15
vpxor %ymm12, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rdi)
vpxor %ymm15, %ymm4, %ymm4
vpandn %ymm9, %ymm14, %ymm15
vpxor %ymm11, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rdi)
vpxor %ymm15, %ymm10, %ymm10
vpxor 128(%rsi), %ymm6, %ymm11
vpandn %ymm13, %ymm9, %ymm15
vpandn %ymm12, %ymm13, %ymm13
vpxor %ymm14, %ymm15, %ymm12
vpxor %ymm9, %ymm13, %ymm9
vpxor 544(%rsi), %ymm7, %ymm13
vpxor 352(%rsi), %ymm8, %ymm14
vmovdqu %ymm12, 416(%rdi)
vpxor %ymm12, %ymm2, %ymm2
vpxor 160(%rsi), %ymm0, %ymm15
vmovdqu %ymm9, 448(%rdi)
vpxor %ymm9, %ymm3, %ymm3
vpxor 736(%rsi), %ymm5, %ymm9
vpsllq $27, %ymm11, %ymm12
vpsrlq $37, %ymm11, %ymm11
vpor %ymm12, %ymm11, %ymm12
vpsllq $36, %ymm15, %ymm11
vpsrlq $28, %ymm15, %ymm15
vpor %ymm11, %ymm15, %ymm11
vpsllq $10, %ymm14, %ymm15
vpsrlq $54, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm15
vpsllq $15, %ymm13, %ymm14
vpsrlq $49, %ymm13, %ymm13
vpor %ymm14, %ymm13, %ymm14
vpsllq $56, %ymm9, %ymm13
vpsrlq $8, %ymm9, %ymm9
vpor %ymm13, %ymm9, %ymm9
vpandn %ymm15, %ymm11, %ymm13
vpxor %ymm12, %ymm13, %ymm13
vmovdqu %ymm13, 480(%rdi)
vpxor %ymm13, %ymm1, %ymm1
vpandn %ymm14, %ymm15, %ymm13
vpxor %ymm11, %ymm13, %ymm13
vmovdqu %ymm13, 512(%rdi)
vpxor %ymm13, %ymm4, %ymm4
vpandn %ymm9, %ymm14, %ymm13
vpxor %ymm15, %ymm13, %ymm13
vmovdqu %ymm13, 544(%rdi)
vpxor %ymm13, %ymm10, %ymm10
vpxor 672(%rsi), %ymm8, %ymm8
vpxor 64(%rsi), %ymm7, %ymm7
vpandn %ymm11, %ymm12, %ymm15
vpxor 448(%rsi), %ymm6, %ymm6
vpxor 256(%rsi), %ymm5, %ymm5
vpandn %ymm12, %ymm9, %ymm12
vpxor %ymm9, %ymm15, %ymm9
vpxor 480(%rsi), %ymm0, %ymm0
vpxor %ymm14, %ymm12, %ymm13
vmovdqu %ymm9, 608(%rdi)
vpxor %ymm9, %ymm3, %ymm9
vpxor %ymm13, %ymm2, %ymm3
vmovdqu %ymm13, 576(%rdi)
vpsllq $2, %ymm8, %ymm2
vpsrlq $2, %ymm7, %ymm14
vpsrlq $62, %ymm8, %ymm8
vpsllq $62, %ymm7, %ymm7
vpor %ymm2, %ymm8, %ymm2
vpsllq $55, %ymm5, %ymm8
vpor %ymm7, %ymm14, %ymm7
vpsrlq $9, %ymm5, %ymm5
vpsrlq $25, %ymm6, %ymm12
vpsllq $39, %ymm6, %ymm6
vpor %ymm8, %ymm5, %ymm8
vpandn %ymm7, %ymm2, %ymm5
vpor %ymm6, %ymm12, %ymm11
vpsrlq $23, %ymm0, %ymm6
vpsllq $41, %ymm0, %ymm0
vpandn %ymm8, %ymm7, %ymm12
vpor %ymm0, %ymm6, %ymm6
vpxor %ymm2, %ymm12, %ymm0
vpandn %ymm11, %ymm8, %ymm15
vpxor %ymm7, %ymm15, %ymm7
vpandn %ymm2, %ymm6, %ymm2
vpxor %ymm6, %ymm5, %ymm5
vpandn %ymm6, %ymm11, %ymm6
vmovdqu %ymm0, 768(%rdi)
vpxor %ymm8, %ymm6, %ymm8
vpxor %ymm0, %ymm9, %ymm15
vpxor %ymm11, %ymm2, %ymm6
vpxor %ymm5, %ymm3, %ymm14
vmovdqu %ymm7, 640(%rdi)
vpxor %ymm7, %ymm1, %ymm11
vmovdqu %ymm8, 672(%rdi)
vpxor %ymm6, %ymm10, %ymm13
vpxor %ymm8, %ymm4, %ymm12
vmovdqu %ymm5, 736(%rdi)
vmovdqu %ymm6, 704(%rdi)
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kB_12_1
.p2align 4
kB_12_1:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpaddq %ymm13, %ymm13, %ymm3
vpsrlq $63, %ymm13, %ymm6
vpaddq %ymm14, %ymm14, %ymm2
vpsrlq $63, %ymm14, %ymm9
vpaddq %ymm12, %ymm12, %ymm4
vpaddq %ymm15, %ymm15, %ymm8
vpsrlq $63, %ymm12, %ymm10
vpor %ymm3, %ymm6, %ymm7
vpsrlq $63, %ymm15, %ymm6
vpor %ymm2, %ymm9, %ymm1
vpor %ymm4, %ymm10, %ymm3
vpxor %ymm11, %ymm7, %ymm7
vpor %ymm8, %ymm6, %ymm10
vpxor %ymm12, %ymm1, %ymm6
vpxor %ymm15, %ymm3, %ymm4
vpaddq %ymm11, %ymm11, %ymm8
vpsrlq $63, %ymm11, %ymm1
vpxor %ymm13, %ymm10, %ymm5
vpxor 192(%rdi), %ymm7, %ymm10
vpxor 384(%rdi), %ymm6, %ymm9
vpor %ymm8, %ymm1, %ymm0
vpxor 576(%rdi), %ymm5, %ymm1
vpxor 0(%rdi), %ymm4, %ymm2
vpxor %ymm14, %ymm0, %ymm0
vpsllq $44, %ymm10, %ymm3
vpsrlq $20, %ymm10, %ymm10
vpxor 768(%rdi), %ymm0, %ymm8
vpsllq $43, %ymm9, %ymm15
vpor %ymm3, %ymm10, %ymm10
vpsrlq $21, %ymm9, %ymm9
vpsllq $21, %ymm1, %ymm3
vpor %ymm15, %ymm9, %ymm9
vpsrlq $43, %ymm1, %ymm1
vpsllq $14, %ymm8, %ymm11
vpor %ymm3, %ymm1, %ymm1
vpsrlq $50, %ymm8, %ymm8
vpandn %ymm9, %ymm10, %ymm3
vpor %ymm11, %ymm8, %ymm8
vpxor %ymm2, %ymm3, %ymm3
vpandn %ymm1, %ymm9, %ymm11
vpandn %ymm10, %ymm2, %ymm13
vpxor %ymm10, %ymm11, %ymm10
vpandn %ymm2, %ymm8, %ymm2
vpxor (%rdx), %ymm3, %ymm3
vpandn %ymm8, %ymm1, %ymm12
vpxor %ymm9, %ymm12, %ymm9
vpxor %ymm1, %ymm2, %ymm1
vpxor %ymm8, %ymm13, %ymm2
vmovdqu %ymm10, 32(%rsi)
vmovdqu %ymm1, 96(%rsi)
vmovdqu %ymm3, 0(%rsi)
vpxor 96(%rdi), %ymm5, %ymm8
vpxor 288(%rdi), %ymm0, %ymm13
vmovdqu %ymm2, 128(%rsi)
vpsllq $28, %ymm8, %ymm15
vpsrlq $36, %ymm8, %ymm11
vmovdqu %ymm9, 64(%rsi)
vpxor 512(%rdi), %ymm7, %ymm8
vpxor 320(%rdi), %ymm4, %ymm12
vpor %ymm15, %ymm11, %ymm15
vpxor 704(%rdi), %ymm6, %ymm11
vpsllq $20, %ymm13, %ymm14
vpsrlq $44, %ymm13, %ymm13
vpor %ymm14, %ymm13, %ymm13
vpsllq $3, %ymm12, %ymm14
vpsrlq $61, %ymm12, %ymm12
vpor %ymm14, %ymm12, %ymm12
vpsllq $45, %ymm8, %ymm14
vpsrlq $19, %ymm8, %ymm8
vpor %ymm14, %ymm8, %ymm8
vpsllq $61, %ymm11, %ymm14
vpsrlq $3, %ymm11, %ymm11
vpor %ymm14, %ymm11, %ymm14
vpandn %ymm12, %ymm13, %ymm11
vpxor %ymm15, %ymm11, %ymm11
vmovdqu %ymm11, 160(%rsi)
vpxor %ymm11, %ymm3, %ymm3
vpandn %ymm8, %ymm12, %ymm11
vpxor %ymm13, %ymm11, %ymm11
vmovdqu %ymm11, 192(%rsi)
vpxor %ymm11, %ymm10, %ymm10
vpandn %ymm14, %ymm8, %ymm11
vpxor %ymm12, %ymm11, %ymm12
vmovdqu %ymm12, 224(%rsi)
vpxor %ymm12, %ymm9, %ymm9
vpandn %ymm13, %ymm15, %ymm11
vpandn %ymm15, %ymm14, %ymm15
vpxor 32(%rdi), %ymm7, %ymm12
vpxor %ymm8, %ymm15, %ymm8
vpxor %ymm14, %ymm11, %ymm13
vpxor 224(%rdi), %ymm6, %ymm11
vpxor %ymm8, %ymm1, %ymm1
vmovdqu %ymm8, 256(%rsi)
vpxor %ymm13, %ymm2, %ymm2
vpxor 416(%rdi), %ymm5, %ymm8
vpaddq %ymm12, %ymm12, %ymm15
vmovdqu %ymm13, 288(%rsi)
vpsrlq $63, %ymm12, %ymm13
vpxor 608(%rdi), %ymm0, %ymm12
vpor %ymm15, %ymm13, %ymm14
vpxor 640(%rdi), %ymm4, %ymm15
vpsllq $6, %ymm11, %ymm13
vpsrlq $58, %ymm11, %ymm11
vpor %ymm13, %ymm11, %ymm11
vpsllq $25, %ymm8, %ymm13
vpsrlq $39, %ymm8, %ymm8
vpor %ymm13, %ymm8, %ymm8
vpsllq $8, %ymm12, %ymm13
vpsrlq $56, %ymm12, %ymm12
vpor %ymm13, %ymm12, %ymm13
vpsllq $18, %ymm15, %ymm12
vpsrlq $46, %ymm15, %ymm15
vpor %ymm12, %ymm15, %ymm12
vpandn %ymm8, %ymm11, %ymm15
vpxor %ymm14, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rsi)
vpxor %ymm15, %ymm3, %ymm3
vpandn %ymm13, %ymm8, %ymm15
vpxor %ymm11, %ymm15, %ymm15
vmovdqu %ymm15, 352(%rsi)
vpxor %ymm15, %ymm10, %ymm10
vpandn %ymm12, %ymm13, %ymm15
vpxor %ymm8, %ymm15, %ymm8
vmovdqu %ymm8, 384(%rsi)
vpxor %ymm8, %ymm9, %ymm9
vpandn %ymm11, %ymm14, %ymm8
vpandn %ymm14, %ymm12, %ymm14
vpxor 128(%rdi), %ymm0, %ymm11
vpxor %ymm13, %ymm14, %ymm15
vpxor %ymm12, %ymm8, %ymm8
vpxor 160(%rdi), %ymm4, %ymm13
vpxor %ymm15, %ymm1, %ymm1
vmovdqu %ymm15, 416(%rsi)
vpxor %ymm8, %ymm2, %ymm2
vpxor 352(%rdi), %ymm7, %ymm12
vpsllq $27, %ymm11, %ymm15
vmovdqu %ymm8, 448(%rsi)
vpsrlq $37, %ymm11, %ymm8
vpxor 544(%rdi), %ymm6, %ymm14
vpor %ymm15, %ymm8, %ymm11
vpxor 736(%rdi), %ymm5, %ymm8
vpsllq $36, %ymm13, %ymm15
vpsrlq $28, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm15
vpsllq $10, %ymm12, %ymm13
vpsrlq $54, %ymm12, %ymm12
vpor %ymm13, %ymm12, %ymm13
vpsllq $15, %ymm14, %ymm12
vpsrlq $49, %ymm14, %ymm14
vpor %ymm12, %ymm14, %ymm14
vpsllq $56, %ymm8, %ymm12
vpsrlq $8, %ymm8, %ymm8
vpor %ymm12, %ymm8, %ymm12
vpandn %ymm13, %ymm15, %ymm8
vpxor %ymm11, %ymm8, %ymm8
vmovdqu %ymm8, 480(%rsi)
vpxor %ymm8, %ymm3, %ymm3
vpandn %ymm14, %ymm13, %ymm8
vpxor %ymm15, %ymm8, %ymm8
vmovdqu %ymm8, 512(%rsi)
vpxor %ymm8, %ymm10, %ymm10
vpandn %ymm12, %ymm14, %ymm8
vpxor %ymm13, %ymm8, %ymm8
vmovdqu %ymm8, 544(%rsi)
vpxor %ymm8, %ymm9, %ymm8
vpxor 64(%rdi), %ymm6, %ymm6
vpandn %ymm15, %ymm11, %ymm9
vpandn %ymm11, %ymm12, %ymm15
vpxor %ymm14, %ymm15, %ymm14
vpxor %ymm12, %ymm9, %ymm9
vpxor 256(%rdi), %ymm5, %ymm5
vpxor %ymm14, %ymm1, %ymm1
vmovdqu %ymm14, 576(%rsi)
vpxor 448(%rdi), %ymm0, %ymm0
vpsllq $62, %ymm6, %ymm13
vpsrlq $2, %ymm6, %ymm6
vpor %ymm13, %ymm6, %ymm6
vpsllq $55, %ymm5, %ymm11
vpsrlq $9, %ymm5, %ymm12
vpxor %ymm9, %ymm2, %ymm5
vmovdqu %ymm9, 608(%rsi)
vpxor 480(%rdi), %ymm4, %ymm4
vpxor 672(%rdi), %ymm7, %ymm2
vpsllq $39, %ymm0, %ymm9
vpor %ymm11, %ymm12, %ymm7
vpsrlq $25, %ymm0, %ymm0
vpsllq $41, %ymm4, %ymm14
vpor %ymm9, %ymm0, %ymm9
vpsrlq $23, %ymm4, %ymm0
vpsllq $2, %ymm2, %ymm4
vpor %ymm14, %ymm0, %ymm0
vpsrlq $62, %ymm2, %ymm2
vpandn %ymm9, %ymm7, %ymm14
vpor %ymm4, %ymm2, %ymm2
vpandn %ymm0, %ymm9, %ymm4
vpxor %ymm6, %ymm14, %ymm11
vpxor %ymm7, %ymm4, %ymm4
vpandn %ymm2, %ymm0, %ymm14
vmovdqu %ymm11, 640(%rsi)
vpxor %ymm11, %ymm3, %ymm3
vpandn %ymm7, %ymm6, %ymm7
vpxor %ymm9, %ymm14, %ymm9
vpandn %ymm6, %ymm2, %ymm6
vpxor %ymm2, %ymm7, %ymm7
vpxor %ymm4, %ymm10, %ymm10
vmovdqu %ymm4, 672(%rsi)
vpxor %ymm0, %ymm6, %ymm0
vpxor %ymm9, %ymm8, %ymm6
vmovdqu %ymm9, 704(%rsi)
vpxor %ymm7, %ymm5, %ymm8
vpaddq %ymm10, %ymm10, %ymm5
vpxor %ymm0, %ymm1, %ymm1
vmovdqu %ymm7, 768(%rsi)
vpaddq %ymm6, %ymm6, %ymm9
vpsrlq $63, %ymm6, %ymm4
vpsrlq $63, %ymm10, %ymm2
vmovdqu %ymm0, 736(%rsi)
vpaddq %ymm1, %ymm1, %ymm7
vpsrlq $63, %ymm1, %ymm0
vpor %ymm9, %ymm4, %ymm9
vpaddq %ymm8, %ymm8, %ymm4
vpor %ymm7, %ymm0, %ymm7
vpxor %ymm3, %ymm9, %ymm9
vpsrlq $63, %ymm8, %ymm0
vpor %ymm5, %ymm2, %ymm2
vpxor %ymm10, %ymm7, %ymm10
vpor %ymm4, %ymm0, %ymm4
vpxor %ymm8, %ymm2, %ymm0
vpaddq %ymm3, %ymm3, %ymm2
vpsrlq $63, %ymm3, %ymm3
vpxor 192(%rsi), %ymm9, %ymm8
vpxor 384(%rsi), %ymm10, %ymm14
vpxor %ymm6, %ymm4, %ymm7
vpor %ymm2, %ymm3, %ymm4
vpxor 576(%rsi), %ymm7, %ymm6
vpxor 0(%rsi), %ymm0, %ymm2
vpxor %ymm1, %ymm4, %ymm5
vpsllq $44, %ymm8, %ymm1
vpsrlq $20, %ymm8, %ymm4
vpsllq $43, %ymm14, %ymm3
vpsrlq $21, %ymm14, %ymm8
vpxor 768(%rsi), %ymm5, %ymm12
vpor %ymm1, %ymm4, %ymm1
vpor %ymm3, %ymm8, %ymm4
vpsllq $21, %ymm6, %ymm3
vpsrlq $43, %ymm6, %ymm6
vpsllq $14, %ymm12, %ymm8
vpor %ymm3, %ymm6, %ymm6
vpsrlq $50, %ymm12, %ymm3
vpandn %ymm4, %ymm1, %ymm11
vpor %ymm8, %ymm3, %ymm3
vpxor %ymm2, %ymm11, %ymm8
vpandn %ymm1, %ymm2, %ymm11
vpandn %ymm6, %ymm4, %ymm13
vpxor %ymm1, %ymm13, %ymm1
vpandn %ymm2, %ymm3, %ymm2
vpxor 32(%rdx), %ymm8, %ymm8
vpxor %ymm3, %ymm11, %ymm15
vpandn %ymm3, %ymm6, %ymm3
vpxor %ymm6, %ymm2, %ymm2
vmovdqu %ymm1, 32(%rdi)
vpxor %ymm4, %ymm3, %ymm6
vmovdqu %ymm2, 96(%rdi)
vmovdqu %ymm6, 64(%rdi)
vmovdqu %ymm8, 0(%rdi)
vpxor 96(%rsi), %ymm7, %ymm4
vpxor 288(%rsi), %ymm5, %ymm3
vpxor 320(%rsi), %ymm0, %ymm11
vmovdqu %ymm15, 128(%rdi)
vpxor 512(%rsi), %ymm9, %ymm12
vpsllq $28, %ymm4, %ymm14
vpsrlq $36, %ymm4, %ymm4
vpor %ymm14, %ymm4, %ymm4
vpxor 704(%rsi), %ymm10, %ymm14
vpsllq $20, %ymm3, %ymm13
vpsrlq $44, %ymm3, %ymm3
vpor %ymm13, %ymm3, %ymm3
vpsllq $3, %ymm11, %ymm13
vpsrlq $61, %ymm11, %ymm11
vpor %ymm13, %ymm11, %ymm13
vpsllq $45, %ymm12, %ymm11
vpsrlq $19, %ymm12, %ymm12
vpor %ymm11, %ymm12, %ymm11
vpsllq $61, %ymm14, %ymm12
vpsrlq $3, %ymm14, %ymm14
vpor %ymm12, %ymm14, %ymm14
vpandn %ymm13, %ymm3, %ymm12
vpxor %ymm4, %ymm12, %ymm12
vmovdqu %ymm12, 160(%rdi)
vpxor %ymm12, %ymm8, %ymm8
vpandn %ymm11, %ymm13, %ymm12
vpxor %ymm3, %ymm12, %ymm12
vmovdqu %ymm12, 192(%rdi)
vpxor %ymm12, %ymm1, %ymm1
vpandn %ymm14, %ymm11, %ymm12
vpxor %ymm13, %ymm12, %ymm12
vmovdqu %ymm12, 224(%rdi)
vpxor %ymm12, %ymm6, %ymm6
vpandn %ymm3, %ymm4, %ymm3
vpandn %ymm4, %ymm14, %ymm4
vpxor 32(%rsi), %ymm9, %ymm13
vpxor %ymm11, %ymm4, %ymm4
vpxor %ymm14, %ymm3, %ymm3
vpxor 224(%rsi), %ymm10, %ymm12
vpxor %ymm4, %ymm2, %ymm2
vmovdqu %ymm4, 256(%rdi)
vpxor %ymm3, %ymm15, %ymm4
vpxor 416(%rsi), %ymm7, %ymm11
vpaddq %ymm13, %ymm13, %ymm14
vmovdqu %ymm3, 288(%rdi)
vpsrlq $63, %ymm13, %ymm3
vpxor 608(%rsi), %ymm5, %ymm15
vpor %ymm14, %ymm3, %ymm3
vpxor 640(%rsi), %ymm0, %ymm14
vpsllq $6, %ymm12, %ymm13
vpsrlq $58, %ymm12, %ymm12
vpor %ymm13, %ymm12, %ymm13
vpsllq $25, %ymm11, %ymm12
vpsrlq $39, %ymm11, %ymm11
vpor %ymm12, %ymm11, %ymm11
vpsllq $8, %ymm15, %ymm12
vpsrlq $56, %ymm15, %ymm15
vpor %ymm12, %ymm15, %ymm15
vpsllq $18, %ymm14, %ymm12
vpsrlq $46, %ymm14, %ymm14
vpor %ymm12, %ymm14, %ymm14
vpandn %ymm11, %ymm13, %ymm12
vpxor %ymm3, %ymm12, %ymm12
vmovdqu %ymm12, 320(%rdi)
vpxor %ymm12, %ymm8, %ymm8
vpandn %ymm15, %ymm11, %ymm12
vpxor %ymm13, %ymm12, %ymm12
vmovdqu %ymm12, 352(%rdi)
vpxor %ymm12, %ymm1, %ymm1
vpandn %ymm14, %ymm15, %ymm12
vpxor %ymm11, %ymm12, %ymm12
vmovdqu %ymm12, 384(%rdi)
vpxor %ymm12, %ymm6, %ymm6
vpandn %ymm13, %ymm3, %ymm13
vpandn %ymm3, %ymm14, %ymm3
vpxor 128(%rsi), %ymm5, %ymm11
vpxor %ymm15, %ymm3, %ymm3
vpxor %ymm14, %ymm13, %ymm14
vpxor 160(%rsi), %ymm0, %ymm15
vpxor %ymm3, %ymm2, %ymm2
vmovdqu %ymm3, 416(%rdi)
vpxor %ymm14, %ymm4, %ymm4
vpxor 352(%rsi), %ymm9, %ymm3
vpsllq $27, %ymm11, %ymm13
vmovdqu %ymm14, 448(%rdi)
vpsrlq $37, %ymm11, %ymm12
vpxor 544(%rsi), %ymm10, %ymm14
vpor %ymm13, %ymm12, %ymm13
vpxor 736(%rsi), %ymm7, %ymm12
vpsllq $36, %ymm15, %ymm11
vpsrlq $28, %ymm15, %ymm15
vpor %ymm11, %ymm15, %ymm15
vpsllq $10, %ymm3, %ymm11
vpsrlq $54, %ymm3, %ymm3
vpor %ymm11, %ymm3, %ymm3
vpsllq $15, %ymm14, %ymm11
vpsrlq $49, %ymm14, %ymm14
vpor %ymm11, %ymm14, %ymm11
vpsllq $56, %ymm12, %ymm14
vpsrlq $8, %ymm12, %ymm12
vpor %ymm14, %ymm12, %ymm12
vpandn %ymm3, %ymm15, %ymm14
vpxor %ymm13, %ymm14, %ymm14
vmovdqu %ymm14, 480(%rdi)
vpxor %ymm14, %ymm8, %ymm8
vpandn %ymm11, %ymm3, %ymm14
vpxor %ymm15, %ymm14, %ymm14
vmovdqu %ymm14, 512(%rdi)
vpxor %ymm14, %ymm1, %ymm1
vpandn %ymm12, %ymm11, %ymm14
vpxor %ymm3, %ymm14, %ymm3
vmovdqu %ymm3, 544(%rdi)
vpxor %ymm3, %ymm6, %ymm3
vpxor 64(%rsi), %ymm10, %ymm6
vpandn %ymm15, %ymm13, %ymm10
vpandn %ymm13, %ymm12, %ymm15
vpxor %ymm11, %ymm15, %ymm15
vpxor %ymm12, %ymm10, %ymm10
vpxor 256(%rsi), %ymm7, %ymm7
vpxor %ymm10, %ymm4, %ymm4
vmovdqu %ymm10, 608(%rdi)
vpsllq $62, %ymm6, %ymm10
vpsrlq $2, %ymm6, %ymm6
vpxor %ymm15, %ymm2, %ymm2
vpor %ymm10, %ymm6, %ymm6
vpsllq $55, %ymm7, %ymm10
vmovdqu %ymm15, 576(%rdi)
vpxor 448(%rsi), %ymm5, %ymm5
vpxor 480(%rsi), %ymm0, %ymm0
vpxor 672(%rsi), %ymm9, %ymm9
vpsrlq $9, %ymm7, %ymm7
vpsllq $39, %ymm5, %ymm12
vpor %ymm10, %ymm7, %ymm10
vpsrlq $25, %ymm5, %ymm7
vpsllq $41, %ymm0, %ymm5
vpor %ymm12, %ymm7, %ymm7
vpsrlq $23, %ymm0, %ymm0
vpsllq $2, %ymm9, %ymm15
vpor %ymm5, %ymm0, %ymm0
vpsrlq $62, %ymm9, %ymm5
vpandn %ymm7, %ymm10, %ymm9
vpor %ymm15, %ymm5, %ymm5
vpandn %ymm0, %ymm7, %ymm11
vpxor %ymm6, %ymm9, %ymm9
vpxor %ymm10, %ymm11, %ymm12
vmovdqu %ymm9, 640(%rdi)
vpxor %ymm9, %ymm8, %ymm11
vpandn %ymm6, %ymm5, %ymm9
vpandn %ymm10, %ymm6, %ymm10
vpandn %ymm5, %ymm0, %ymm8
vpxor %ymm0, %ymm9, %ymm6
vpxor %ymm5, %ymm10, %ymm5
vmovdqu %ymm12, 672(%rdi)
vpxor %ymm12, %ymm1, %ymm12
vpxor %ymm7, %ymm8, %ymm0
vmovdqu %ymm6, 736(%rdi)
vpxor %ymm6, %ymm2, %ymm14
vpxor %ymm5, %ymm4, %ymm15
vmovdqu %ymm0, 704(%rdi)
vpxor %ymm0, %ymm3, %ymm13
vmovdqu %ymm5, 768(%rdi)
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kB_20_1
.p2align 4
kB_20_1:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpsrlq $63, %ymm11, %ymm3
vpaddq %ymm13, %ymm13, %ymm10
vpaddq %ymm11, %ymm11, %ymm1
vpsrlq $63, %ymm13, %ymm9
vpaddq %ymm15, %ymm15, %ymm6
vpsrlq $63, %ymm15, %ymm2
vpsrlq $63, %ymm12, %ymm7
vpor %ymm1, %ymm3, %ymm0
vpaddq %ymm14, %ymm14, %ymm4
vpor %ymm6, %ymm2, %ymm8
vpaddq %ymm12, %ymm12, %ymm2
vpor %ymm10, %ymm9, %ymm1
vpsrlq $63, %ymm14, %ymm9
vpor %ymm2, %ymm7, %ymm3
vpxor %ymm14, %ymm0, %ymm6
vpxor %ymm13, %ymm8, %ymm0
vpxor %ymm11, %ymm1, %ymm5
vpor %ymm4, %ymm9, %ymm7
vpxor %ymm15, %ymm3, %ymm10
vpxor 576(%rdi), %ymm0, %ymm8
vpxor %ymm12, %ymm7, %ymm7
vpxor 768(%rdi), %ymm6, %ymm3
vpxor 192(%rdi), %ymm5, %ymm9
vpsllq $21, %ymm8, %ymm4
vpxor 384(%rdi), %ymm7, %ymm1
vpxor 0(%rdi), %ymm10, %ymm2
vpsrlq $43, %ymm8, %ymm8
vpsllq $14, %ymm3, %ymm14
vpor %ymm4, %ymm8, %ymm8
vpsllq $44, %ymm9, %ymm4
vpsrlq $20, %ymm9, %ymm9
vpsrlq $50, %ymm3, %ymm3
vpor %ymm4, %ymm9, %ymm9
vpsrlq $21, %ymm1, %ymm4
vpor %ymm14, %ymm3, %ymm3
vpsllq $43, %ymm1, %ymm1
vpandn %ymm2, %ymm3, %ymm13
vpor %ymm1, %ymm4, %ymm4
vpxor 96(%rdi), %ymm0, %ymm1
vpandn %ymm3, %ymm8, %ymm15
vpxor %ymm4, %ymm15, %ymm11
vpxor %ymm8, %ymm13, %ymm15
vpandn %ymm8, %ymm4, %ymm8
vpandn %ymm4, %ymm9, %ymm4
vpxor %ymm2, %ymm4, %ymm4
vpandn %ymm9, %ymm2, %ymm2
vpxor %ymm9, %ymm8, %ymm9
vpsrlq $36, %ymm1, %ymm8
vmovdqu %ymm15, 96(%rsi)
vpxor %ymm3, %ymm2, %ymm2
vpsllq $28, %ymm1, %ymm1
vpxor 288(%rdi), %ymm6, %ymm3
vpxor (%rdx), %ymm4, %ymm4
vmovdqu %ymm9, 32(%rsi)
vpor %ymm1, %ymm8, %ymm1
vmovdqu %ymm2, 128(%rsi)
vpsrlq $44, %ymm3, %ymm8
vpsllq $20, %ymm3, %ymm3
vmovdqu %ymm4, 0(%rsi)
vpxor 512(%rdi), %ymm5, %ymm14
vpxor 320(%rdi), %ymm10, %ymm12
vpor %ymm3, %ymm8, %ymm8
vmovdqu %ymm11, 64(%rsi)
vpxor 704(%rdi), %ymm7, %ymm3
vpsllq $3, %ymm12, %ymm13
vpsrlq $61, %ymm12, %ymm12
vpor %ymm13, %ymm12, %ymm12
vpsllq $45, %ymm14, %ymm13
vpsrlq $19, %ymm14, %ymm14
vpor %ymm13, %ymm14, %ymm14
vpsllq $61, %ymm3, %ymm13
vpsrlq $3, %ymm3, %ymm3
vpor %ymm13, %ymm3, %ymm3
vpandn %ymm12, %ymm8, %ymm13
vpxor %ymm1, %ymm13, %ymm13
vmovdqu %ymm13, 160(%rsi)
vpxor %ymm13, %ymm4, %ymm4
vpandn %ymm14, %ymm12, %ymm13
vpxor %ymm8, %ymm13, %ymm13
vmovdqu %ymm13, 192(%rsi)
vpxor %ymm13, %ymm9, %ymm9
vpandn %ymm3, %ymm14, %ymm13
vpxor %ymm12, %ymm13, %ymm13
vmovdqu %ymm13, 224(%rsi)
vpxor %ymm13, %ymm11, %ymm11
vpandn %ymm8, %ymm1, %ymm8
vpandn %ymm1, %ymm3, %ymm1
vpxor 416(%rdi), %ymm0, %ymm13
vpxor %ymm14, %ymm1, %ymm1
vpxor %ymm3, %ymm8, %ymm3
vpxor 32(%rdi), %ymm5, %ymm14
vpxor 608(%rdi), %ymm6, %ymm8
vmovdqu %ymm1, 256(%rsi)
vpxor %ymm1, %ymm15, %ymm1
vpxor %ymm3, %ymm2, %ymm2
vpxor 640(%rdi), %ymm10, %ymm12
vmovdqu %ymm3, 288(%rsi)
vpaddq %ymm14, %ymm14, %ymm3
vpsrlq $63, %ymm14, %ymm14
vpor %ymm3, %ymm14, %ymm15
vpsllq $25, %ymm13, %ymm3
vpxor 224(%rdi), %ymm7, %ymm14
vpsrlq $39, %ymm13, %ymm13
vpor %ymm3, %ymm13, %ymm3
vpsllq $6, %ymm14, %ymm13
vpsrlq $58, %ymm14, %ymm14
vpor %ymm13, %ymm14, %ymm14
vpsllq $8, %ymm8, %ymm13
vpsrlq $56, %ymm8, %ymm8
vpor %ymm13, %ymm8, %ymm8
vpsllq $18, %ymm12, %ymm13
vpsrlq $46, %ymm12, %ymm12
vpor %ymm13, %ymm12, %ymm12
vpandn %ymm3, %ymm14, %ymm13
vpxor %ymm15, %ymm13, %ymm13
vmovdqu %ymm13, 320(%rsi)
vpxor %ymm13, %ymm4, %ymm4
vpandn %ymm8, %ymm3, %ymm13
vpxor %ymm14, %ymm13, %ymm13
vmovdqu %ymm13, 352(%rsi)
vpxor %ymm13, %ymm9, %ymm9
vpandn %ymm12, %ymm8, %ymm13
vpxor %ymm3, %ymm13, %ymm3
vmovdqu %ymm3, 384(%rsi)
vpxor %ymm3, %ymm11, %ymm3
vpandn %ymm14, %ymm15, %ymm13
vpandn %ymm15, %ymm12, %ymm14
vpxor 128(%rdi), %ymm6, %ymm15
vpxor %ymm12, %ymm13, %ymm13
vpxor %ymm8, %ymm14, %ymm8
vpxor 544(%rdi), %ymm7, %ymm11
vpxor 160(%rdi), %ymm10, %ymm12
vmovdqu %ymm8, 416(%rsi)
vpxor %ymm8, %ymm1, %ymm1
vpxor %ymm13, %ymm2, %ymm8
vpxor 736(%rdi), %ymm0, %ymm2
vmovdqu %ymm13, 448(%rsi)
vpxor 352(%rdi), %ymm5, %ymm13
vpsllq $27, %ymm15, %ymm14
vpsrlq $37, %ymm15, %ymm15
vpor %ymm14, %ymm15, %ymm14
vpsllq $36, %ymm12, %ymm15
vpsrlq $28, %ymm12, %ymm12
vpor %ymm15, %ymm12, %ymm12
vpsllq $10, %ymm13, %ymm15
vpsrlq $54, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm13
vpsllq $15, %ymm11, %ymm15
vpsrlq $49, %ymm11, %ymm11
vpor %ymm15, %ymm11, %ymm15
vpsllq $56, %ymm2, %ymm11
vpsrlq $8, %ymm2, %ymm2
vpor %ymm11, %ymm2, %ymm2
vpandn %ymm13, %ymm12, %ymm11
vpxor %ymm14, %ymm11, %ymm11
vmovdqu %ymm11, 480(%rsi)
vpxor %ymm11, %ymm4, %ymm4
vpandn %ymm15, %ymm13, %ymm11
vpxor %ymm12, %ymm11, %ymm11
vmovdqu %ymm11, 512(%rsi)
vpxor %ymm11, %ymm9, %ymm9
vpandn %ymm2, %ymm15, %ymm11
vpxor %ymm13, %ymm11, %ymm11
vmovdqu %ymm11, 544(%rsi)
vpxor %ymm11, %ymm3, %ymm3
vpxor 64(%rdi), %ymm7, %ymm7
vpxor 448(%rdi), %ymm6, %ymm6
vpandn %ymm12, %ymm14, %ymm12
vpxor 256(%rdi), %ymm0, %ymm0
vpandn %ymm14, %ymm2, %ymm14
vpxor %ymm2, %ymm12, %ymm2
vpxor 480(%rdi), %ymm10, %ymm10
vpxor %ymm15, %ymm14, %ymm12
vpsllq $62, %ymm7, %ymm15
vpsrlq $2, %ymm7, %ymm7
vpxor %ymm2, %ymm8, %ymm8
vmovdqu %ymm2, 608(%rsi)
vpor %ymm15, %ymm7, %ymm7
vpsllq $41, %ymm10, %ymm2
vpsllq $39, %ymm6, %ymm13
vpxor %ymm12, %ymm1, %ymm1
vmovdqu %ymm12, 576(%rsi)
vpxor 672(%rdi), %ymm5, %ymm5
vpsrlq $23, %ymm10, %ymm10
vpsrlq $25, %ymm6, %ymm6
vpor %ymm2, %ymm10, %ymm10
vpsrlq $9, %ymm0, %ymm2
vpor %ymm13, %ymm6, %ymm6
vpsllq $55, %ymm0, %ymm0
vpsllq $2, %ymm5, %ymm14
vpor %ymm0, %ymm2, %ymm2
vpsrlq $62, %ymm5, %ymm5
vpandn %ymm10, %ymm6, %ymm0
vpor %ymm14, %ymm5, %ymm5
vpandn %ymm2, %ymm7, %ymm14
vpxor %ymm2, %ymm0, %ymm0
vpandn %ymm6, %ymm2, %ymm2
vpxor %ymm5, %ymm14, %ymm15
vpandn %ymm7, %ymm5, %ymm13
vpxor %ymm7, %ymm2, %ymm2
vpandn %ymm5, %ymm10, %ymm5
vmovdqu %ymm0, 672(%rsi)
vpxor %ymm6, %ymm5, %ymm7
vpxor %ymm10, %ymm13, %ymm10
vpxor %ymm0, %ymm9, %ymm0
vmovdqu %ymm15, 768(%rsi)
vpxor %ymm15, %ymm8, %ymm6
vpxor %ymm10, %ymm1, %ymm5
vpxor %ymm7, %ymm3, %ymm1
vmovdqu %ymm2, 640(%rsi)
vpxor %ymm2, %ymm4, %ymm2
vpaddq %ymm0, %ymm0, %ymm3
vpsrlq $63, %ymm5, %ymm9
vpaddq %ymm5, %ymm5, %ymm4
vmovdqu %ymm7, 704(%rsi)
vpsrlq $63, %ymm1, %ymm8
vpaddq %ymm1, %ymm1, %ymm7
vpor %ymm4, %ymm9, %ymm4
vpor %ymm7, %ymm8, %ymm9
vpsrlq $63, %ymm0, %ymm8
vpsrlq $63, %ymm6, %ymm7
vmovdqu %ymm10, 736(%rsi)
vpsrlq $63, %ymm2, %ymm10
vpxor %ymm0, %ymm4, %ymm0
vpaddq %ymm2, %ymm2, %ymm4
vpaddq %ymm6, %ymm6, %ymm15
vpxor %ymm2, %ymm9, %ymm2
vpor %ymm4, %ymm10, %ymm4
vpor %ymm3, %ymm8, %ymm8
vpor %ymm15, %ymm7, %ymm3
vpxor %ymm6, %ymm8, %ymm7
vpxor 192(%rsi), %ymm2, %ymm9
vpxor 384(%rsi), %ymm0, %ymm6
vpxor %ymm5, %ymm4, %ymm5
vpxor %ymm1, %ymm3, %ymm1
vpxor 0(%rsi), %ymm7, %ymm4
vpxor 768(%rsi), %ymm5, %ymm8
vpsllq $43, %ymm6, %ymm3
vpxor 576(%rsi), %ymm1, %ymm10
vpsrlq $21, %ymm6, %ymm6
vpsrlq $20, %ymm9, %ymm11
vpor %ymm3, %ymm6, %ymm3
vpsllq $44, %ymm9, %ymm9
vpor %ymm9, %ymm11, %ymm9
vpsllq $21, %ymm10, %ymm6
vpsrlq $43, %ymm10, %ymm10
vpsrlq $50, %ymm8, %ymm13
vpor %ymm6, %ymm10, %ymm6
vpxor 96(%rsi), %ymm1, %ymm10
vpsllq $14, %ymm8, %ymm8
vpor %ymm8, %ymm13, %ymm8
vpandn %ymm3, %ymm9, %ymm14
vpxor 288(%rsi), %ymm5, %ymm11
vpandn %ymm9, %ymm4, %ymm13
vpxor %ymm8, %ymm13, %ymm15
vpxor %ymm4, %ymm14, %ymm13
vpandn %ymm4, %ymm8, %ymm4
vpandn %ymm8, %ymm6, %ymm8
vpxor 32(%rdx), %ymm13, %ymm12
vpxor %ymm6, %ymm4, %ymm4
vpandn %ymm6, %ymm3, %ymm6
vpxor %ymm3, %ymm8, %ymm8
vmovdqu %ymm15, 128(%rdi)
vpxor %ymm9, %ymm6, %ymm6
vpsrlq $44, %ymm11, %ymm3
vpsllq $20, %ymm11, %ymm9
vmovdqu %ymm4, 96(%rdi)
vpsrlq $36, %ymm10, %ymm11
vpsllq $28, %ymm10, %ymm10
vmovdqu %ymm8, 64(%rdi)
vpor %ymm10, %ymm11, %ymm14
vmovdqu %ymm6, 32(%rdi)
vmovdqu %ymm12, 0(%rdi)
vpor %ymm9, %ymm3, %ymm10
vpxor 704(%rsi), %ymm0, %ymm3
vpxor 320(%rsi), %ymm7, %ymm9
vpxor 512(%rsi), %ymm2, %ymm11
vpsllq $3, %ymm9, %ymm13
vpsrlq $61, %ymm9, %ymm9
vpor %ymm13, %ymm9, %ymm9
vpsllq $45, %ymm11, %ymm13
vpsrlq $19, %ymm11, %ymm11
vpor %ymm13, %ymm11, %ymm13
vpsllq $61, %ymm3, %ymm11
vpsrlq $3, %ymm3, %ymm3
vpor %ymm11, %ymm3, %ymm3
vpandn %ymm9, %ymm10, %ymm11
vpxor %ymm14, %ymm11, %ymm11
vmovdqu %ymm11, 160(%rdi)
vpxor %ymm11, %ymm12, %ymm12
vpandn %ymm13, %ymm9, %ymm11
vpxor %ymm10, %ymm11, %ymm11
vmovdqu %ymm11, 192(%rdi)
vpxor %ymm11, %ymm6, %ymm6
vpandn %ymm3, %ymm13, %ymm11
vpxor %ymm9, %ymm11, %ymm9
vmovdqu %ymm9, 224(%rdi)
vpxor %ymm9, %ymm8, %ymm8
vpandn %ymm10, %ymm14, %ymm10
vpandn %ymm14, %ymm3, %ymm9
vpxor 32(%rsi), %ymm2, %ymm14
vpxor %ymm13, %ymm9, %ymm9
vpxor %ymm3, %ymm10, %ymm10
vpxor 224(%rsi), %ymm0, %ymm3
vpxor 416(%rsi), %ymm1, %ymm11
vmovdqu %ymm9, 256(%rdi)
vpxor %ymm9, %ymm4, %ymm4
vpxor %ymm10, %ymm15, %ymm9
vpxor 608(%rsi), %ymm5, %ymm15
vmovdqu %ymm10, 288(%rdi)
vpxor 640(%rsi), %ymm7, %ymm10
vpaddq %ymm14, %ymm14, %ymm13
vpsrlq $63, %ymm14, %ymm14
vpor %ymm13, %ymm14, %ymm13
vpsllq $6, %ymm3, %ymm14
vpsrlq $58, %ymm3, %ymm3
vpor %ymm14, %ymm3, %ymm3
vpsllq $25, %ymm11, %ymm14
vpsrlq $39, %ymm11, %ymm11
vpor %ymm14, %ymm11, %ymm11
vpsllq $8, %ymm15, %ymm14
vpsrlq $56, %ymm15, %ymm15
vpor %ymm14, %ymm15, %ymm14
vpsllq $18, %ymm10, %ymm15
vpsrlq $46, %ymm10, %ymm10
vpor %ymm15, %ymm10, %ymm10
vpandn %ymm11, %ymm3, %ymm15
vpxor %ymm13, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rdi)
vpxor %ymm15, %ymm12, %ymm15
vpandn %ymm14, %ymm11, %ymm12
vpxor %ymm3, %ymm12, %ymm12
vmovdqu %ymm12, 352(%rdi)
vpxor %ymm12, %ymm6, %ymm6
vpandn %ymm10, %ymm14, %ymm12
vpxor %ymm11, %ymm12, %ymm12
vmovdqu %ymm12, 384(%rdi)
vpxor %ymm12, %ymm8, %ymm8
vpandn %ymm3, %ymm13, %ymm3
vpandn %ymm13, %ymm10, %ymm13
vpxor 160(%rsi), %ymm7, %ymm12
vpxor %ymm10, %ymm3, %ymm10
vpxor %ymm14, %ymm13, %ymm3
vpxor 544(%rsi), %ymm0, %ymm13
vpxor 128(%rsi), %ymm5, %ymm11
vmovdqu %ymm3, 416(%rdi)
vpxor %ymm3, %ymm4, %ymm3
vpxor %ymm10, %ymm9, %ymm4
vpsrlq $28, %ymm12, %ymm9
vmovdqu %ymm10, 448(%rdi)
vpsllq $36, %ymm12, %ymm10
vpxor 352(%rsi), %ymm2, %ymm12
vpsllq $27, %ymm11, %ymm14
vpor %ymm10, %ymm9, %ymm9
vpsrlq $37, %ymm11, %ymm10
vpor %ymm14, %ymm10, %ymm10
vpxor 736(%rsi), %ymm1, %ymm14
vpsllq $10, %ymm12, %ymm11
vpsrlq $54, %ymm12, %ymm12
vpor %ymm11, %ymm12, %ymm12
vpsllq $15, %ymm13, %ymm11
vpsrlq $49, %ymm13, %ymm13
vpor %ymm11, %ymm13, %ymm13
vpsllq $56, %ymm14, %ymm11
vpsrlq $8, %ymm14, %ymm14
vpor %ymm11, %ymm14, %ymm11
vpandn %ymm12, %ymm9, %ymm14
vpxor %ymm10, %ymm14, %ymm14
vmovdqu %ymm14, 480(%rdi)
vpxor %ymm14, %ymm15, %ymm15
vpandn %ymm13, %ymm12, %ymm14
vpxor %ymm9, %ymm14, %ymm14
vmovdqu %ymm14, 512(%rdi)
vpxor %ymm14, %ymm6, %ymm6
vpandn %ymm11, %ymm13, %ymm14
vpxor %ymm12, %ymm14, %ymm14
vmovdqu %ymm14, 544(%rdi)
vpxor %ymm14, %ymm8, %ymm8
vpxor 448(%rsi), %ymm5, %ymm5
vpxor 256(%rsi), %ymm1, %ymm1
vpandn %ymm9, %ymm10, %ymm9
vpxor 64(%rsi), %ymm0, %ymm0
vpxor %ymm11, %ymm9, %ymm9
vpandn %ymm10, %ymm11, %ymm10
vpxor 480(%rsi), %ymm7, %ymm7
vpxor %ymm13, %ymm10, %ymm10
vpsllq $39, %ymm5, %ymm12
vpsrlq $25, %ymm5, %ymm5
vpxor %ymm9, %ymm4, %ymm4
vmovdqu %ymm9, 608(%rdi)
vpor %ymm12, %ymm5, %ymm5
vpsrlq $9, %ymm1, %ymm9
vpsllq $55, %ymm1, %ymm1
vpxor %ymm10, %ymm3, %ymm3
vmovdqu %ymm10, 576(%rdi)
vpxor 672(%rsi), %ymm2, %ymm10
vpsrlq $2, %ymm0, %ymm2
vpor %ymm1, %ymm9, %ymm9
vpsllq $62, %ymm0, %ymm1
vpsrlq $23, %ymm7, %ymm0
vpor %ymm1, %ymm2, %ymm1
vpsllq $41, %ymm7, %ymm2
vpandn %ymm5, %ymm9, %ymm7
vpor %ymm2, %ymm0, %ymm0
vpsllq $2, %ymm10, %ymm2
vpsrlq $62, %ymm10, %ymm10
vpxor %ymm1, %ymm7, %ymm7
vpor %ymm2, %ymm10, %ymm10
vpandn %ymm9, %ymm1, %ymm2
vpxor %ymm7, %ymm15, %ymm11
vmovdqu %ymm7, 640(%rdi)
vpandn %ymm0, %ymm5, %ymm7
vpxor %ymm9, %ymm7, %ymm9
vpandn %ymm1, %ymm10, %ymm7
vpandn %ymm10, %ymm0, %ymm1
vpxor %ymm10, %ymm2, %ymm10
vpxor %ymm10, %ymm4, %ymm15
vpxor %ymm9, %ymm6, %ymm12
vmovdqu %ymm9, 672(%rdi)
vpxor %ymm5, %ymm1, %ymm5
vpxor %ymm0, %ymm7, %ymm2
vpxor %ymm2, %ymm3, %ymm14
vmovdqu %ymm10, 768(%rdi)
vpxor %ymm5, %ymm8, %ymm13
vmovdqu %ymm5, 704(%rdi)
vmovdqu %ymm2, 736(%rdi)
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kB_30_1
.p2align 4
kB_30_1:
vmovdqu 0(%rdi), %ymm11
vpxor 160(%rdi), %ymm11, %ymm11
vpxor 320(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm11, %ymm11
vpxor 640(%rdi), %ymm11, %ymm11
vmovdqu 32(%rdi), %ymm12
vpxor 192(%rdi), %ymm12, %ymm12
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 512(%rdi), %ymm12, %ymm12
vpxor 672(%rdi), %ymm12, %ymm12
vmovdqu 64(%rdi), %ymm13
vpxor 224(%rdi), %ymm13, %ymm13
vpxor 384(%rdi), %ymm13, %ymm13
vpxor 544(%rdi), %ymm13, %ymm13
vpxor 704(%rdi), %ymm13, %ymm13
vmovdqu 96(%rdi), %ymm14
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm14, %ymm14
vpxor 576(%rdi), %ymm14, %ymm14
vpxor 736(%rdi), %ymm14, %ymm14
vmovdqu 128(%rdi), %ymm15
vpxor 288(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 608(%rdi), %ymm15, %ymm15
vpxor 768(%rdi), %ymm15, %ymm15
.p2align 6
1:
vpsrlq $63, %ymm11, %ymm2
vpaddq %ymm14, %ymm14, %ymm1
vpsrlq $63, %ymm15, %ymm8
vpaddq %ymm15, %ymm15, %ymm10
vpaddq %ymm11, %ymm11, %ymm5
vpsrlq $63, %ymm14, %ymm4
vpsrlq $63, %ymm13, %ymm7
vpor %ymm10, %ymm8, %ymm0
vpaddq %ymm13, %ymm13, %ymm6
vpor %ymm1, %ymm4, %ymm3
vpsrlq $63, %ymm12, %ymm9
vpor %ymm5, %ymm2, %ymm4
vpor %ymm6, %ymm7, %ymm10
vpaddq %ymm12, %ymm12, %ymm5
vpxor %ymm14, %ymm4, %ymm7
vpxor %ymm12, %ymm3, %ymm4
vpxor %ymm13, %ymm0, %ymm2
vpxor %ymm11, %ymm10, %ymm1
vpor %ymm5, %ymm9, %ymm9
vpxor 384(%rdi), %ymm4, %ymm6
vpxor %ymm15, %ymm9, %ymm10
vpxor 768(%rdi), %ymm7, %ymm8
vpxor 192(%rdi), %ymm1, %ymm9
vpxor 576(%rdi), %ymm2, %ymm3
vpsllq $43, %ymm6, %ymm0
vpsrlq $21, %ymm6, %ymm5
vpxor 0(%rdi), %ymm10, %ymm6
vpsrlq $50, %ymm8, %ymm12
vpor %ymm0, %ymm5, %ymm5
vpsrlq $20, %ymm9, %ymm0
vpsllq $44, %ymm9, %ymm11
vpsllq $14, %ymm8, %ymm8
vpxor 96(%rdi), %ymm2, %ymm9
vpor %ymm11, %ymm0, %ymm0
vpor %ymm8, %ymm12, %ymm8
vpsrlq $43, %ymm3, %ymm12
vpsllq $21, %ymm3, %ymm3
vpor %ymm3, %ymm12, %ymm15
vpxor 512(%rdi), %ymm1, %ymm3
vpxor 320(%rdi), %ymm10, %ymm14
vpsllq $28, %ymm9, %ymm12
vpsrlq $36, %ymm9, %ymm9
vpxor 288(%rdi), %ymm7, %ymm13
vpandn %ymm5, %ymm0, %ymm11
vpor %ymm12, %ymm9, %ymm9
vpxor %ymm6, %ymm11, %ymm12
vpxor (%rdx), %ymm12, %ymm12
vmovdqu %ymm12, 0(%rsi)
vpandn %ymm15, %ymm5, %ymm11
vpxor %ymm0, %ymm11, %ymm11
vmovdqu %ymm11, 32(%rsi)
vpandn %ymm0, %ymm6, %ymm0
vpandn %ymm6, %ymm8, %ymm6
vpxor %ymm15, %ymm6, %ymm6
vpandn %ymm8, %ymm15, %ymm15
vpxor %ymm8, %ymm0, %ymm0
vpxor %ymm5, %ymm15, %ymm8
vpxor 704(%rdi), %ymm4, %ymm5
vmovdqu %ymm8, 64(%rsi)
vmovdqu %ymm6, 96(%rsi)
vmovdqu %ymm0, 128(%rsi)
vpsllq $20, %ymm13, %ymm15
vpsrlq $44, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm15
vpsllq $3, %ymm14, %ymm13
vpsrlq $61, %ymm14, %ymm14
vpor %ymm13, %ymm14, %ymm14
vpsllq $45, %ymm3, %ymm13
vpsrlq $19, %ymm3, %ymm3
vpor %ymm13, %ymm3, %ymm3
vpsllq $61, %ymm5, %ymm13
vpsrlq $3, %ymm5, %ymm5
vpor %ymm13, %ymm5, %ymm5
vpandn %ymm14, %ymm15, %ymm13
vpxor %ymm9, %ymm13, %ymm13
vmovdqu %ymm13, 160(%rsi)
vpxor %ymm13, %ymm12, %ymm12
vpandn %ymm3, %ymm14, %ymm13
vpxor %ymm15, %ymm13, %ymm13
vmovdqu %ymm13, 192(%rsi)
vpxor %ymm13, %ymm11, %ymm13
vpandn %ymm5, %ymm3, %ymm11
vpxor %ymm14, %ymm11, %ymm14
vmovdqu %ymm14, 224(%rsi)
vpxor %ymm14, %ymm8, %ymm8
vpandn %ymm15, %ymm9, %ymm14
vpandn %ymm9, %ymm5, %ymm9
vpxor 608(%rdi), %ymm7, %ymm15
vpxor %ymm3, %ymm9, %ymm3
vpxor %ymm5, %ymm14, %ymm5
vpxor 640(%rdi), %ymm10, %ymm9
vpxor 32(%rdi), %ymm1, %ymm14
vmovdqu %ymm3, 256(%rsi)
vpxor %ymm3, %ymm6, %ymm3
vpxor %ymm5, %ymm0, %ymm6
vpxor 416(%rdi), %ymm2, %ymm0
vmovdqu %ymm5, 288(%rsi)
vpsrlq $56, %ymm15, %ymm5
vpaddq %ymm14, %ymm14, %ymm11
vpsrlq $63, %ymm14, %ymm14
vpor %ymm11, %ymm14, %ymm11
vpxor 224(%rdi), %ymm4, %ymm14
vpsllq $8, %ymm15, %ymm15
vpor %ymm15, %ymm5, %ymm5
vpsllq $6, %ymm14, %ymm15
vpsrlq $58, %ymm14, %ymm14
vpor %ymm15, %ymm14, %ymm14
vpsllq $25, %ymm0, %ymm15
vpsrlq $39, %ymm0, %ymm0
vpor %ymm15, %ymm0, %ymm0
vpsllq $18, %ymm9, %ymm15
vpsrlq $46, %ymm9, %ymm9
vpor %ymm15, %ymm9, %ymm9
vpandn %ymm0, %ymm14, %ymm15
vpxor %ymm11, %ymm15, %ymm15
vmovdqu %ymm15, 320(%rsi)
vpxor %ymm15, %ymm12, %ymm15
vpandn %ymm5, %ymm0, %ymm12
vpxor %ymm14, %ymm12, %ymm12
vmovdqu %ymm12, 352(%rsi)
vpxor %ymm12, %ymm13, %ymm13
vpandn %ymm9, %ymm5, %ymm12
vpxor %ymm0, %ymm12, %ymm0
vmovdqu %ymm0, 384(%rsi)
vpxor %ymm0, %ymm8, %ymm8
vpandn %ymm14, %ymm11, %ymm0
vpandn %ymm11, %ymm9, %ymm11
vpxor 544(%rdi), %ymm4, %ymm14
vpxor %ymm5, %ymm11, %ymm5
vpxor %ymm9, %ymm0, %ymm0
vpxor 128(%rdi), %ymm7, %ymm9
vpxor 736(%rdi), %ymm2, %ymm12
vmovdqu %ymm5, 416(%rsi)
vpxor %ymm5, %ymm3, %ymm5
vpxor %ymm0, %ymm6, %ymm6
vpxor 352(%rdi), %ymm1, %ymm3
vmovdqu %ymm0, 448(%rsi)
vpsllq $27, %ymm9, %ymm0
vpsrlq $37, %ymm9, %ymm9
vpor %ymm0, %ymm9, %ymm9
vpsllq $15, %ymm14, %ymm0
vpxor 160(%rdi), %ymm10, %ymm11
vpsrlq $49, %ymm14, %ymm14
vpor %ymm0, %ymm14, %ymm0
vpsllq $36, %ymm11, %ymm14
vpsrlq $28, %ymm11, %ymm11
vpor %ymm14, %ymm11, %ymm14
vpsllq $10, %ymm3, %ymm11
vpsrlq $54, %ymm3, %ymm3
vpor %ymm11, %ymm3, %ymm3
vpsllq $56, %ymm12, %ymm11
vpsrlq $8, %ymm12, %ymm12
vpor %ymm11, %ymm12, %ymm12
vpandn %ymm3, %ymm14, %ymm11
vpxor %ymm9, %ymm11, %ymm11
vmovdqu %ymm11, 480(%rsi)
vpxor %ymm11, %ymm15, %ymm11
vpandn %ymm0, %ymm3, %ymm15
vpxor %ymm14, %ymm15, %ymm15
vmovdqu %ymm15, 512(%rsi)
vpxor %ymm15, %ymm13, %ymm15
vpandn %ymm12, %ymm0, %ymm13
vpxor %ymm3, %ymm13, %ymm3
vmovdqu %ymm3, 544(%rsi)
vpxor %ymm3, %ymm8, %ymm8
vpxor 672(%rdi), %ymm1, %ymm3
vpxor 64(%rdi), %ymm4, %ymm1
vpandn %ymm14, %ymm9, %ymm4
vpxor 480(%rdi), %ymm10, %ymm10
vpxor 448(%rdi), %ymm7, %ymm7
vpandn %ymm9, %ymm12, %ymm9
vpxor %ymm12, %ymm4, %ymm4
vpxor %ymm0, %ymm9, %ymm0
vpxor 256(%rdi), %ymm2, %ymm2
vpsrlq $2, %ymm1, %ymm9
vpsllq $62, %ymm1, %ymm1
vmovdqu %ymm4, 608(%rsi)
vpor %ymm1, %ymm9, %ymm9
vpxor %ymm4, %ymm6, %ymm1
vpsrlq $23, %ymm10, %ymm4
vpsllq $41, %ymm10, %ymm6
vmovdqu %ymm0, 576(%rsi)
vpor %ymm6, %ymm4, %ymm6
vpsllq $2, %ymm3, %ymm10
vpxor %ymm0, %ymm5, %ymm5
vpsrlq $62, %ymm3, %ymm3
vpsllq $55, %ymm2, %ymm0
vpor %ymm10, %ymm3, %ymm3
vpsllq $39, %ymm7, %ymm12
vpsrlq $25, %ymm7, %ymm10
vpsrlq $9, %ymm2, %ymm2
vpandn %ymm3, %ymm6, %ymm7
vpandn %ymm9, %ymm3, %ymm4
vpor %ymm0, %ymm2, %ymm2
vpor %ymm12, %ymm10, %ymm0
vpxor %ymm6, %ymm4, %ymm10
vpxor %ymm0, %ymm7, %ymm4
vpandn %ymm6, %ymm0, %ymm6
vpxor %ymm10, %ymm5, %ymm5
vmovdqu %ymm10, 736(%rsi)
vpandn %ymm2, %ymm9, %ymm7
vpxor %ymm3, %ymm7, %ymm10
vpxor %ymm4, %ymm8, %ymm3
vpandn %ymm0, %ymm2, %ymm7
vpaddq %ymm5, %ymm5, %ymm8
vmovdqu %ymm4, 704(%rsi)
vpsrlq $63, %ymm5, %ymm0
vpxor %ymm2, %ymm6, %ymm4
vpsrlq $63, %ymm3, %ymm13
vpxor %ymm9, %ymm7, %ymm2
vmovdqu %ymm10, 768(%rsi)
vpaddq %ymm3, %ymm3, %ymm7
vpor %ymm8, %ymm0, %ymm8
vmovdqu %ymm2, 640(%rsi)
vpxor %ymm4, %ymm15, %ymm9
vpxor %ymm10, %ymm1, %ymm0
vpxor %ymm2, %ymm11, %ymm10
vpor %ymm7, %ymm13, %ymm7
vpaddq %ymm0, %ymm0, %ymm1
vpxor %ymm9, %ymm8, %ymm2
vmovdqu %ymm4, 672(%rsi)
vpsrlq $63, %ymm10, %ymm6
vpaddq %ymm9, %ymm9, %ymm8
vpsrlq $63, %ymm9, %ymm4
vpaddq %ymm10, %ymm10, %ymm9
vpxor %ymm10, %ymm7, %ymm7
vpsrlq $63, %ymm0, %ymm10
vpor %ymm9, %ymm6, %ymm9
vpxor 384(%rsi), %ymm2, %ymm6
vpor %ymm1, %ymm10, %ymm10
vpxor 192(%rsi), %ymm7, %ymm1
vpor %ymm8, %ymm4, %ymm8
vpxor %ymm5, %ymm9, %ymm4
vpxor %ymm0, %ymm8, %ymm0
vpxor %ymm3, %ymm10, %ymm8
vpsllq $43, %ymm6, %ymm5
vpsrlq $21, %ymm6, %ymm10
vpsrlq $20, %ymm1, %ymm3
vpsllq $44, %ymm1, %ymm1
vpxor 768(%rsi), %ymm4, %ymm6
vpxor 576(%rsi), %ymm8, %ymm9
vpor %ymm1, %ymm3, %ymm1
vpxor 0(%rsi), %ymm0, %ymm3
vpxor 96(%rsi), %ymm8, %ymm14
vpor %ymm5, %ymm10, %ymm10
vpxor 288(%rsi), %ymm4, %ymm5
vpsllq $14, %ymm6, %ymm13
vpsrlq $50, %ymm6, %ymm6
vpandn %ymm10, %ymm1, %ymm11
vpor %ymm13, %ymm6, %ymm6
vpxor %ymm3, %ymm11, %ymm15
vpsllq $28, %ymm14, %ymm13
vpsrlq $36, %ymm14, %ymm11
vpor %ymm13, %ymm11, %ymm14
vpxor 32(%rdx), %ymm15, %ymm15
vpsllq $21, %ymm9, %ymm12
vpsrlq $43, %ymm9, %ymm9
vpor %ymm12, %ymm9, %ymm9
vpxor 512(%rsi), %ymm7, %ymm12
vpxor 320(%rsi), %ymm0, %ymm11
vmovdqu %ymm15, 0(%rdi)
vpandn %ymm9, %ymm10, %ymm13
vpxor %ymm1, %ymm13, %ymm13
vmovdqu %ymm13, 32(%rdi)
vpandn %ymm1, %ymm3, %ymm1
vpandn %ymm3, %ymm6, %ymm3
vpxor %ymm9, %ymm3, %ymm3
vpandn %ymm6, %ymm9, %ymm9
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm10, %ymm9, %ymm9
vpxor 704(%rsi), %ymm2, %ymm6
vmovdqu %ymm9, 64(%rdi)
vmovdqu %ymm3, 96(%rdi)
vmovdqu %ymm1, 128(%rdi)
vpsllq $20, %ymm5, %ymm10
vpsrlq $44, %ymm5, %ymm5
vpor %ymm10, %ymm5, %ymm5
vpsllq $3, %ymm11, %ymm10
vpsrlq $61, %ymm11, %ymm11
vpor %ymm10, %ymm11, %ymm10
vpsllq $45, %ymm12, %ymm11
vpsrlq $19, %ymm12, %ymm12
vpor %ymm11, %ymm12, %ymm11
vpsllq $61, %ymm6, %ymm12
vpsrlq $3, %ymm6, %ymm6
vpor %ymm12, %ymm6, %ymm6
vpandn %ymm10, %ymm5, %ymm12
vpxor %ymm14, %ymm12, %ymm12
vmovdqu %ymm12, 160(%rdi)
vpxor %ymm12, %ymm15, %ymm12
vpandn %ymm11, %ymm10, %ymm15
vpxor %ymm5, %ymm15, %ymm15
vmovdqu %ymm15, 192(%rdi)
vpxor %ymm15, %ymm13, %ymm15
vpandn %ymm6, %ymm11, %ymm13
vpxor %ymm10, %ymm13, %ymm10
vmovdqu %ymm10, 224(%rdi)
vpxor %ymm10, %ymm9, %ymm9
vpandn %ymm5, %ymm14, %ymm5
vpandn %ymm14, %ymm6, %ymm10
vpxor 608(%rsi), %ymm4, %ymm13
vpxor %ymm6, %ymm5, %ymm6
vpxor %ymm11, %ymm10, %ymm5
vpxor 224(%rsi), %ymm2, %ymm10
vpxor 416(%rsi), %ymm8, %ymm11
vmovdqu %ymm5, 256(%rdi)
vpxor %ymm5, %ymm3, %ymm3
vpxor %ymm6, %ymm1, %ymm5
vpxor 32(%rsi), %ymm7, %ymm1
vmovdqu %ymm6, 288(%rdi)
vpxor 640(%rsi), %ymm0, %ymm6
vpaddq %ymm1, %ymm1, %ymm14
vpsrlq $63, %ymm1, %ymm1
vpor %ymm14, %ymm1, %ymm1
vpsllq $6, %ymm10, %ymm14
vpsrlq $58, %ymm10, %ymm10
vpor %ymm14, %ymm10, %ymm10
vpsllq $25, %ymm11, %ymm14
vpsrlq $39, %ymm11, %ymm11
vpor %ymm14, %ymm11, %ymm11
vpsllq $8, %ymm13, %ymm14
vpsrlq $56, %ymm13, %ymm13
vpor %ymm14, %ymm13, %ymm13
vpsllq $18, %ymm6, %ymm14
vpsrlq $46, %ymm6, %ymm6
vpor %ymm14, %ymm6, %ymm6
vpandn %ymm11, %ymm10, %ymm14
vpxor %ymm1, %ymm14, %ymm14
vmovdqu %ymm14, 320(%rdi)
vpxor %ymm14, %ymm12, %ymm14
vpandn %ymm13, %ymm11, %ymm12
vpxor %ymm10, %ymm12, %ymm12
vmovdqu %ymm12, 352(%rdi)
vpxor %ymm12, %ymm15, %ymm12
vpandn %ymm6, %ymm13, %ymm15
vpxor %ymm11, %ymm15, %ymm15
vmovdqu %ymm15, 384(%rdi)
vpxor %ymm15, %ymm9, %ymm9
vpandn %ymm10, %ymm1, %ymm10
vpandn %ymm1, %ymm6, %ymm1
vpxor 160(%rsi), %ymm0, %ymm11
vpxor %ymm13, %ymm1, %ymm1
vpxor %ymm6, %ymm10, %ymm6
vpxor 736(%rsi), %ymm8, %ymm10
vpxor 128(%rsi), %ymm4, %ymm15
vmovdqu %ymm1, 416(%rdi)
vpxor %ymm1, %ymm3, %ymm1
vpxor %ymm6, %ymm5, %ymm3
vpxor 544(%rsi), %ymm2, %ymm5
vmovdqu %ymm6, 448(%rdi)
vpxor 352(%rsi), %ymm7, %ymm6
vpsllq $27, %ymm15, %ymm13
vpsrlq $37, %ymm15, %ymm15
vpor %ymm13, %ymm15, %ymm15
vpsllq $36, %ymm11, %ymm13
vpsrlq $28, %ymm11, %ymm11
vpor %ymm13, %ymm11, %ymm13
vpsllq $10, %ymm6, %ymm11
vpsrlq $54, %ymm6, %ymm6
vpor %ymm11, %ymm6, %ymm6
vpsllq $15, %ymm5, %ymm11
vpsrlq $49, %ymm5, %ymm5
vpor %ymm11, %ymm5, %ymm5
vpsllq $56, %ymm10, %ymm11
vpsrlq $8, %ymm10, %ymm10
vpor %ymm11, %ymm10, %ymm10
vpandn %ymm6, %ymm13, %ymm11
vpxor %ymm15, %ymm11, %ymm11
vmovdqu %ymm11, 480(%rdi)
vpxor %ymm11, %ymm14, %ymm11
vpandn %ymm5, %ymm6, %ymm14
vpxor %ymm13, %ymm14, %ymm14
vmovdqu %ymm14, 512(%rdi)
vpxor %ymm14, %ymm12, %ymm12
vpandn %ymm10, %ymm5, %ymm14
vpxor %ymm6, %ymm14, %ymm6
vmovdqu %ymm6, 544(%rdi)
vpxor %ymm6, %ymm9, %ymm6
vpxor 672(%rsi), %ymm7, %ymm7
vpxor 480(%rsi), %ymm0, %ymm9
vpandn %ymm13, %ymm15, %ymm0
vpxor 64(%rsi), %ymm2, %ymm2
vpxor 256(%rsi), %ymm8, %ymm8
vpandn %ymm15, %ymm10, %ymm13
vpxor %ymm10, %ymm0, %ymm10
vpxor %ymm5, %ymm13, %ymm0
vpxor 448(%rsi), %ymm4, %ymm4
vpsrlq $62, %ymm7, %ymm5
vpsllq $2, %ymm7, %ymm7
vmovdqu %ymm10, 608(%rdi)
vpor %ymm7, %ymm5, %ymm7
vpxor %ymm10, %ymm3, %ymm5
vpsllq $62, %ymm2, %ymm10
vpsrlq $2, %ymm2, %ymm2
vmovdqu %ymm0, 576(%rdi)
vpor %ymm10, %ymm2, %ymm2
vpsllq $55, %ymm8, %ymm10
vpsrlq $9, %ymm8, %ymm8
vpxor %ymm0, %ymm1, %ymm1
vpsrlq $25, %ymm4, %ymm3
vpor %ymm10, %ymm8, %ymm10
vpsrlq $23, %ymm9, %ymm0
vpandn %ymm2, %ymm7, %ymm8
vpsllq $41, %ymm9, %ymm9
vpsllq $39, %ymm4, %ymm4
vpandn %ymm10, %ymm2, %ymm13
vpor %ymm9, %ymm0, %ymm0
vpor %ymm4, %ymm3, %ymm9
vpxor %ymm7, %ymm13, %ymm4
vpandn %ymm7, %ymm0, %ymm7
vpxor %ymm0, %ymm8, %ymm3
vpandn %ymm0, %ymm9, %ymm0
vmovdqu %ymm4, 768(%rdi)
vpxor %ymm4, %ymm5, %ymm15
vpandn %ymm9, %ymm10, %ymm5
vpxor %ymm9, %ymm7, %ymm8
vpxor %ymm10, %ymm0, %ymm7
vpxor %ymm3, %ymm1, %ymm14
vmovdqu %ymm3, 736(%rdi)
vpxor %ymm2, %ymm5, %ymm1
vmovdqu %ymm8, 704(%rdi)
vpxor %ymm7, %ymm12, %ymm12
vpxor %ymm8, %ymm6, %ymm13
vpxor %ymm1, %ymm11, %ymm11
vmovdqu %ymm7, 672(%rdi)
vmovdqu %ymm1, 640(%rdi)
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vzeroupper
ret

.globl kC_12_7
.p2align 4
kC_12_7:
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
vpsrlq $63, %ymm2, %ymm13
vpsrlq $63, %ymm3, %ymm11
vpaddq %ymm3, %ymm3, %ymm15
vpaddq %ymm2, %ymm2, %ymm10
vpxor %ymm0, %ymm13, %ymm14
vpxor %ymm1, %ymm11, %ymm11
vpsrlq $63, %ymm1, %ymm12
vpxor %ymm10, %ymm14, %ymm14
vpxor %ymm15, %ymm11, %ymm13
vpaddq %ymm1, %ymm1, %ymm10
vpxor %ymm4, %ymm12, %ymm12
vpxor %ymm10, %ymm12, %ymm10
vpxor 192(%rdi), %ymm14, %ymm11
vpsrlq $63, %ymm4, %ymm15
vpaddq %ymm4, %ymm4, %ymm12
vpxor %ymm2, %ymm15, %ymm15
vpxor 384(%rdi), %ymm13, %ymm1
vpxor 0(%rdi), %ymm10, %ymm2
vpxor %ymm12, %ymm15, %ymm12
vpsrlq $63, %ymm0, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vpaddq %ymm0, %ymm0, %ymm0
vpxor 576(%rdi), %ymm12, %ymm3
vpxor %ymm0, %ymm15, %ymm15
vpxor %ymm9, %ymm15, %ymm4
vpsllq $44, %ymm11, %ymm9
vpsrlq $20, %ymm11, %ymm11
vpor %ymm9, %ymm11, %ymm11
vpsllq $43, %ymm1, %ymm0
vpsrlq $21, %ymm1, %ymm1
vpor %ymm0, %ymm1, %ymm1
vpsrlq $50, %ymm4, %ymm9
vpsllq $21, %ymm3, %ymm0
vpsrlq $43, %ymm3, %ymm3
vpor %ymm0, %ymm3, %ymm3
vpsllq $14, %ymm4, %ymm0
vpor %ymm0, %ymm9, %ymm0
vpandn %ymm1, %ymm11, %ymm4
vpxor %ymm2, %ymm4, %ymm4
vpxor (%rdx), %ymm4, %ymm4
vmovdqu %ymm4, 0(%rsi)
vpandn %ymm0, %ymm3, %ymm9
vpandn %ymm3, %ymm1, %ymm4
vpxor %ymm1, %ymm9, %ymm9
vpxor %ymm11, %ymm4, %ymm1
vmovdqu %ymm9, 64(%rsi)
vpandn %ymm11, %ymm2, %ymm11
vpandn %ymm2, %ymm0, %ymm2
vpxor 96(%rdi), %ymm12, %ymm9
vpxor %ymm3, %ymm2, %ymm4
vmovdqu %ymm1, 32(%rsi)
vpxor %ymm0, %ymm11, %ymm11
vpxor 288(%rdi), %ymm15, %ymm0
vmovdqu %ymm4, 96(%rsi)
vpxor 320(%rdi), %ymm10, %ymm2
vmovdqu %ymm11, 128(%rsi)
vpxor 512(%rdi), %ymm14, %ymm11
vpsrlq $36, %ymm9, %ymm4
vpsllq $28, %ymm9, %ymm1
vpor %ymm1, %ymm4, %ymm4
vpxor %ymm7, %ymm13, %ymm3
vpsllq $20, %ymm0, %ymm1
vpsrlq $44, %ymm0, %ymm9
vpor %ymm1, %ymm9, %ymm7
vpsllq $61, %ymm3, %ymm1
vpsrlq $3, %ymm3, %ymm3
vpor %ymm1, %ymm3, %ymm9
vpsllq $45, %ymm11, %ymm1
vpsrlq $19, %ymm11, %ymm11
vpor %ymm1, %ymm11, %ymm11
vpsrlq $61, %ymm2, %ymm3
vpsllq $3, %ymm2, %ymm0
vpor %ymm0, %ymm3, %ymm2
vpandn %ymm4, %ymm9, %ymm1
vpandn %ymm9, %ymm11, %ymm3
vpandn %ymm2, %ymm7, %ymm0
vpxor %ymm4, %ymm0, %ymm0
vmovdqu %ymm0, 160(%rsi)
vpandn %ymm11, %ymm2, %ymm0
vpxor %ymm11, %ymm1, %ymm11
vpxor %ymm2, %ymm3, %ymm1
vpandn %ymm7, %ymm4, %ymm4
vmovdqu %ymm1, 224(%rsi)
vpxor %ymm7, %ymm0, %ymm2
vpxor 32(%rdi), %ymm14, %ymm0
vpxor %ymm9, %ymm4, %ymm1
vmovdqu %ymm2, 192(%rsi)
vpxor 224(%rdi), %ymm13, %ymm7
vmovdqu %ymm11, 256(%rsi)
vpxor 416(%rdi), %ymm12, %ymm11
vmovdqu %ymm1, 288(%rsi)
vpxor 608(%rdi), %ymm15, %ymm1
vpaddq %ymm0, %ymm0, %ymm3
vpsrlq $63, %ymm0, %ymm0
vpor %ymm3, %ymm0, %ymm4
vpxor %ymm5, %ymm10, %ymm9
vpsrlq $58, %ymm7, %ymm3
vpsllq $6, %ymm7, %ymm7
vpor %ymm7, %ymm3, %ymm3
vpsllq $18, %ymm9, %ymm0
vpsrlq $46, %ymm9, %ymm2
vpor %ymm0, %ymm2, %ymm9
vpsllq $25, %ymm11, %ymm2
vpsrlq $39, %ymm11, %ymm11
vpor %ymm2, %ymm11, %ymm11
vpsrlq $56, %ymm1, %ymm5
vpsllq $8, %ymm1, %ymm1
vpor %ymm1, %ymm5, %ymm1
vpandn %ymm4, %ymm9, %ymm0
vpandn %ymm11, %ymm3, %ymm2
vpandn %ymm3, %ymm4, %ymm7
vpxor %ymm4, %ymm2, %ymm2
vpxor %ymm1, %ymm0, %ymm0
vpxor %ymm9, %ymm7, %ymm4
vpandn %ymm9, %ymm1, %ymm7
vmovdqu %ymm2, 320(%rsi)
vpxor %ymm11, %ymm7, %ymm9
vpandn %ymm1, %ymm11, %ymm11
vpxor 128(%rdi), %ymm15, %ymm1
vmovdqu %ymm0, 416(%rsi)
vpxor %ymm3, %ymm11, %ymm11
vmovdqu %ymm9, 384(%rsi)
vmovdqu %ymm11, 352(%rsi)
vpxor 352(%rdi), %ymm14, %ymm11
vpxor 160(%rdi), %ymm10, %ymm2
vmovdqu %ymm4, 448(%rsi)
vpxor 544(%rdi), %ymm13, %ymm9
vpsllq $27, %ymm1, %ymm7
vpsrlq $37, %ymm1, %ymm5
vpor %ymm7, %ymm5, %ymm7
vpxor %ymm8, %ymm12, %ymm4
vpsrlq $28, %ymm2, %ymm0
vpsllq $36, %ymm2, %ymm5
vpor %ymm5, %ymm0, %ymm1
vpsllq $10, %ymm11, %ymm2
vpsrlq $54, %ymm11, %ymm11
vpor %ymm2, %ymm11, %ymm11
vpsllq $56, %ymm4, %ymm5
vpsrlq $8, %ymm4, %ymm0
vpor %ymm5, %ymm0, %ymm3
vpsrlq $49, %ymm9, %ymm5
vpsllq $15, %ymm9, %ymm4
vpandn %ymm11, %ymm1, %ymm9
vpor %ymm4, %ymm5, %ymm4
vpxor %ymm7, %ymm9, %ymm8
vpandn %ymm7, %ymm3, %ymm9
vpandn %ymm1, %ymm7, %ymm7
vpxor %ymm4, %ymm9, %ymm0
vpandn %ymm3, %ymm4, %ymm5
vpxor %ymm3, %ymm7, %ymm2
vpandn %ymm4, %ymm11, %ymm9
vmovdqu %ymm8, 480(%rsi)
vpxor %ymm11, %ymm5, %ymm11
vpxor %ymm1, %ymm9, %ymm5
vpxor 0(%rsi), %ymm8, %ymm7
vmovdqu %ymm0, 576(%rsi)
vpxor 32(%rsi), %ymm5, %ymm4
vmovdqu %ymm11, 544(%rsi)
vmovdqu %ymm5, 512(%rsi)
vpxor 64(%rsi), %ymm11, %ymm11
vpxor 96(%rsi), %ymm0, %ymm0
vpxor 128(%rsi), %ymm2, %ymm8
vmovdqu %ymm2, 608(%rsi)
vpxor 64(%rdi), %ymm13, %ymm13
vpxor 160(%rsi), %ymm7, %ymm2
vpxor 192(%rsi), %ymm4, %ymm4
vpxor 224(%rsi), %ymm11, %ymm11
vpxor 256(%rsi), %ymm0, %ymm1
vpxor 288(%rsi), %ymm8, %ymm5
vpxor 256(%rdi), %ymm12, %ymm12
vpsrlq $2, %ymm13, %ymm7
vpsllq $62, %ymm13, %ymm13
vpor %ymm13, %ymm7, %ymm13
vpxor 320(%rsi), %ymm2, %ymm9
vpxor 352(%rsi), %ymm4, %ymm7
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 384(%rsi), %ymm11, %ymm11
vpxor 416(%rsi), %ymm1, %ymm4
vpxor 448(%rsi), %ymm5, %ymm5
vpxor 480(%rdi), %ymm10, %ymm10
vpxor %ymm6, %ymm14, %ymm14
vpsllq $55, %ymm12, %ymm3
vpsrlq $9, %ymm12, %ymm12
vpsrlq $62, %ymm14, %ymm1
vpsllq $2, %ymm14, %ymm14
vpor %ymm3, %ymm12, %ymm12
vpor %ymm14, %ymm1, %ymm14
vpsrlq $25, %ymm15, %ymm0
vpsllq $39, %ymm15, %ymm15
vpor %ymm15, %ymm0, %ymm15
vpsllq $41, %ymm10, %ymm0
vpsrlq $23, %ymm10, %ymm10
vpandn %ymm13, %ymm14, %ymm2
vpandn %ymm15, %ymm12, %ymm8
vpor %ymm0, %ymm10, %ymm10
vpxor %ymm13, %ymm8, %ymm0
vpandn %ymm12, %ymm13, %ymm13
vpxor %ymm10, %ymm2, %ymm2
vpandn %ymm14, %ymm10, %ymm8
vpxor %ymm14, %ymm13, %ymm13
vpandn %ymm10, %ymm15, %ymm14
vpxor %ymm15, %ymm8, %ymm10
vpxor %ymm12, %ymm14, %ymm15
vpxor %ymm0, %ymm9, %ymm12
vpxor %ymm2, %ymm4, %ymm14
vpxor %ymm15, %ymm7, %ymm9
vpsrlq $63, %ymm14, %ymm1
vpxor %ymm10, %ymm11, %ymm11
vpaddq %ymm14, %ymm14, %ymm8
vpxor %ymm9, %ymm1, %ymm3
vpsrlq $63, %ymm11, %ymm7
vpxor %ymm13, %ymm5, %ymm5
vpaddq %ymm11, %ymm11, %ymm6
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm12, %ymm7, %ymm1
vpsrlq $63, %ymm9, %ymm8
vpaddq %ymm9, %ymm9, %ymm7
vpxor %ymm6, %ymm1, %ymm4
vpxor %ymm5, %ymm8, %ymm1
vpsrlq $63, %ymm5, %ymm8
vpaddq %ymm5, %ymm5, %ymm9
vpxor %ymm7, %ymm1, %ymm1
vpxor %ymm11, %ymm8, %ymm11
vpxor 384(%rsi), %ymm3, %ymm8
vpxor 192(%rsi), %ymm4, %ymm5
vpxor %ymm9, %ymm11, %ymm11
vpxor 0(%rsi), %ymm1, %ymm9
vpsrlq $63, %ymm12, %ymm7
vpxor %ymm14, %ymm7, %ymm14
vpaddq %ymm12, %ymm12, %ymm12
vpxor 576(%rsi), %ymm11, %ymm7
vpxor %ymm12, %ymm14, %ymm12
vpxor %ymm13, %ymm12, %ymm14
vpsrlq $21, %ymm8, %ymm13
vpsllq $44, %ymm5, %ymm6
vpsrlq $20, %ymm5, %ymm5
vpor %ymm6, %ymm5, %ymm5
vpsllq $43, %ymm8, %ymm8
vpor %ymm8, %ymm13, %ymm13
vpsllq $21, %ymm7, %ymm8
vpsrlq $43, %ymm7, %ymm6
vpor %ymm8, %ymm6, %ymm6
vpandn %ymm13, %ymm5, %ymm7
vpsllq $14, %ymm14, %ymm8
vpsrlq $50, %ymm14, %ymm14
vpor %ymm8, %ymm14, %ymm14
vpxor %ymm9, %ymm7, %ymm7
vpxor 32(%rdx), %ymm7, %ymm8
vmovdqu %ymm8, 0(%rdi)
vpandn %ymm9, %ymm14, %ymm7
vpandn %ymm6, %ymm13, %ymm8
vpxor %ymm5, %ymm8, %ymm8
vpandn %ymm5, %ymm9, %ymm5
vmovdqu %ymm8, 32(%rdi)
vpxor %ymm14, %ymm5, %ymm8
vpxor %ymm6, %ymm7, %ymm9
vpandn %ymm14, %ymm6, %ymm14
vpxor 96(%rsi), %ymm11, %ymm5
vmovdqu %ymm8, 128(%rdi)
vpxor %ymm13, %ymm14, %ymm14
vpxor 288(%rsi), %ymm12, %ymm13
vmovdqu %ymm14, 64(%rdi)
vmovdqu %ymm9, 96(%rdi)
vpxor 320(%rsi), %ymm1, %ymm14
vpxor 512(%rsi), %ymm4, %ymm9
vpsllq $28, %ymm5, %ymm8
vpsrlq $36, %ymm5, %ymm5
vpor %ymm8, %ymm5, %ymm6
vpxor %ymm10, %ymm3, %ymm10
vpsllq $20, %ymm13, %ymm7
vpsrlq $44, %ymm13, %ymm13
vpor %ymm7, %ymm13, %ymm13
vpsllq $61, %ymm10, %ymm7
vpsrlq $3, %ymm10, %ymm10
vpor %ymm7, %ymm10, %ymm10
vpsllq $3, %ymm14, %ymm7
vpsrlq $61, %ymm14, %ymm14
vpor %ymm7, %ymm14, %ymm14
vpsrlq $19, %ymm9, %ymm8
vpsllq $45, %ymm9, %ymm7
vpor %ymm7, %ymm8, %ymm8
vpandn %ymm6, %ymm10, %ymm7
vpandn %ymm14, %ymm13, %ymm5
vpxor %ymm6, %ymm5, %ymm9
vmovdqu %ymm9, 160(%rdi)
vpandn %ymm13, %ymm6, %ymm6
vpxor %ymm8, %ymm7, %ymm5
vpandn %ymm10, %ymm8, %ymm9
vpandn %ymm8, %ymm14, %ymm7
vpxor %ymm10, %ymm6, %ymm10
vpxor %ymm13, %ymm7, %ymm13
vpxor %ymm14, %ymm9, %ymm14
vmovdqu %ymm5, 256(%rdi)
vpxor 32(%rsi), %ymm4, %ymm6
vmovdqu %ymm13, 192(%rdi)
vpxor 224(%rsi), %ymm3, %ymm13
vmovdqu %ymm14, 224(%rdi)
vpxor 416(%rsi), %ymm11, %ymm14
vmovdqu %ymm10, 288(%rdi)
vpxor 608(%rsi), %ymm12, %ymm10
vpsrlq $63, %ymm6, %ymm9
vpaddq %ymm6, %ymm6, %ymm7
vpor %ymm7, %ymm9, %ymm7
vpxor %ymm0, %ymm1, %ymm6
vpsllq $6, %ymm13, %ymm0
vpsrlq $58, %ymm13, %ymm13
vpor %ymm0, %ymm13, %ymm13
vpsllq $18, %ymm6, %ymm0
vpsrlq $46, %ymm6, %ymm8
vpor %ymm0, %ymm8, %ymm9
vpsrlq $56, %ymm10, %ymm0
vpsllq $8, %ymm10, %ymm10
vpor %ymm10, %ymm0, %ymm10
vpsllq $25, %ymm14, %ymm0
vpsrlq $39, %ymm14, %ymm14
vpor %ymm0, %ymm14, %ymm14
vpandn %ymm9, %ymm10, %ymm6
vpandn %ymm7, %ymm9, %ymm0
vpxor %ymm10, %ymm0, %ymm8
vpxor %ymm14, %ymm6, %ymm6
vpandn %ymm10, %ymm14, %ymm10
vpandn %ymm14, %ymm13, %ymm14
vmovdqu %ymm8, 416(%rdi)
vpxor %ymm13, %ymm10, %ymm10
vpandn %ymm13, %ymm7, %ymm13
vpxor %ymm7, %ymm14, %ymm14
vmovdqu %ymm6, 384(%rdi)
vpxor %ymm9, %ymm13, %ymm13
vmovdqu %ymm14, 320(%rdi)
vpxor 128(%rsi), %ymm12, %ymm14
vmovdqu %ymm10, 352(%rdi)
vpxor 160(%rsi), %ymm1, %ymm10
vpxor 352(%rsi), %ymm4, %ymm6
vmovdqu %ymm13, 448(%rdi)
vpxor 544(%rsi), %ymm3, %ymm13
vpsllq $27, %ymm14, %ymm7
vpsrlq $37, %ymm14, %ymm0
vpor %ymm7, %ymm0, %ymm14
vpsrlq $54, %ymm6, %ymm9
vpxor %ymm2, %ymm11, %ymm8
vpsllq $10, %ymm6, %ymm2
vpor %ymm2, %ymm9, %ymm9
vpsllq $15, %ymm13, %ymm7
vpsrlq $49, %ymm13, %ymm13
vpor %ymm7, %ymm13, %ymm13
vpsrlq $28, %ymm10, %ymm0
vpsllq $36, %ymm10, %ymm10
vpor %ymm10, %ymm0, %ymm5
vpsllq $56, %ymm8, %ymm10
vpsrlq $8, %ymm8, %ymm6
vpandn %ymm13, %ymm9, %ymm7
vpor %ymm10, %ymm6, %ymm10
vpxor %ymm5, %ymm7, %ymm6
vpandn %ymm9, %ymm5, %ymm7
vpandn %ymm5, %ymm14, %ymm8
vpxor %ymm14, %ymm7, %ymm2
vpandn %ymm14, %ymm10, %ymm14
vpxor %ymm10, %ymm8, %ymm5
vpandn %ymm10, %ymm13, %ymm10
vmovdqu %ymm6, 512(%rdi)
vpxor %ymm9, %ymm10, %ymm10
vpxor %ymm13, %ymm14, %ymm14
vmovdqu %ymm2, 480(%rdi)
vpxor 128(%rdi), %ymm5, %ymm13
vpxor 32(%rdi), %ymm6, %ymm0
vpxor 0(%rdi), %ymm2, %ymm7
vpxor 96(%rdi), %ymm14, %ymm6
vmovdqu %ymm5, 608(%rdi)
vpxor 64(%rdi), %ymm10, %ymm5
vmovdqu %ymm10, 544(%rdi)
vmovdqu %ymm14, 576(%rdi)
vpxor 64(%rsi), %ymm3, %ymm10
vpxor 288(%rdi), %ymm13, %ymm14
vpxor 192(%rdi), %ymm0, %ymm13
vpxor 256(%rdi), %ymm6, %ymm3
vpxor 160(%rdi), %ymm7, %ymm0
vpxor 224(%rdi), %ymm5, %ymm7
vpxor 256(%rsi), %ymm11, %ymm11
vpsrlq $2, %ymm10, %ymm5
vpsllq $62, %ymm10, %ymm10
vpor %ymm10, %ymm5, %ymm10
vpxor 448(%rdi), %ymm14, %ymm14
vpxor 352(%rdi), %ymm13, %ymm13
vpxor 416(%rdi), %ymm3, %ymm3
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 448(%rsi), %ymm12, %ymm12
vpxor 384(%rdi), %ymm7, %ymm2
vpsrlq $9, %ymm11, %ymm9
vpxor %ymm15, %ymm4, %ymm15
vpxor 480(%rsi), %ymm1, %ymm7
vpsllq $55, %ymm11, %ymm11
vpsrlq $62, %ymm15, %ymm5
vpor %ymm11, %ymm9, %ymm11
vpsllq $2, %ymm15, %ymm15
vpor %ymm15, %ymm5, %ymm15
vpsrlq $25, %ymm12, %ymm5
vpsllq $39, %ymm12, %ymm12
vpsllq $41, %ymm7, %ymm9
vpor %ymm12, %ymm5, %ymm12
vpsrlq $23, %ymm7, %ymm7
vpandn %ymm10, %ymm15, %ymm8
vpor %ymm9, %ymm7, %ymm1
vpandn %ymm11, %ymm10, %ymm9
vpandn %ymm12, %ymm11, %ymm4
vpxor %ymm10, %ymm4, %ymm5
vpxor %ymm15, %ymm9, %ymm9
vpandn %ymm15, %ymm1, %ymm10
vpxor %ymm1, %ymm8, %ymm8
vpxor %ymm12, %ymm10, %ymm7
vpandn %ymm1, %ymm12, %ymm10
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm9, %ymm14, %ymm4
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm11, %ymm10, %ymm6
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm6, %ymm13, %ymm1
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kC_20_7
.p2align 4
kC_20_7:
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
vpsrlq $63, %ymm2, %ymm11
vpaddq %ymm3, %ymm3, %ymm13
vpsrlq $63, %ymm3, %ymm10
vpaddq %ymm2, %ymm2, %ymm14
vpxor %ymm0, %ymm11, %ymm11
vpxor %ymm1, %ymm10, %ymm12
vpsrlq $63, %ymm1, %ymm15
vpxor %ymm14, %ymm11, %ymm10
vpxor %ymm13, %ymm12, %ymm11
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm4, %ymm15, %ymm12
vpxor %ymm14, %ymm12, %ymm14
vpxor 384(%rdi), %ymm11, %ymm13
vpxor 192(%rdi), %ymm10, %ymm15
vpsrlq $63, %ymm4, %ymm12
vpxor %ymm2, %ymm12, %ymm12
vpaddq %ymm4, %ymm4, %ymm4
vpxor 0(%rdi), %ymm14, %ymm2
vpxor %ymm4, %ymm12, %ymm12
vpsrlq $63, %ymm0, %ymm1
vpxor %ymm3, %ymm1, %ymm1
vpaddq %ymm0, %ymm0, %ymm3
vpxor 576(%rdi), %ymm12, %ymm4
vpxor %ymm3, %ymm1, %ymm1
vpxor %ymm9, %ymm1, %ymm9
vpsllq $14, %ymm9, %ymm3
vpsllq $44, %ymm15, %ymm0
vpsrlq $20, %ymm15, %ymm15
vpor %ymm0, %ymm15, %ymm15
vpsllq $43, %ymm13, %ymm0
vpsrlq $21, %ymm13, %ymm13
vpor %ymm0, %ymm13, %ymm13
vpsllq $21, %ymm4, %ymm0
vpsrlq $43, %ymm4, %ymm4
vpor %ymm0, %ymm4, %ymm4
vpsrlq $50, %ymm9, %ymm0
vpor %ymm3, %ymm0, %ymm0
vpandn %ymm13, %ymm15, %ymm3
vpxor %ymm2, %ymm3, %ymm9
vpxor (%rdx), %ymm9, %ymm9
vmovdqu %ymm9, 0(%rsi)
vpxor 96(%rdi), %ymm12, %ymm9
vpandn %ymm4, %ymm13, %ymm3
vpxor %ymm15, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rsi)
vpandn %ymm0, %ymm4, %ymm3
vpxor %ymm13, %ymm3, %ymm13
vmovdqu %ymm13, 64(%rsi)
vpandn %ymm15, %ymm2, %ymm15
vpandn %ymm2, %ymm0, %ymm13
vpxor 512(%rdi), %ymm10, %ymm2
vpxor %ymm4, %ymm13, %ymm13
vpxor %ymm0, %ymm15, %ymm15
vpxor 320(%rdi), %ymm14, %ymm4
vpxor 288(%rdi), %ymm1, %ymm3
vmovdqu %ymm13, 96(%rsi)
vpxor %ymm7, %ymm11, %ymm13
vmovdqu %ymm15, 128(%rsi)
vpsrlq $3, %ymm13, %ymm15
vpsllq $61, %ymm13, %ymm13
vpor %ymm13, %ymm15, %ymm13
vpsllq $28, %ymm9, %ymm15
vpsrlq $36, %ymm9, %ymm0
vpor %ymm15, %ymm0, %ymm15
vpsllq $45, %ymm2, %ymm9
vpsrlq $19, %ymm2, %ymm2
vpor %ymm9, %ymm2, %ymm2
vpsllq $20, %ymm3, %ymm7
vpsrlq $44, %ymm3, %ymm3
vpor %ymm7, %ymm3, %ymm3
vpsllq $3, %ymm4, %ymm9
vpsrlq $61, %ymm4, %ymm0
vpandn %ymm13, %ymm2, %ymm7
vpor %ymm9, %ymm0, %ymm9
vpxor 32(%rdi), %ymm10, %ymm0
vpandn %ymm9, %ymm3, %ymm4
vpxor %ymm15, %ymm4, %ymm4
vmovdqu %ymm4, 160(%rsi)
vpandn %ymm2, %ymm9, %ymm4
vpxor %ymm9, %ymm7, %ymm7
vmovdqu %ymm7, 224(%rsi)
vpxor %ymm3, %ymm4, %ymm9
vpandn %ymm3, %ymm15, %ymm4
vpandn %ymm15, %ymm13, %ymm15
vpxor 224(%rdi), %ymm11, %ymm3
vpxor %ymm2, %ymm15, %ymm15
vmovdqu %ymm9, 192(%rsi)
vpxor %ymm13, %ymm4, %ymm13
vpxor 608(%rdi), %ymm1, %ymm2
vpxor 416(%rdi), %ymm12, %ymm9
vmovdqu %ymm15, 256(%rsi)
vpxor %ymm5, %ymm14, %ymm15
vmovdqu %ymm13, 288(%rsi)
vpsllq $18, %ymm15, %ymm13
vpsrlq $46, %ymm15, %ymm15
vpor %ymm13, %ymm15, %ymm13
vpsrlq $63, %ymm0, %ymm15
vpaddq %ymm0, %ymm0, %ymm5
vpor %ymm5, %ymm15, %ymm15
vpsllq $6, %ymm3, %ymm7
vpsrlq $58, %ymm3, %ymm0
vpor %ymm7, %ymm0, %ymm0
vpsllq $25, %ymm9, %ymm7
vpsrlq $39, %ymm9, %ymm4
vpandn %ymm15, %ymm13, %ymm3
vpor %ymm7, %ymm4, %ymm7
vpsllq $8, %ymm2, %ymm4
vpsrlq $56, %ymm2, %ymm2
vpandn %ymm0, %ymm15, %ymm9
vpor %ymm4, %ymm2, %ymm4
vpxor 128(%rdi), %ymm1, %ymm5
vpandn %ymm7, %ymm0, %ymm2
vpxor %ymm15, %ymm2, %ymm15
vmovdqu %ymm15, 320(%rsi)
vpxor 160(%rdi), %ymm14, %ymm15
vpandn %ymm4, %ymm7, %ymm2
vpxor %ymm0, %ymm2, %ymm2
vmovdqu %ymm2, 352(%rsi)
vpxor 352(%rdi), %ymm10, %ymm2
vpandn %ymm13, %ymm4, %ymm0
vpxor %ymm4, %ymm3, %ymm3
vpxor %ymm13, %ymm9, %ymm13
vpxor %ymm7, %ymm0, %ymm9
vpxor 544(%rdi), %ymm11, %ymm7
vmovdqu %ymm3, 416(%rsi)
vmovdqu %ymm9, 384(%rsi)
vpxor %ymm8, %ymm12, %ymm3
vpsrlq $8, %ymm3, %ymm4
vpsllq $56, %ymm3, %ymm3
vmovdqu %ymm13, 448(%rsi)
vpor %ymm3, %ymm4, %ymm13
vpsllq $27, %ymm5, %ymm0
vpsrlq $37, %ymm5, %ymm4
vpor %ymm0, %ymm4, %ymm0
vpsllq $36, %ymm15, %ymm4
vpsrlq $28, %ymm15, %ymm15
vpor %ymm4, %ymm15, %ymm15
vpsrlq $54, %ymm2, %ymm5
vpsllq $10, %ymm2, %ymm9
vpandn %ymm0, %ymm13, %ymm2
vpor %ymm9, %ymm5, %ymm8
vpsrlq $49, %ymm7, %ymm5
vpsllq $15, %ymm7, %ymm9
vpandn %ymm15, %ymm0, %ymm4
vpor %ymm9, %ymm5, %ymm9
vpxor %ymm13, %ymm4, %ymm7
vpandn %ymm8, %ymm15, %ymm4
vpxor %ymm0, %ymm4, %ymm4
vpandn %ymm13, %ymm9, %ymm13
vpxor %ymm9, %ymm2, %ymm0
vpandn %ymm9, %ymm8, %ymm3
vmovdqu %ymm7, 608(%rsi)
vpxor %ymm8, %ymm13, %ymm13
vpxor %ymm15, %ymm3, %ymm15
vpxor 96(%rsi), %ymm0, %ymm3
vpxor 128(%rsi), %ymm7, %ymm7
vmovdqu %ymm0, 576(%rsi)
vpxor 64(%rsi), %ymm13, %ymm2
vpxor 0(%rsi), %ymm4, %ymm5
vmovdqu %ymm13, 544(%rsi)
vpxor 32(%rsi), %ymm15, %ymm13
vmovdqu %ymm15, 512(%rsi)
vmovdqu %ymm4, 480(%rsi)
vpxor 64(%rdi), %ymm11, %ymm15
vpxor 448(%rdi), %ymm1, %ymm11
vpxor 256(%rdi), %ymm12, %ymm12
vpxor 256(%rsi), %ymm3, %ymm1
vpxor 288(%rsi), %ymm7, %ymm4
vpxor 224(%rsi), %ymm2, %ymm3
vpxor 160(%rsi), %ymm5, %ymm0
vpxor 192(%rsi), %ymm13, %ymm13
vpxor 480(%rdi), %ymm14, %ymm14
vpsllq $39, %ymm11, %ymm5
vpsrlq $25, %ymm11, %ymm11
vpor %ymm5, %ymm11, %ymm11
vpsllq $62, %ymm15, %ymm7
vpsrlq $2, %ymm15, %ymm15
vpor %ymm7, %ymm15, %ymm15
vpsrlq $9, %ymm12, %ymm2
vpsllq $55, %ymm12, %ymm12
vpor %ymm12, %ymm2, %ymm12
vpxor 416(%rsi), %ymm1, %ymm8
vpxor 448(%rsi), %ymm4, %ymm5
vpxor 384(%rsi), %ymm3, %ymm2
vpxor 320(%rsi), %ymm0, %ymm4
vpxor 352(%rsi), %ymm13, %ymm13
vpxor %ymm6, %ymm10, %ymm10
vpsrlq $23, %ymm14, %ymm1
vpsllq $41, %ymm14, %ymm14
vpsrlq $62, %ymm10, %ymm7
vpor %ymm14, %ymm1, %ymm14
vpsllq $2, %ymm10, %ymm10
vpandn %ymm11, %ymm12, %ymm6
vpor %ymm10, %ymm7, %ymm10
vpxor %ymm15, %ymm6, %ymm0
vpandn %ymm14, %ymm11, %ymm7
vpandn %ymm12, %ymm15, %ymm1
vpxor %ymm12, %ymm7, %ymm12
vpandn %ymm15, %ymm10, %ymm15
vpandn %ymm10, %ymm14, %ymm3
vpxor %ymm10, %ymm1, %ymm10
vpxor %ymm11, %ymm3, %ymm11
vpxor %ymm14, %ymm15, %ymm15
vpxor %ymm15, %ymm8, %ymm14
vpxor %ymm10, %ymm5, %ymm5
vpxor %ymm11, %ymm2, %ymm7
vpxor %ymm0, %ymm4, %ymm9
vpsrlq $63, %ymm14, %ymm1
vpaddq %ymm14, %ymm14, %ymm8
vpxor %ymm12, %ymm13, %ymm3
vpsrlq $63, %ymm7, %ymm13
vpaddq %ymm7, %ymm7, %ymm2
vpsrlq $63, %ymm5, %ymm6
vpxor %ymm7, %ymm6, %ymm4
vpxor %ymm3, %ymm1, %ymm1
vpxor %ymm9, %ymm13, %ymm13
vpsrlq $63, %ymm3, %ymm7
vpxor %ymm2, %ymm13, %ymm13
vpxor %ymm8, %ymm1, %ymm2
vpaddq %ymm3, %ymm3, %ymm1
vpxor %ymm5, %ymm7, %ymm6
vpxor %ymm1, %ymm6, %ymm7
vpxor 384(%rsi), %ymm2, %ymm1
vpxor 192(%rsi), %ymm13, %ymm6
vpaddq %ymm5, %ymm5, %ymm5
vpxor %ymm5, %ymm4, %ymm5
vpxor 0(%rsi), %ymm7, %ymm8
vpaddq %ymm9, %ymm9, %ymm4
vpsrlq $63, %ymm9, %ymm9
vpxor %ymm14, %ymm9, %ymm14
vpxor 576(%rsi), %ymm5, %ymm3
vpxor %ymm4, %ymm14, %ymm14
vpxor %ymm10, %ymm14, %ymm10
vpsrlq $50, %ymm10, %ymm9
vpsllq $44, %ymm6, %ymm4
vpsrlq $20, %ymm6, %ymm6
vpor %ymm4, %ymm6, %ymm4
vpsllq $43, %ymm1, %ymm6
vpsrlq $21, %ymm1, %ymm1
vpor %ymm6, %ymm1, %ymm6
vpsllq $21, %ymm3, %ymm1
vpsrlq $43, %ymm3, %ymm3
vpor %ymm1, %ymm3, %ymm1
vpsllq $14, %ymm10, %ymm10
vpor %ymm10, %ymm9, %ymm10
vpandn %ymm6, %ymm4, %ymm9
vpxor %ymm8, %ymm9, %ymm9
vpxor 32(%rdx), %ymm9, %ymm9
vmovdqu %ymm9, 0(%rdi)
vpxor 96(%rsi), %ymm5, %ymm3
vpandn %ymm1, %ymm6, %ymm9
vpxor %ymm4, %ymm9, %ymm9
vmovdqu %ymm9, 32(%rdi)
vpandn %ymm10, %ymm1, %ymm9
vpxor %ymm6, %ymm9, %ymm6
vmovdqu %ymm6, 64(%rdi)
vpandn %ymm4, %ymm8, %ymm6
vpandn %ymm8, %ymm10, %ymm4
vpxor 320(%rsi), %ymm7, %ymm9
vpxor %ymm10, %ymm6, %ymm10
vpxor %ymm1, %ymm4, %ymm1
vpxor 288(%rsi), %ymm14, %ymm6
vpxor 512(%rsi), %ymm13, %ymm4
vmovdqu %ymm10, 128(%rdi)
vmovdqu %ymm1, 96(%rdi)
vpxor %ymm11, %ymm2, %ymm10
vpsllq $28, %ymm3, %ymm11
vpsrlq $36, %ymm3, %ymm1
vpor %ymm11, %ymm1, %ymm11
vpsllq $61, %ymm10, %ymm8
vpsrlq $3, %ymm10, %ymm3
vpor %ymm8, %ymm3, %ymm10
vpsllq $3, %ymm9, %ymm8
vpsrlq $61, %ymm9, %ymm3
vpor %ymm8, %ymm3, %ymm9
vpsrlq $19, %ymm4, %ymm3
vpsllq $45, %ymm4, %ymm4
vpor %ymm4, %ymm3, %ymm3
vpsllq $20, %ymm6, %ymm4
vpsrlq $44, %ymm6, %ymm8
vpor %ymm4, %ymm8, %ymm8
vpxor 224(%rsi), %ymm2, %ymm1
vpandn %ymm10, %ymm3, %ymm4
vpandn %ymm9, %ymm8, %ymm6
vpxor %ymm11, %ymm6, %ymm6
vmovdqu %ymm6, 160(%rdi)
vpandn %ymm3, %ymm9, %ymm6
vpxor %ymm9, %ymm4, %ymm4
vmovdqu %ymm4, 224(%rdi)
vpxor %ymm8, %ymm6, %ymm6
vpandn %ymm8, %ymm11, %ymm4
vpandn %ymm11, %ymm10, %ymm11
vpxor 416(%rsi), %ymm5, %ymm9
vpxor %ymm3, %ymm11, %ymm11
vpxor %ymm10, %ymm4, %ymm10
vmovdqu %ymm6, 192(%rdi)
vpxor 608(%rsi), %ymm14, %ymm4
vpxor 32(%rsi), %ymm13, %ymm6
vmovdqu %ymm11, 256(%rdi)
vpxor %ymm0, %ymm7, %ymm11
vmovdqu %ymm10, 288(%rdi)
vpsrlq $46, %ymm11, %ymm10
vpsllq $18, %ymm11, %ymm11
vpor %ymm11, %ymm10, %ymm10
vpsllq $6, %ymm1, %ymm11
vpsrlq $58, %ymm1, %ymm0
vpor %ymm11, %ymm0, %ymm11
vpsrlq $39, %ymm9, %ymm3
vpsllq $25, %ymm9, %ymm9
vpor %ymm9, %ymm3, %ymm0
vpsrlq $63, %ymm6, %ymm1
vpaddq %ymm6, %ymm6, %ymm8
vpsllq $8, %ymm4, %ymm9
vpor %ymm8, %ymm1, %ymm6
vpsrlq $56, %ymm4, %ymm1
vpandn %ymm0, %ymm11, %ymm8
vpor %ymm9, %ymm1, %ymm1
vpxor 128(%rsi), %ymm14, %ymm4
vpxor 160(%rsi), %ymm7, %ymm3
vpxor %ymm6, %ymm8, %ymm9
vmovdqu %ymm9, 320(%rdi)
vpandn %ymm6, %ymm10, %ymm9
vpandn %ymm1, %ymm0, %ymm8
vpxor %ymm11, %ymm8, %ymm8
vpandn %ymm11, %ymm6, %ymm11
vmovdqu %ymm8, 352(%rdi)
vpxor 352(%rsi), %ymm13, %ymm8
vpandn %ymm10, %ymm1, %ymm6
vpxor %ymm10, %ymm11, %ymm10
vpxor %ymm1, %ymm9, %ymm11
vpxor %ymm0, %ymm6, %ymm0
vpxor 544(%rsi), %ymm2, %ymm9
vmovdqu %ymm10, 448(%rdi)
vmovdqu %ymm11, 416(%rdi)
vmovdqu %ymm0, 384(%rdi)
vpxor %ymm15, %ymm5, %ymm10
vpsrlq $8, %ymm10, %ymm11
vpsllq $56, %ymm10, %ymm10
vpor %ymm10, %ymm11, %ymm11
vpsllq $27, %ymm4, %ymm10
vpsrlq $37, %ymm4, %ymm15
vpor %ymm10, %ymm15, %ymm15
vpsrlq $28, %ymm3, %ymm10
vpsllq $36, %ymm3, %ymm3
vpor %ymm3, %ymm10, %ymm10
vpsrlq $54, %ymm8, %ymm4
vpsllq $10, %ymm8, %ymm8
vpandn %ymm15, %ymm11, %ymm6
vpor %ymm8, %ymm4, %ymm4
vpsrlq $49, %ymm9, %ymm1
vpsllq $15, %ymm9, %ymm3
vpandn %ymm10, %ymm15, %ymm8
vpor %ymm3, %ymm1, %ymm3
vpxor %ymm11, %ymm8, %ymm0
vpandn %ymm4, %ymm10, %ymm1
vpxor %ymm15, %ymm1, %ymm15
vpandn %ymm11, %ymm3, %ymm11
vpxor %ymm3, %ymm6, %ymm8
vpandn %ymm3, %ymm4, %ymm9
vmovdqu %ymm0, 608(%rdi)
vpxor %ymm10, %ymm9, %ymm10
vpxor %ymm4, %ymm11, %ymm11
vpxor 0(%rdi), %ymm15, %ymm4
vpxor 128(%rdi), %ymm0, %ymm3
vmovdqu %ymm15, 480(%rdi)
vpxor 32(%rdi), %ymm10, %ymm15
vpxor 96(%rdi), %ymm8, %ymm9
vmovdqu %ymm8, 576(%rdi)
vpxor 64(%rdi), %ymm11, %ymm8
vmovdqu %ymm11, 544(%rdi)
vmovdqu %ymm10, 512(%rdi)
vpxor 256(%rsi), %ymm5, %ymm11
vpxor 64(%rsi), %ymm2, %ymm10
vpxor 448(%rsi), %ymm14, %ymm14
vpxor 160(%rdi), %ymm4, %ymm2
vpxor 288(%rdi), %ymm3, %ymm4
vpxor 256(%rdi), %ymm9, %ymm9
vpxor 192(%rdi), %ymm15, %ymm15
vpxor 224(%rdi), %ymm8, %ymm8
vpxor 480(%rsi), %ymm7, %ymm6
vpsllq $55, %ymm11, %ymm5
vpsrlq $9, %ymm11, %ymm11
vpor %ymm5, %ymm11, %ymm11
vpsrlq $2, %ymm10, %ymm0
vpsllq $62, %ymm10, %ymm10
vpor %ymm10, %ymm0, %ymm10
vpsrlq $25, %ymm14, %ymm5
vpsllq $39, %ymm14, %ymm14
vpor %ymm14, %ymm5, %ymm14
vpxor 448(%rdi), %ymm4, %ymm3
vpxor 320(%rdi), %ymm2, %ymm0
vpxor 352(%rdi), %ymm15, %ymm15
vpxor 416(%rdi), %ymm9, %ymm2
vpxor %ymm12, %ymm13, %ymm13
vpxor 384(%rdi), %ymm8, %ymm12
vpsllq $41, %ymm6, %ymm4
vpsrlq $62, %ymm13, %ymm9
vpandn %ymm14, %ymm11, %ymm5
vpsrlq $23, %ymm6, %ymm1
vpsllq $2, %ymm13, %ymm13
vpxor %ymm10, %ymm5, %ymm5
vpandn %ymm11, %ymm10, %ymm6
vpor %ymm4, %ymm1, %ymm4
vpor %ymm13, %ymm9, %ymm13
vpandn %ymm10, %ymm13, %ymm10
vpxor %ymm13, %ymm6, %ymm9
vpandn %ymm13, %ymm4, %ymm13
vpandn %ymm4, %ymm14, %ymm7
vpxor %ymm11, %ymm7, %ymm6
vpxor %ymm14, %ymm13, %ymm7
vpxor %ymm4, %ymm10, %ymm8
vpxor %ymm9, %ymm3, %ymm4
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm6, %ymm15, %ymm1
vpxor %ymm8, %ymm2, %ymm3
vpxor %ymm7, %ymm12, %ymm2
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kC_30_7
.p2align 4
kC_30_7:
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
vpsrlq $63, %ymm2, %ymm14
vpsrlq $63, %ymm3, %ymm11
vpaddq %ymm2, %ymm2, %ymm10
vpaddq %ymm3, %ymm3, %ymm12
vpxor %ymm0, %ymm14, %ymm14
vpxor %ymm1, %ymm11, %ymm13
vpsrlq $63, %ymm1, %ymm15
vpxor %ymm10, %ymm14, %ymm11
vpxor %ymm12, %ymm13, %ymm13
vpxor %ymm4, %ymm15, %ymm15
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm14, %ymm15, %ymm10
vpxor 192(%rdi), %ymm11, %ymm14
vpxor 384(%rdi), %ymm13, %ymm12
vpsrlq $63, %ymm4, %ymm15
vpxor %ymm2, %ymm15, %ymm15
vpaddq %ymm4, %ymm4, %ymm4
vpxor 0(%rdi), %ymm10, %ymm1
vpxor %ymm4, %ymm15, %ymm15
vpsrlq $63, %ymm0, %ymm2
vpxor %ymm3, %ymm2, %ymm2
vpaddq %ymm0, %ymm0, %ymm4
vpxor 576(%rdi), %ymm15, %ymm0
vpxor %ymm4, %ymm2, %ymm4
vpxor %ymm9, %ymm4, %ymm2
vpsllq $14, %ymm2, %ymm3
vpsllq $44, %ymm14, %ymm9
vpsrlq $20, %ymm14, %ymm14
vpor %ymm9, %ymm14, %ymm14
vpsllq $43, %ymm12, %ymm9
vpsrlq $21, %ymm12, %ymm12
vpor %ymm9, %ymm12, %ymm12
vpsllq $21, %ymm0, %ymm9
vpsrlq $43, %ymm0, %ymm0
vpor %ymm9, %ymm0, %ymm9
vpsrlq $50, %ymm2, %ymm2
vpor %ymm3, %ymm2, %ymm0
vpandn %ymm12, %ymm14, %ymm2
vpxor %ymm1, %ymm2, %ymm2
vpxor (%rdx), %ymm2, %ymm3
vmovdqu %ymm3, 0(%rsi)
vpxor %ymm7, %ymm13, %ymm3
vpxor 96(%rdi), %ymm15, %ymm2
vpandn %ymm9, %ymm12, %ymm7
vpxor %ymm14, %ymm7, %ymm7
vmovdqu %ymm7, 32(%rsi)
vpandn %ymm0, %ymm9, %ymm7
vpxor %ymm12, %ymm7, %ymm12
vmovdqu %ymm12, 64(%rsi)
vpandn %ymm14, %ymm1, %ymm14
vpandn %ymm1, %ymm0, %ymm12
vpxor 512(%rdi), %ymm11, %ymm7
vpxor %ymm9, %ymm12, %ymm12
vpxor %ymm0, %ymm14, %ymm14
vpxor 288(%rdi), %ymm4, %ymm0
vpxor 320(%rdi), %ymm10, %ymm1
vmovdqu %ymm12, 96(%rsi)
vpsllq $61, %ymm3, %ymm12
vmovdqu %ymm14, 128(%rsi)
vpsrlq $3, %ymm3, %ymm14
vpor %ymm12, %ymm14, %ymm14
vpsllq $28, %ymm2, %ymm12
vpsrlq $36, %ymm2, %ymm3
vpor %ymm12, %ymm3, %ymm12
vpandn %ymm12, %ymm14, %ymm2
vpsllq $45, %ymm7, %ymm9
vpsllq $20, %ymm0, %ymm3
vpsrlq $44, %ymm0, %ymm0
vpor %ymm3, %ymm0, %ymm3
vpsllq $3, %ymm1, %ymm0
vpsrlq $61, %ymm1, %ymm1
vpor %ymm0, %ymm1, %ymm0
vpsrlq $19, %ymm7, %ymm1
vpor %ymm9, %ymm1, %ymm9
vpxor 32(%rdi), %ymm11, %ymm7
vpandn %ymm0, %ymm3, %ymm1
vpxor %ymm12, %ymm1, %ymm1
vmovdqu %ymm1, 160(%rsi)
vpandn %ymm9, %ymm0, %ymm1
vpxor %ymm3, %ymm1, %ymm1
vpandn %ymm3, %ymm12, %ymm12
vmovdqu %ymm1, 192(%rsi)
vpxor %ymm9, %ymm2, %ymm3
vpandn %ymm14, %ymm9, %ymm9
vpxor %ymm14, %ymm12, %ymm12
vpxor 608(%rdi), %ymm4, %ymm14
vpxor %ymm0, %ymm9, %ymm9
vmovdqu %ymm3, 256(%rsi)
vpxor 224(%rdi), %ymm13, %ymm2
vpxor 416(%rdi), %ymm15, %ymm0
vpxor %ymm5, %ymm10, %ymm3
vmovdqu %ymm9, 224(%rsi)
vpsllq $18, %ymm3, %ymm5
vpsrlq $46, %ymm3, %ymm3
vmovdqu %ymm12, 288(%rsi)
vpor %ymm5, %ymm3, %ymm12
vpaddq %ymm7, %ymm7, %ymm3
vpsrlq $63, %ymm7, %ymm9
vpor %ymm3, %ymm9, %ymm1
vpandn %ymm1, %ymm12, %ymm3
vpsllq $8, %ymm14, %ymm9
vpsrlq $56, %ymm14, %ymm14
vpor %ymm9, %ymm14, %ymm14
vpsllq $6, %ymm2, %ymm7
vpxor 128(%rdi), %ymm4, %ymm5
vpsrlq $58, %ymm2, %ymm9
vpor %ymm7, %ymm9, %ymm2
vpxor %ymm14, %ymm3, %ymm9
vpsllq $25, %ymm0, %ymm3
vpsrlq $39, %ymm0, %ymm7
vpor %ymm3, %ymm7, %ymm0
vpxor 544(%rdi), %ymm13, %ymm7
vmovdqu %ymm9, 416(%rsi)
vpxor 352(%rdi), %ymm11, %ymm3
vpandn %ymm0, %ymm2, %ymm9
vpxor %ymm1, %ymm9, %ymm9
vmovdqu %ymm9, 320(%rsi)
vpandn %ymm14, %ymm0, %ymm9
vpxor %ymm2, %ymm9, %ymm9
vpandn %ymm2, %ymm1, %ymm1
vmovdqu %ymm9, 352(%rsi)
vpxor %ymm8, %ymm15, %ymm8
vpxor 160(%rdi), %ymm10, %ymm2
vpandn %ymm12, %ymm14, %ymm14
vpxor %ymm12, %ymm1, %ymm12
vpxor %ymm0, %ymm14, %ymm14
vpsllq $56, %ymm8, %ymm1
vpsrlq $8, %ymm8, %ymm8
vmovdqu %ymm12, 448(%rsi)
vpor %ymm1, %ymm8, %ymm12
vpsllq $27, %ymm5, %ymm9
vpsrlq $37, %ymm5, %ymm5
vmovdqu %ymm14, 384(%rsi)
vpor %ymm9, %ymm5, %ymm14
vpsllq $15, %ymm7, %ymm0
vpsrlq $49, %ymm7, %ymm7
vpor %ymm0, %ymm7, %ymm7
vpsllq $10, %ymm3, %ymm9
vpsrlq $54, %ymm3, %ymm1
vpandn %ymm14, %ymm12, %ymm0
vpor %ymm9, %ymm1, %ymm1
vpxor %ymm7, %ymm0, %ymm3
vpandn %ymm12, %ymm7, %ymm9
vpandn %ymm7, %ymm1, %ymm8
vpxor %ymm1, %ymm9, %ymm5
vmovdqu %ymm3, 576(%rsi)
vmovdqu %ymm5, 544(%rsi)
vpsllq $36, %ymm2, %ymm0
vpsrlq $28, %ymm2, %ymm7
vpor %ymm0, %ymm7, %ymm7
vpxor 64(%rsi), %ymm5, %ymm9
vpxor 96(%rsi), %ymm3, %ymm2
vpandn %ymm1, %ymm7, %ymm5
vpxor %ymm7, %ymm8, %ymm1
vpandn %ymm7, %ymm14, %ymm7
vpxor 64(%rdi), %ymm13, %ymm13
vpxor %ymm14, %ymm5, %ymm14
vpxor %ymm12, %ymm7, %ymm12
vpxor 32(%rsi), %ymm1, %ymm0
vmovdqu %ymm1, 512(%rsi)
vpxor 0(%rsi), %ymm14, %ymm3
vpxor 128(%rsi), %ymm12, %ymm7
vmovdqu %ymm12, 608(%rsi)
vmovdqu %ymm14, 480(%rsi)
vpxor 480(%rdi), %ymm10, %ymm14
vpxor 256(%rdi), %ymm15, %ymm12
vpxor %ymm6, %ymm11, %ymm15
vpxor 448(%rdi), %ymm4, %ymm11
vpsllq $2, %ymm15, %ymm10
vpsrlq $62, %ymm15, %ymm15
vpor %ymm10, %ymm15, %ymm10
vpxor 224(%rsi), %ymm9, %ymm15
vpxor 256(%rsi), %ymm2, %ymm8
vpsllq $62, %ymm13, %ymm9
vpsrlq $2, %ymm13, %ymm13
vpxor 192(%rsi), %ymm0, %ymm2
vpor %ymm9, %ymm13, %ymm13
vpxor 160(%rsi), %ymm3, %ymm3
vpxor 288(%rsi), %ymm7, %ymm5
vpsllq $41, %ymm14, %ymm9
vpsrlq $23, %ymm14, %ymm14
vpsllq $55, %ymm12, %ymm7
vpor %ymm9, %ymm14, %ymm14
vpsrlq $9, %ymm12, %ymm12
vpsllq $39, %ymm11, %ymm9
vpor %ymm7, %ymm12, %ymm12
vpsrlq $25, %ymm11, %ymm11
vpandn %ymm10, %ymm14, %ymm6
vpor %ymm9, %ymm11, %ymm11
vpxor 384(%rsi), %ymm15, %ymm15
vpxor 416(%rsi), %ymm8, %ymm9
vpandn %ymm11, %ymm12, %ymm4
vpandn %ymm14, %ymm11, %ymm8
vpxor %ymm13, %ymm4, %ymm7
vpxor %ymm12, %ymm8, %ymm0
vpxor 352(%rsi), %ymm2, %ymm4
vpxor 320(%rsi), %ymm3, %ymm2
vpxor %ymm11, %ymm6, %ymm11
vpxor 448(%rsi), %ymm5, %ymm1
vpandn %ymm13, %ymm10, %ymm5
vpxor %ymm14, %ymm5, %ymm14
vpandn %ymm12, %ymm13, %ymm12
vpxor %ymm10, %ymm12, %ymm10
vpxor %ymm11, %ymm15, %ymm12
vpxor %ymm14, %ymm9, %ymm15
vpsrlq $63, %ymm12, %ymm13
vpsrlq $63, %ymm15, %ymm5
vpaddq %ymm12, %ymm12, %ymm9
vpaddq %ymm15, %ymm15, %ymm3
vpxor %ymm0, %ymm4, %ymm4
vpxor %ymm7, %ymm2, %ymm6
vpxor %ymm4, %ymm5, %ymm5
vpxor %ymm10, %ymm1, %ymm8
vpsrlq $63, %ymm4, %ymm1
vpxor %ymm3, %ymm5, %ymm5
vpxor %ymm6, %ymm13, %ymm13
vpxor %ymm8, %ymm1, %ymm1
vpaddq %ymm4, %ymm4, %ymm4
vpxor %ymm9, %ymm13, %ymm13
vpxor %ymm4, %ymm1, %ymm3
vpxor 384(%rsi), %ymm5, %ymm9
vpsrlq $63, %ymm8, %ymm1
vpxor %ymm12, %ymm1, %ymm12
vpaddq %ymm8, %ymm8, %ymm1
vpxor 192(%rsi), %ymm13, %ymm8
vpxor 0(%rsi), %ymm3, %ymm4
vpxor %ymm1, %ymm12, %ymm12
vpsrlq $63, %ymm6, %ymm2
vpxor %ymm15, %ymm2, %ymm15
vpaddq %ymm6, %ymm6, %ymm6
vpxor 576(%rsi), %ymm12, %ymm1
vpxor %ymm6, %ymm15, %ymm15
vpxor %ymm10, %ymm15, %ymm10
vpsllq $14, %ymm10, %ymm6
vpsllq $44, %ymm8, %ymm2
vpsrlq $20, %ymm8, %ymm8
vpor %ymm2, %ymm8, %ymm2
vpsllq $43, %ymm9, %ymm8
vpsrlq $21, %ymm9, %ymm9
vpor %ymm8, %ymm9, %ymm9
vpsllq $21, %ymm1, %ymm8
vpsrlq $43, %ymm1, %ymm1
vpor %ymm8, %ymm1, %ymm1
vpsrlq $50, %ymm10, %ymm10
vpor %ymm6, %ymm10, %ymm10
vpandn %ymm9, %ymm2, %ymm8
vpxor %ymm4, %ymm8, %ymm8
vpxor 32(%rdx), %ymm8, %ymm6
vmovdqu %ymm6, 0(%rdi)
vpxor %ymm11, %ymm5, %ymm11
vpxor 96(%rsi), %ymm12, %ymm6
vpandn %ymm1, %ymm9, %ymm8
vpxor %ymm2, %ymm8, %ymm8
vmovdqu %ymm8, 32(%rdi)
vpandn %ymm10, %ymm1, %ymm8
vpxor %ymm9, %ymm8, %ymm9
vmovdqu %ymm9, 64(%rdi)
vpandn %ymm2, %ymm4, %ymm8
vpandn %ymm4, %ymm10, %ymm9
vpxor 288(%rsi), %ymm15, %ymm4
vpxor %ymm1, %ymm9, %ymm1
vpxor %ymm10, %ymm8, %ymm10
vpxor 320(%rsi), %ymm3, %ymm9
vpxor 512(%rsi), %ymm13, %ymm8
vmovdqu %ymm1, 96(%rdi)
vpsllq $61, %ymm11, %ymm2
vmovdqu %ymm10, 128(%rdi)
vpsrlq $3, %ymm11, %ymm10
vpor %ymm2, %ymm10, %ymm10
vpsllq $28, %ymm6, %ymm11
vpsrlq $36, %ymm6, %ymm2
vpor %ymm11, %ymm2, %ymm11
vpandn %ymm11, %ymm10, %ymm2
vpsllq $20, %ymm4, %ymm1
vpsrlq $44, %ymm4, %ymm4
vpor %ymm1, %ymm4, %ymm1
vpsllq $3, %ymm9, %ymm6
vpsrlq $61, %ymm9, %ymm9
vpor %ymm6, %ymm9, %ymm9
vpsllq $45, %ymm8, %ymm4
vpsrlq $19, %ymm8, %ymm6
vpor %ymm4, %ymm6, %ymm4
vpxor 32(%rsi), %ymm13, %ymm8
vpandn %ymm9, %ymm1, %ymm6
vpxor %ymm11, %ymm6, %ymm6
vmovdqu %ymm6, 160(%rdi)
vpandn %ymm4, %ymm9, %ymm6
vpxor %ymm1, %ymm6, %ymm6
vpandn %ymm1, %ymm11, %ymm11
vmovdqu %ymm6, 192(%rdi)
vpxor %ymm4, %ymm2, %ymm2
vpandn %ymm10, %ymm4, %ymm1
vpxor %ymm10, %ymm11, %ymm11
vpxor 224(%rsi), %ymm5, %ymm10
vpxor %ymm9, %ymm1, %ymm1
vmovdqu %ymm2, 256(%rdi)
vpxor 416(%rsi), %ymm12, %ymm4
vpxor 608(%rsi), %ymm15, %ymm2
vpxor %ymm7, %ymm3, %ymm6
vmovdqu %ymm1, 224(%rdi)
vpsllq $18, %ymm6, %ymm9
vpsrlq $46, %ymm6, %ymm6
vmovdqu %ymm11, 288(%rdi)
vpor %ymm9, %ymm6, %ymm11
vpaddq %ymm8, %ymm8, %ymm1
vpsrlq $63, %ymm8, %ymm6
vpor %ymm1, %ymm6, %ymm9
vpandn %ymm9, %ymm11, %ymm8
vpsllq $6, %ymm10, %ymm7
vpxor 128(%rsi), %ymm15, %ymm6
vpsrlq $58, %ymm10, %ymm1
vpor %ymm7, %ymm1, %ymm10
vpsllq $25, %ymm4, %ymm1
vpsrlq $39, %ymm4, %ymm4
vpor %ymm1, %ymm4, %ymm4
vpxor 160(%rsi), %ymm3, %ymm1
vpsllq $8, %ymm2, %ymm7
vpsrlq $56, %ymm2, %ymm2
vpor %ymm7, %ymm2, %ymm2
vpandn %ymm4, %ymm10, %ymm7
vpxor %ymm9, %ymm7, %ymm7
vmovdqu %ymm7, 320(%rdi)
vpandn %ymm2, %ymm4, %ymm7
vpxor %ymm10, %ymm7, %ymm7
vpandn %ymm10, %ymm9, %ymm10
vmovdqu %ymm7, 352(%rdi)
vpxor %ymm14, %ymm12, %ymm14
vpxor 352(%rsi), %ymm13, %ymm7
vpandn %ymm11, %ymm2, %ymm9
vpxor %ymm2, %ymm8, %ymm2
vpxor %ymm4, %ymm9, %ymm4
vpxor 544(%rsi), %ymm5, %ymm9
vpxor %ymm11, %ymm10, %ymm10
vmovdqu %ymm2, 416(%rdi)
vpsllq $27, %ymm6, %ymm11
vpsrlq $37, %ymm6, %ymm8
vmovdqu %ymm4, 384(%rdi)
vpsllq $56, %ymm14, %ymm2
vpor %ymm11, %ymm8, %ymm11
vpsrlq $8, %ymm14, %ymm14
vpsllq $36, %ymm1, %ymm6
vmovdqu %ymm10, 448(%rdi)
vpor %ymm2, %ymm14, %ymm14
vpsrlq $28, %ymm1, %ymm10
vpor %ymm6, %ymm10, %ymm10
vpandn %ymm11, %ymm14, %ymm2
vpandn %ymm10, %ymm11, %ymm1
vpxor %ymm14, %ymm1, %ymm1
vpsllq $10, %ymm7, %ymm6
vpsrlq $54, %ymm7, %ymm4
vpxor 128(%rdi), %ymm1, %ymm7
vmovdqu %ymm1, 608(%rdi)
vpor %ymm6, %ymm4, %ymm6
vpsllq $15, %ymm9, %ymm4
vpsrlq $49, %ymm9, %ymm9
vpor %ymm4, %ymm9, %ymm9
vpandn %ymm6, %ymm10, %ymm4
vpxor 64(%rsi), %ymm5, %ymm5
vpxor %ymm11, %ymm4, %ymm11
vpandn %ymm14, %ymm9, %ymm14
vpxor %ymm9, %ymm2, %ymm8
vpandn %ymm9, %ymm6, %ymm2
vpxor %ymm10, %ymm2, %ymm4
vpxor %ymm6, %ymm14, %ymm10
vpxor 0(%rdi), %ymm11, %ymm14
vpxor 96(%rdi), %ymm8, %ymm1
vmovdqu %ymm11, 480(%rdi)
vpxor 32(%rdi), %ymm4, %ymm11
vpxor 64(%rdi), %ymm10, %ymm6
vmovdqu %ymm4, 512(%rdi)
vpxor 256(%rsi), %ymm12, %ymm12
vmovdqu %ymm10, 544(%rdi)
vpxor 448(%rsi), %ymm15, %ymm10
vmovdqu %ymm8, 576(%rdi)
vpxor 480(%rsi), %ymm3, %ymm15
vpxor %ymm0, %ymm13, %ymm13
vpxor 288(%rdi), %ymm7, %ymm7
vpsllq $2, %ymm13, %ymm4
vpsrlq $62, %ymm13, %ymm13
vpor %ymm4, %ymm13, %ymm13
vpsllq $62, %ymm5, %ymm2
vpsrlq $2, %ymm5, %ymm0
vpor %ymm2, %ymm0, %ymm9
vpxor 160(%rdi), %ymm14, %ymm14
vpxor 256(%rdi), %ymm1, %ymm8
vpxor 192(%rdi), %ymm11, %ymm11
vpxor 224(%rdi), %ymm6, %ymm4
vpsllq $55, %ymm12, %ymm2
vpsrlq $9, %ymm12, %ymm12
vpsllq $39, %ymm10, %ymm3
vpor %ymm2, %ymm12, %ymm12
vpsrlq $25, %ymm10, %ymm10
vpxor 448(%rdi), %ymm7, %ymm0
vpsllq $41, %ymm15, %ymm5
vpor %ymm3, %ymm10, %ymm10
vpsrlq $23, %ymm15, %ymm15
vpor %ymm5, %ymm15, %ymm15
vpandn %ymm10, %ymm12, %ymm2
vpandn %ymm15, %ymm10, %ymm6
vpxor %ymm9, %ymm2, %ymm5
vpandn %ymm13, %ymm15, %ymm7
vpxor %ymm12, %ymm6, %ymm6
vpxor 320(%rdi), %ymm14, %ymm14
vpxor 416(%rdi), %ymm8, %ymm2
vpxor %ymm10, %ymm7, %ymm7
vpxor 352(%rdi), %ymm11, %ymm10
vpxor 384(%rdi), %ymm4, %ymm11
vpandn %ymm12, %ymm9, %ymm12
vpandn %ymm9, %ymm13, %ymm9
vpxor %ymm15, %ymm9, %ymm8
vpxor %ymm13, %ymm12, %ymm9
vpxor %ymm9, %ymm0, %ymm4
vpxor %ymm5, %ymm14, %ymm0
vpxor %ymm8, %ymm2, %ymm3
vpxor %ymm6, %ymm10, %ymm1
vpxor %ymm7, %ymm11, %ymm2
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kC_12_1
.p2align 4
kC_12_1:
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
vpsrlq $63, %ymm2, %ymm10
vpsrlq $63, %ymm3, %ymm14
vpaddq %ymm2, %ymm2, %ymm12
vpaddq %ymm3, %ymm3, %ymm11
vpxor %ymm0, %ymm10, %ymm13
vpxor %ymm1, %ymm14, %ymm10
vpsrlq $63, %ymm1, %ymm14
vpxor %ymm12, %ymm13, %ymm13
vpxor %ymm11, %ymm10, %ymm15
vpxor %ymm4, %ymm14, %ymm12
vpaddq %ymm1, %ymm1, %ymm11
vpxor %ymm11, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm10
vpaddq %ymm4, %ymm4, %ymm11
vpsrlq $63, %ymm0, %ymm14
vpxor %ymm2, %ymm10, %ymm10
vpxor %ymm3, %ymm14, %ymm14
vpaddq %ymm0, %ymm0, %ymm2
vpxor 192(%rdi), %ymm13, %ymm3
vpxor %ymm11, %ymm10, %ymm11
vpxor %ymm2, %ymm14, %ymm10
vpxor 384(%rdi), %ymm15, %ymm14
vpxor 0(%rdi), %ymm12, %ymm1
vpxor %ymm9, %ymm10, %ymm2
vpxor 576(%rdi), %ymm11, %ymm4
vpsllq $44, %ymm3, %ymm0
vpsrlq $20, %ymm3, %ymm3
vpor %ymm0, %ymm3, %ymm3
vpsllq $43, %ymm14, %ymm0
vpsrlq $21, %ymm14, %ymm14
vpor %ymm0, %ymm14, %ymm14
vpsllq $21, %ymm4, %ymm0
vpsrlq $43, %ymm4, %ymm4
vpor %ymm0, %ymm4, %ymm4
vpsllq $14, %ymm2, %ymm9
vpsrlq $50, %ymm2, %ymm2
vpor %ymm9, %ymm2, %ymm9
vpandn %ymm14, %ymm3, %ymm0
vpxor %ymm1, %ymm0, %ymm0
vpxor (%rdx), %ymm0, %ymm0
vmovdqu %ymm0, 0(%rsi)
vpandn %ymm9, %ymm4, %ymm0
vpandn %ymm4, %ymm14, %ymm2
vpxor %ymm14, %ymm0, %ymm14
vpxor %ymm3, %ymm2, %ymm0
vmovdqu %ymm14, 64(%rsi)
vpandn %ymm3, %ymm1, %ymm14
vpandn %ymm1, %ymm9, %ymm3
vpxor 96(%rdi), %ymm11, %ymm1
vpxor %ymm4, %ymm3, %ymm4
vmovdqu %ymm0, 32(%rsi)
vpxor %ymm9, %ymm14, %ymm14
vpxor 288(%rdi), %ymm10, %ymm0
vmovdqu %ymm4, 96(%rsi)
vpxor 320(%rdi), %ymm12, %ymm2
vpsllq $28, %ymm1, %ymm9
vpsrlq $36, %ymm1, %ymm1
vpor %ymm9, %ymm1, %ymm3
vmovdqu %ymm14, 128(%rsi)
vpxor %ymm7, %ymm15, %ymm14
vpxor 512(%rdi), %ymm13, %ymm1
vpsllq $20, %ymm0, %ymm4
vpsrlq $44, %ymm0, %ymm9
vpsllq $61, %ymm14, %ymm7
vpor %ymm4, %ymm9, %ymm4
vpsrlq $3, %ymm14, %ymm14
vpsllq $45, %ymm1, %ymm9
vpor %ymm7, %ymm14, %ymm14
vpsrlq $19, %ymm1, %ymm1
vpsllq $3, %ymm2, %ymm7
vpor %ymm9, %ymm1, %ymm1
vpsrlq $61, %ymm2, %ymm9
vpor %ymm7, %ymm9, %ymm9
vpandn %ymm14, %ymm1, %ymm0
vpandn %ymm3, %ymm14, %ymm2
vpandn %ymm9, %ymm4, %ymm7
vpxor %ymm3, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rsi)
vpandn %ymm1, %ymm9, %ymm7
vpxor %ymm9, %ymm0, %ymm9
vpxor %ymm1, %ymm2, %ymm1
vpandn %ymm4, %ymm3, %ymm3
vpxor %ymm4, %ymm7, %ymm4
vmovdqu %ymm9, 224(%rsi)
vpxor %ymm14, %ymm3, %ymm14
vpxor 32(%rdi), %ymm13, %ymm3
vmovdqu %ymm1, 256(%rsi)
vpaddq %ymm3, %ymm3, %ymm9
vmovdqu %ymm4, 192(%rsi)
vpxor 224(%rdi), %ymm15, %ymm1
vpsrlq $63, %ymm3, %ymm0
vpxor 416(%rdi), %ymm11, %ymm4
vpor %ymm9, %ymm0, %ymm3
vmovdqu %ymm14, 288(%rsi)
vpxor 608(%rdi), %ymm10, %ymm14
vpxor %ymm5, %ymm12, %ymm2
vpsllq $6, %ymm1, %ymm0
vpsrlq $58, %ymm1, %ymm1
vpor %ymm0, %ymm1, %ymm5
vpsllq $8, %ymm14, %ymm1
vpsrlq $56, %ymm14, %ymm14
vpor %ymm1, %ymm14, %ymm14
vpsllq $18, %ymm2, %ymm7
vpsrlq $46, %ymm2, %ymm0
vpor %ymm7, %ymm0, %ymm0
vpsllq $25, %ymm4, %ymm7
vpsrlq $39, %ymm4, %ymm1
vpor %ymm7, %ymm1, %ymm7
vpandn %ymm0, %ymm14, %ymm9
vpandn %ymm3, %ymm0, %ymm4
vpxor %ymm7, %ymm9, %ymm2
vpxor %ymm14, %ymm4, %ymm9
vpandn %ymm14, %ymm7, %ymm14
vpandn %ymm7, %ymm5, %ymm7
vmovdqu %ymm2, 384(%rsi)
vpxor %ymm3, %ymm7, %ymm7
vpxor %ymm5, %ymm14, %ymm14
vpandn %ymm5, %ymm3, %ymm4
vmovdqu %ymm9, 416(%rsi)
vpxor %ymm0, %ymm4, %ymm5
vmovdqu %ymm7, 320(%rsi)
vpxor 128(%rdi), %ymm10, %ymm3
vmovdqu %ymm14, 352(%rsi)
vpxor 352(%rdi), %ymm13, %ymm14
vpxor 160(%rdi), %ymm12, %ymm7
vpsllq $27, %ymm3, %ymm0
vpsrlq $37, %ymm3, %ymm3
vmovdqu %ymm5, 448(%rsi)
vpxor 544(%rdi), %ymm15, %ymm2
vpor %ymm0, %ymm3, %ymm1
vpxor %ymm8, %ymm11, %ymm4
vpsllq $36, %ymm7, %ymm8
vpsrlq $28, %ymm7, %ymm5
vpor %ymm8, %ymm5, %ymm7
vpsllq $15, %ymm2, %ymm0
vpsrlq $49, %ymm2, %ymm9
vpor %ymm0, %ymm9, %ymm8
vpsllq $56, %ymm4, %ymm2
vpsrlq $8, %ymm4, %ymm9
vpor %ymm2, %ymm9, %ymm3
vpsllq $10, %ymm14, %ymm0
vpsrlq $54, %ymm14, %ymm14
vpor %ymm0, %ymm14, %ymm14
vpandn %ymm3, %ymm8, %ymm2
vpandn %ymm1, %ymm3, %ymm5
vpxor %ymm14, %ymm2, %ymm4
vpxor %ymm8, %ymm5, %ymm9
vpandn %ymm8, %ymm14, %ymm0
vpandn %ymm14, %ymm7, %ymm14
vpxor %ymm1, %ymm14, %ymm14
vpxor %ymm7, %ymm0, %ymm0
vpandn %ymm7, %ymm1, %ymm1
vmovdqu %ymm9, 576(%rsi)
vpxor %ymm3, %ymm1, %ymm5
vmovdqu %ymm0, 512(%rsi)
vmovdqu %ymm4, 544(%rsi)
vmovdqu %ymm14, 480(%rsi)
vpxor 64(%rsi), %ymm4, %ymm3
vpxor 96(%rsi), %ymm9, %ymm8
vpxor 0(%rsi), %ymm14, %ymm14
vpxor 32(%rsi), %ymm0, %ymm1
vmovdqu %ymm5, 608(%rsi)
vpxor 64(%rdi), %ymm15, %ymm15
vpxor 128(%rsi), %ymm5, %ymm0
vpxor 224(%rsi), %ymm3, %ymm9
vpxor 256(%rsi), %ymm8, %ymm3
vpsllq $62, %ymm15, %ymm2
vpxor 160(%rsi), %ymm14, %ymm14
vpsrlq $2, %ymm15, %ymm15
vpxor 192(%rsi), %ymm1, %ymm1
vpor %ymm2, %ymm15, %ymm15
vpxor 256(%rdi), %ymm11, %ymm11
vpxor 288(%rsi), %ymm0, %ymm7
vpxor 384(%rsi), %ymm9, %ymm4
vpxor 416(%rsi), %ymm3, %ymm0
vpsllq $55, %ymm11, %ymm8
vpsrlq $9, %ymm11, %ymm11
vpxor 320(%rsi), %ymm14, %ymm14
vpxor 352(%rsi), %ymm1, %ymm2
vpor %ymm8, %ymm11, %ymm11
vpxor 448(%rdi), %ymm10, %ymm10
vpxor 448(%rsi), %ymm7, %ymm9
vpxor %ymm6, %ymm13, %ymm13
vpxor 480(%rdi), %ymm12, %ymm12
vpsllq $2, %ymm13, %ymm8
vpsrlq $62, %ymm13, %ymm13
vpor %ymm8, %ymm13, %ymm13
vpsllq $39, %ymm10, %ymm8
vpsrlq $25, %ymm10, %ymm10
vpsllq $41, %ymm12, %ymm3
vpor %ymm8, %ymm10, %ymm10
vpsrlq $23, %ymm12, %ymm12
vpandn %ymm15, %ymm13, %ymm8
vpor %ymm3, %ymm12, %ymm12
vpandn %ymm10, %ymm11, %ymm7
vpandn %ymm11, %ymm15, %ymm1
vpxor %ymm15, %ymm7, %ymm15
vpxor %ymm12, %ymm8, %ymm3
vpandn %ymm13, %ymm12, %ymm6
vpxor %ymm13, %ymm1, %ymm13
vpandn %ymm12, %ymm10, %ymm12
vpxor %ymm10, %ymm6, %ymm10
vpxor %ymm3, %ymm0, %ymm6
vpxor %ymm15, %ymm14, %ymm14
vpxor %ymm11, %ymm12, %ymm12
vpxor %ymm10, %ymm4, %ymm11
vpxor %ymm13, %ymm9, %ymm1
vpxor %ymm12, %ymm2, %ymm9
vpsrlq $63, %ymm11, %ymm2
vpsrlq $63, %ymm6, %ymm5
vpaddq %ymm11, %ymm11, %ymm7
vpxor %ymm14, %ymm2, %ymm0
vpxor %ymm9, %ymm5, %ymm5
vpaddq %ymm6, %ymm6, %ymm4
vpsrlq $63, %ymm9, %ymm8
vpxor %ymm7, %ymm0, %ymm0
vpxor %ymm4, %ymm5, %ymm2
vpxor %ymm1, %ymm8, %ymm5
vpaddq %ymm9, %ymm9, %ymm4
vpxor %ymm4, %ymm5, %ymm7
vpsrlq $63, %ymm1, %ymm4
vpaddq %ymm1, %ymm1, %ymm5
vpsrlq $63, %ymm14, %ymm9
vpxor %ymm11, %ymm4, %ymm11
vpxor %ymm6, %ymm9, %ymm9
vpaddq %ymm14, %ymm14, %ymm14
vpxor 192(%rsi), %ymm0, %ymm1
vpxor %ymm5, %ymm11, %ymm11
vpxor %ymm14, %ymm9, %ymm14
vpxor 384(%rsi), %ymm2, %ymm9
vpxor 0(%rsi), %ymm7, %ymm4
vpxor %ymm13, %ymm14, %ymm13
vpsllq $44, %ymm1, %ymm6
vpsrlq $20, %ymm1, %ymm1
vpxor 576(%rsi), %ymm11, %ymm5
vpor %ymm6, %ymm1, %ymm8
vpsllq $43, %ymm9, %ymm6
vpsrlq $21, %ymm9, %ymm9
vpor %ymm6, %ymm9, %ymm9
vpsllq $21, %ymm5, %ymm6
vpsrlq $43, %ymm5, %ymm1
vpor %ymm6, %ymm1, %ymm6
vpsllq $14, %ymm13, %ymm5
vpsrlq $50, %ymm13, %ymm13
vpor %ymm5, %ymm13, %ymm13
vpandn %ymm9, %ymm8, %ymm1
vpxor %ymm4, %ymm1, %ymm1
vpxor 32(%rdx), %ymm1, %ymm5
vmovdqu %ymm5, 0(%rdi)
vpandn %ymm8, %ymm4, %ymm1
vpandn %ymm6, %ymm9, %ymm5
vpxor %ymm8, %ymm5, %ymm8
vmovdqu %ymm8, 32(%rdi)
vpandn %ymm4, %ymm13, %ymm8
vpxor %ymm13, %ymm1, %ymm5
vpandn %ymm13, %ymm6, %ymm13
vpxor 96(%rsi), %ymm11, %ymm1
vpxor %ymm6, %ymm8, %ymm6
vpxor %ymm9, %ymm13, %ymm13
vmovdqu %ymm5, 128(%rdi)
vpxor 288(%rsi), %ymm14, %ymm8
vmovdqu %ymm6, 96(%rdi)
vpsllq $28, %ymm1, %ymm5
vpsrlq $36, %ymm1, %ymm9
vpor %ymm5, %ymm9, %ymm6
vmovdqu %ymm13, 64(%rdi)
vpxor 320(%rsi), %ymm7, %ymm13
vpxor %ymm10, %ymm2, %ymm10
vpxor 512(%rsi), %ymm0, %ymm5
vpsllq $20, %ymm8, %ymm1
vpsrlq $44, %ymm8, %ymm9
vpor %ymm1, %ymm9, %ymm1
vpsllq $3, %ymm13, %ymm9
vpsrlq $61, %ymm13, %ymm13
vpor %ymm9, %ymm13, %ymm13
vpsllq $45, %ymm5, %ymm9
vpsrlq $19, %ymm5, %ymm8
vpor %ymm9, %ymm8, %ymm8
vpsllq $61, %ymm10, %ymm9
vpsrlq $3, %ymm10, %ymm10
vpandn %ymm13, %ymm1, %ymm5
vpor %ymm9, %ymm10, %ymm10
vpxor %ymm6, %ymm5, %ymm9
vpandn %ymm8, %ymm13, %ymm4
vmovdqu %ymm9, 160(%rdi)
vpxor %ymm1, %ymm4, %ymm5
vpandn %ymm1, %ymm6, %ymm1
vpandn %ymm6, %ymm10, %ymm4
vpxor 32(%rsi), %ymm0, %ymm6
vmovdqu %ymm5, 192(%rdi)
vpxor %ymm8, %ymm4, %ymm4
vpandn %ymm10, %ymm8, %ymm5
vpxor %ymm10, %ymm1, %ymm10
vpxor %ymm13, %ymm5, %ymm13
vmovdqu %ymm4, 256(%rdi)
vpxor 224(%rsi), %ymm2, %ymm8
vpaddq %ymm6, %ymm6, %ymm4
vpsrlq $63, %ymm6, %ymm5
vpor %ymm4, %ymm5, %ymm9
vmovdqu %ymm13, 224(%rdi)
vpxor 416(%rsi), %ymm11, %ymm13
vmovdqu %ymm10, 288(%rdi)
vpxor 608(%rsi), %ymm14, %ymm10
vpxor %ymm15, %ymm7, %ymm15
vpsllq $6, %ymm8, %ymm5
vpsrlq $58, %ymm8, %ymm6
vpor %ymm5, %ymm6, %ymm6
vpsllq $25, %ymm13, %ymm8
vpsrlq $39, %ymm13, %ymm13
vpor %ymm8, %ymm13, %ymm13
vpsllq $8, %ymm10, %ymm1
vpsrlq $56, %ymm10, %ymm10
vpor %ymm1, %ymm10, %ymm10
vpsllq $18, %ymm15, %ymm1
vpsrlq $46, %ymm15, %ymm15
vpandn %ymm13, %ymm6, %ymm4
vpor %ymm1, %ymm15, %ymm15
vpxor %ymm9, %ymm4, %ymm8
vpandn %ymm10, %ymm13, %ymm4
vpandn %ymm6, %ymm9, %ymm5
vpxor %ymm6, %ymm4, %ymm6
vmovdqu %ymm8, 320(%rdi)
vpandn %ymm9, %ymm15, %ymm9
vpxor %ymm15, %ymm5, %ymm5
vpandn %ymm15, %ymm10, %ymm15
vpxor %ymm13, %ymm15, %ymm15
vpxor %ymm10, %ymm9, %ymm13
vpxor 128(%rsi), %ymm14, %ymm10
vmovdqu %ymm6, 352(%rdi)
vpxor 160(%rsi), %ymm7, %ymm4
vmovdqu %ymm15, 384(%rdi)
vpsllq $27, %ymm10, %ymm15
vmovdqu %ymm13, 416(%rdi)
vpxor 352(%rsi), %ymm0, %ymm13
vpsrlq $37, %ymm10, %ymm9
vpor %ymm15, %ymm9, %ymm10
vpsllq $36, %ymm4, %ymm15
vmovdqu %ymm5, 448(%rdi)
vpxor 544(%rsi), %ymm2, %ymm1
vpxor %ymm3, %ymm11, %ymm8
vpsrlq $28, %ymm4, %ymm6
vpsllq $10, %ymm13, %ymm5
vpor %ymm15, %ymm6, %ymm15
vpsrlq $54, %ymm13, %ymm13
vpsllq $15, %ymm1, %ymm4
vpor %ymm5, %ymm13, %ymm13
vpsrlq $49, %ymm1, %ymm9
vpsllq $56, %ymm8, %ymm1
vpor %ymm4, %ymm9, %ymm5
vpsrlq $8, %ymm8, %ymm6
vpandn %ymm13, %ymm15, %ymm4
vpor %ymm1, %ymm6, %ymm6
vpxor %ymm10, %ymm4, %ymm8
vpandn %ymm5, %ymm13, %ymm4
vpandn %ymm15, %ymm10, %ymm1
vpxor %ymm15, %ymm4, %ymm15
vpandn %ymm10, %ymm6, %ymm10
vpxor %ymm6, %ymm1, %ymm9
vpandn %ymm6, %ymm5, %ymm3
vmovdqu %ymm8, 480(%rdi)
vpxor %ymm13, %ymm3, %ymm13
vpxor %ymm5, %ymm10, %ymm10
vpxor 0(%rdi), %ymm8, %ymm4
vpxor 32(%rdi), %ymm15, %ymm5
vmovdqu %ymm15, 512(%rdi)
vpxor 64(%rdi), %ymm13, %ymm15
vmovdqu %ymm13, 544(%rdi)
vpxor 96(%rdi), %ymm10, %ymm13
vpxor 160(%rdi), %ymm4, %ymm8
vpxor 192(%rdi), %ymm5, %ymm3
vmovdqu %ymm10, 576(%rdi)
vpxor 128(%rdi), %ymm9, %ymm10
vpxor 224(%rdi), %ymm15, %ymm15
vmovdqu %ymm9, 608(%rdi)
vpxor 256(%rsi), %ymm11, %ymm11
vpxor 64(%rsi), %ymm2, %ymm9
vpxor 256(%rdi), %ymm13, %ymm13
vpxor 288(%rdi), %ymm10, %ymm10
vpsllq $55, %ymm11, %ymm4
vpsrlq $9, %ymm11, %ymm11
vpxor 320(%rdi), %ymm8, %ymm2
vpxor 352(%rdi), %ymm3, %ymm1
vpor %ymm4, %ymm11, %ymm11
vpxor 448(%rsi), %ymm14, %ymm14
vpsllq $62, %ymm9, %ymm3
vpsrlq $2, %ymm9, %ymm9
vpor %ymm3, %ymm9, %ymm4
vpxor 384(%rdi), %ymm15, %ymm15
vpxor 416(%rdi), %ymm13, %ymm13
vpsllq $39, %ymm14, %ymm3
vpsrlq $25, %ymm14, %ymm14
vpxor 448(%rdi), %ymm10, %ymm10
vpxor %ymm12, %ymm0, %ymm12
vpxor 480(%rsi), %ymm7, %ymm9
vpsllq $2, %ymm12, %ymm5
vpor %ymm3, %ymm14, %ymm14
vpsrlq $62, %ymm12, %ymm12
vpor %ymm5, %ymm12, %ymm12
vpandn %ymm14, %ymm11, %ymm5
vpsllq $41, %ymm9, %ymm7
vpsrlq $23, %ymm9, %ymm8
vpxor %ymm4, %ymm5, %ymm5
vpandn %ymm4, %ymm12, %ymm9
vpor %ymm7, %ymm8, %ymm3
vpandn %ymm11, %ymm4, %ymm7
vpxor %ymm5, %ymm2, %ymm0
vpxor %ymm3, %ymm9, %ymm8
vpxor %ymm12, %ymm7, %ymm9
vpandn %ymm12, %ymm3, %ymm12
vpandn %ymm3, %ymm14, %ymm2
vpxor %ymm11, %ymm2, %ymm6
vpxor %ymm14, %ymm12, %ymm7
vpxor %ymm8, %ymm13, %ymm3
vpxor %ymm9, %ymm10, %ymm4
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm15, %ymm2
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kC_20_1
.p2align 4
kC_20_1:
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
vpsrlq $63, %ymm3, %ymm15
vpsrlq $63, %ymm2, %ymm11
vpaddq %ymm2, %ymm2, %ymm12
vpaddq %ymm3, %ymm3, %ymm14
vpxor %ymm0, %ymm11, %ymm10
vpxor %ymm1, %ymm15, %ymm13
vpsrlq $63, %ymm4, %ymm15
vpsrlq $63, %ymm1, %ymm11
vpxor %ymm12, %ymm10, %ymm10
vpxor %ymm14, %ymm13, %ymm13
vpxor %ymm2, %ymm15, %ymm14
vpaddq %ymm1, %ymm1, %ymm12
vpxor %ymm4, %ymm11, %ymm11
vpaddq %ymm4, %ymm4, %ymm15
vpsrlq $63, %ymm0, %ymm1
vpaddq %ymm0, %ymm0, %ymm2
vpxor %ymm15, %ymm14, %ymm14
vpxor %ymm3, %ymm1, %ymm15
vpxor %ymm12, %ymm11, %ymm11
vpxor 384(%rdi), %ymm13, %ymm12
vpxor %ymm2, %ymm15, %ymm15
vpxor 192(%rdi), %ymm10, %ymm2
vpxor 576(%rdi), %ymm14, %ymm1
vpxor %ymm9, %ymm15, %ymm0
vpsrlq $21, %ymm12, %ymm9
vpsllq $43, %ymm12, %ymm12
vpxor 0(%rdi), %ymm11, %ymm4
vpor %ymm12, %ymm9, %ymm12
vpsrlq $20, %ymm2, %ymm9
vpsllq $44, %ymm2, %ymm3
vpor %ymm3, %ymm9, %ymm2
vpsllq $14, %ymm0, %ymm3
vpsllq $21, %ymm1, %ymm9
vpsrlq $43, %ymm1, %ymm1
vpor %ymm9, %ymm1, %ymm1
vpsrlq $50, %ymm0, %ymm0
vpor %ymm3, %ymm0, %ymm3
vpxor 96(%rdi), %ymm14, %ymm9
vpandn %ymm12, %ymm2, %ymm0
vpxor %ymm4, %ymm0, %ymm0
vpxor (%rdx), %ymm0, %ymm0
vmovdqu %ymm0, 0(%rsi)
vpandn %ymm1, %ymm12, %ymm0
vpxor %ymm2, %ymm0, %ymm0
vmovdqu %ymm0, 32(%rsi)
vpandn %ymm3, %ymm1, %ymm0
vpxor %ymm12, %ymm0, %ymm12
vmovdqu %ymm12, 64(%rsi)
vpandn %ymm2, %ymm4, %ymm12
vpandn %ymm4, %ymm3, %ymm0
vpxor 512(%rdi), %ymm10, %ymm4
vpxor %ymm1, %ymm0, %ymm1
vpxor %ymm3, %ymm12, %ymm12
vpxor 288(%rdi), %ymm15, %ymm2
vpxor 320(%rdi), %ymm11, %ymm0
vmovdqu %ymm1, 96(%rsi)
vpxor %ymm7, %ymm13, %ymm3
vpsrlq $36, %ymm9, %ymm1
vmovdqu %ymm12, 128(%rsi)
vpsllq $28, %ymm9, %ymm12
vpsrlq $19, %ymm4, %ymm9
vpor %ymm12, %ymm1, %ymm12
vpsllq $45, %ymm4, %ymm1
vpsllq $61, %ymm3, %ymm7
vpor %ymm1, %ymm9, %ymm1
vpsrlq $3, %ymm3, %ymm4
vpsllq $3, %ymm0, %ymm3
vpor %ymm7, %ymm4, %ymm9
vpsrlq $61, %ymm0, %ymm7
vpsrlq $44, %ymm2, %ymm4
vpor %ymm3, %ymm7, %ymm3
vpsllq $20, %ymm2, %ymm0
vpandn %ymm9, %ymm1, %ymm7
vpor %ymm0, %ymm4, %ymm0
vpxor %ymm3, %ymm7, %ymm4
vpxor 32(%rdi), %ymm10, %ymm2
vmovdqu %ymm4, 224(%rsi)
vpxor 224(%rdi), %ymm13, %ymm7
vpandn %ymm3, %ymm0, %ymm4
vpxor %ymm12, %ymm4, %ymm4
vmovdqu %ymm4, 160(%rsi)
vpandn %ymm1, %ymm3, %ymm3
vpxor %ymm0, %ymm3, %ymm4
vmovdqu %ymm4, 192(%rsi)
vpandn %ymm0, %ymm12, %ymm3
vpandn %ymm12, %ymm9, %ymm12
vpxor 608(%rdi), %ymm15, %ymm4
vpxor %ymm1, %ymm12, %ymm12
vpxor %ymm9, %ymm3, %ymm3
vpxor 416(%rdi), %ymm14, %ymm1
vpaddq %ymm2, %ymm2, %ymm9
vmovdqu %ymm12, 256(%rsi)
vpxor %ymm5, %ymm11, %ymm12
vpsrlq $63, %ymm2, %ymm0
vpsrlq $56, %ymm4, %ymm2
vpor %ymm9, %ymm0, %ymm9
vmovdqu %ymm3, 288(%rsi)
vpsllq $8, %ymm4, %ymm5
vpsrlq $46, %ymm12, %ymm3
vpor %ymm5, %ymm2, %ymm2
vpsllq $18, %ymm12, %ymm12
vpsrlq $58, %ymm7, %ymm0
vpor %ymm12, %ymm3, %ymm12
vpsllq $6, %ymm7, %ymm3
vpsllq $25, %ymm1, %ymm4
vpor %ymm3, %ymm0, %ymm7
vpsrlq $39, %ymm1, %ymm5
vpandn %ymm12, %ymm2, %ymm0
vpandn %ymm9, %ymm12, %ymm3
vpor %ymm4, %ymm5, %ymm5
vpxor %ymm2, %ymm3, %ymm3
vpxor 128(%rdi), %ymm15, %ymm1
vmovdqu %ymm3, 416(%rsi)
vpxor %ymm5, %ymm0, %ymm3
vpandn %ymm2, %ymm5, %ymm2
vpandn %ymm5, %ymm7, %ymm0
vpxor 160(%rdi), %ymm11, %ymm5
vmovdqu %ymm3, 384(%rsi)
vpxor %ymm9, %ymm0, %ymm4
vpxor %ymm7, %ymm2, %ymm0
vpandn %ymm7, %ymm9, %ymm2
vpsrlq $37, %ymm1, %ymm7
vpxor %ymm12, %ymm2, %ymm12
vmovdqu %ymm0, 352(%rsi)
vpsllq $27, %ymm1, %ymm2
vpsllq $36, %ymm5, %ymm0
vpor %ymm2, %ymm7, %ymm3
vmovdqu %ymm4, 320(%rsi)
vpxor 544(%rdi), %ymm13, %ymm1
vpxor %ymm8, %ymm14, %ymm8
vpsrlq $28, %ymm5, %ymm5
vpor %ymm0, %ymm5, %ymm5
vpxor 352(%rdi), %ymm10, %ymm9
vmovdqu %ymm12, 448(%rsi)
vpsllq $56, %ymm8, %ymm12
vpsrlq $8, %ymm8, %ymm0
vpor %ymm12, %ymm0, %ymm12
vpsrlq $49, %ymm1, %ymm0
vpsllq $15, %ymm1, %ymm2
vpor %ymm2, %ymm0, %ymm8
vpsllq $10, %ymm9, %ymm4
vpsrlq $54, %ymm9, %ymm9
vpandn %ymm3, %ymm12, %ymm1
vpor %ymm4, %ymm9, %ymm9
vpxor %ymm8, %ymm1, %ymm4
vpandn %ymm12, %ymm8, %ymm0
vpandn %ymm5, %ymm3, %ymm2
vpxor %ymm12, %ymm2, %ymm12
vpandn %ymm8, %ymm9, %ymm8
vpxor %ymm9, %ymm0, %ymm1
vpandn %ymm9, %ymm5, %ymm0
vmovdqu %ymm4, 576(%rsi)
vpxor %ymm3, %ymm0, %ymm9
vpxor %ymm5, %ymm8, %ymm5
vpxor 64(%rsi), %ymm1, %ymm7
vpxor 96(%rsi), %ymm4, %ymm4
vmovdqu %ymm1, 544(%rsi)
vpxor 32(%rsi), %ymm5, %ymm1
vpxor 0(%rsi), %ymm9, %ymm0
vmovdqu %ymm5, 512(%rsi)
vpxor 128(%rsi), %ymm12, %ymm3
vmovdqu %ymm12, 608(%rsi)
vpxor 192(%rsi), %ymm1, %ymm12
vpxor 160(%rsi), %ymm0, %ymm5
vmovdqu %ymm9, 480(%rsi)
vpxor 64(%rdi), %ymm13, %ymm13
vpxor 256(%rdi), %ymm14, %ymm14
vpxor 448(%rdi), %ymm15, %ymm15
vpxor 256(%rsi), %ymm4, %ymm8
vpsllq $62, %ymm13, %ymm1
vpsrlq $2, %ymm13, %ymm13
vpxor 224(%rsi), %ymm7, %ymm0
vpxor 480(%rdi), %ymm11, %ymm11
vpor %ymm1, %ymm13, %ymm13
vpsllq $55, %ymm14, %ymm7
vpsrlq $9, %ymm14, %ymm14
vpxor 416(%rsi), %ymm8, %ymm4
vpor %ymm7, %ymm14, %ymm14
vpsllq $41, %ymm11, %ymm9
vpxor 288(%rsi), %ymm3, %ymm3
vpsrlq $23, %ymm11, %ymm11
vpxor 384(%rsi), %ymm0, %ymm8
vpxor 320(%rsi), %ymm5, %ymm0
vpor %ymm9, %ymm11, %ymm11
vpsrlq $25, %ymm15, %ymm1
vpsllq $39, %ymm15, %ymm15
vpxor 352(%rsi), %ymm12, %ymm12
vpxor %ymm6, %ymm10, %ymm10
vpxor 448(%rsi), %ymm3, %ymm5
vpsrlq $62, %ymm10, %ymm3
vpor %ymm15, %ymm1, %ymm15
vpsllq $2, %ymm10, %ymm10
vpandn %ymm14, %ymm13, %ymm1
vpor %ymm10, %ymm3, %ymm10
vpandn %ymm15, %ymm14, %ymm3
vpandn %ymm11, %ymm15, %ymm6
vpxor %ymm14, %ymm6, %ymm14
vpxor %ymm13, %ymm3, %ymm6
vpandn %ymm13, %ymm10, %ymm13
vpxor %ymm10, %ymm1, %ymm1
vpandn %ymm10, %ymm11, %ymm10
vpxor %ymm11, %ymm13, %ymm11
vpxor %ymm14, %ymm12, %ymm12
vpxor %ymm6, %ymm0, %ymm13
vpxor %ymm15, %ymm10, %ymm10
vpxor %ymm11, %ymm4, %ymm15
vpxor %ymm1, %ymm5, %ymm7
vpsrlq $63, %ymm13, %ymm9
vpxor %ymm10, %ymm8, %ymm0
vpsrlq $63, %ymm15, %ymm8
vpxor %ymm15, %ymm9, %ymm2
vpaddq %ymm15, %ymm15, %ymm15
vpxor %ymm12, %ymm8, %ymm4
vpsrlq $63, %ymm0, %ymm8
vpaddq %ymm0, %ymm0, %ymm9
vpsrlq $63, %ymm7, %ymm5
vpxor %ymm15, %ymm4, %ymm15
vpxor %ymm0, %ymm5, %ymm0
vpxor %ymm13, %ymm8, %ymm5
vpaddq %ymm13, %ymm13, %ymm13
vpxor %ymm9, %ymm5, %ymm9
vpxor %ymm13, %ymm2, %ymm13
vpsrlq $63, %ymm12, %ymm3
vpaddq %ymm12, %ymm12, %ymm12
vpxor %ymm7, %ymm3, %ymm4
vpaddq %ymm7, %ymm7, %ymm7
vpxor 192(%rsi), %ymm9, %ymm5
vpxor %ymm7, %ymm0, %ymm8
vpxor %ymm12, %ymm4, %ymm12
vpxor 384(%rsi), %ymm15, %ymm0
vpxor %ymm1, %ymm13, %ymm7
vpsrlq $20, %ymm5, %ymm4
vpsllq $44, %ymm5, %ymm5
vpxor 576(%rsi), %ymm8, %ymm3
vpxor 0(%rsi), %ymm12, %ymm1
vpor %ymm5, %ymm4, %ymm2
vpsllq $43, %ymm0, %ymm5
vpsrlq $21, %ymm0, %ymm4
vpor %ymm5, %ymm4, %ymm4
vpsrlq $43, %ymm3, %ymm5
vpsllq $21, %ymm3, %ymm0
vpor %ymm0, %ymm5, %ymm3
vpsllq $14, %ymm7, %ymm0
vpsrlq $50, %ymm7, %ymm5
vpor %ymm0, %ymm5, %ymm5
vpandn %ymm4, %ymm2, %ymm0
vpxor %ymm1, %ymm0, %ymm7
vpxor 32(%rdx), %ymm7, %ymm0
vmovdqu %ymm0, 0(%rdi)
vpxor 96(%rsi), %ymm8, %ymm0
vpandn %ymm3, %ymm4, %ymm7
vpxor %ymm2, %ymm7, %ymm7
vmovdqu %ymm7, 32(%rdi)
vpandn %ymm5, %ymm3, %ymm7
vpxor %ymm4, %ymm7, %ymm7
vmovdqu %ymm7, 64(%rdi)
vpandn %ymm2, %ymm1, %ymm7
vpandn %ymm1, %ymm5, %ymm1
vpxor 320(%rsi), %ymm12, %ymm4
vpxor %ymm3, %ymm1, %ymm1
vpxor %ymm5, %ymm7, %ymm7
vpxor 288(%rsi), %ymm13, %ymm3
vpxor 512(%rsi), %ymm9, %ymm2
vmovdqu %ymm7, 128(%rdi)
vpsllq $28, %ymm0, %ymm7
vmovdqu %ymm1, 96(%rdi)
vpxor %ymm10, %ymm15, %ymm10
vpsrlq $36, %ymm0, %ymm0
vpsrlq $44, %ymm3, %ymm1
vpor %ymm7, %ymm0, %ymm5
vpsllq $20, %ymm3, %ymm7
vpsrlq $61, %ymm4, %ymm0
vpor %ymm7, %ymm1, %ymm3
vpsllq $3, %ymm4, %ymm7
vpsllq $61, %ymm10, %ymm1
vpor %ymm7, %ymm0, %ymm7
vpsrlq $3, %ymm10, %ymm10
vpsrlq $19, %ymm2, %ymm4
vpor %ymm1, %ymm10, %ymm10
vpsllq $45, %ymm2, %ymm2
vpandn %ymm3, %ymm5, %ymm0
vpor %ymm2, %ymm4, %ymm1
vpxor %ymm10, %ymm0, %ymm0
vpxor 32(%rsi), %ymm9, %ymm4
vpandn %ymm7, %ymm3, %ymm2
vmovdqu %ymm0, 288(%rdi)
vpxor %ymm5, %ymm2, %ymm0
vmovdqu %ymm0, 160(%rdi)
vpandn %ymm5, %ymm10, %ymm5
vpandn %ymm10, %ymm1, %ymm10
vpxor 224(%rsi), %ymm15, %ymm0
vpandn %ymm1, %ymm7, %ymm2
vpxor %ymm7, %ymm10, %ymm10
vpxor %ymm1, %ymm5, %ymm7
vpxor %ymm3, %ymm2, %ymm3
vpxor 416(%rsi), %ymm8, %ymm1
vmovdqu %ymm7, 256(%rdi)
vpsrlq $63, %ymm4, %ymm2
vpaddq %ymm4, %ymm4, %ymm5
vpsllq $6, %ymm0, %ymm7
vpor %ymm5, %ymm2, %ymm5
vmovdqu %ymm10, 224(%rdi)
vpsrlq $58, %ymm0, %ymm10
vpsllq $25, %ymm1, %ymm2
vpor %ymm7, %ymm10, %ymm10
vmovdqu %ymm3, 192(%rdi)
vpxor %ymm6, %ymm12, %ymm0
vpsrlq $39, %ymm1, %ymm4
vpxor 608(%rsi), %ymm13, %ymm1
vpor %ymm2, %ymm4, %ymm3
vpsllq $18, %ymm0, %ymm2
vpsrlq $46, %ymm0, %ymm7
vpandn %ymm10, %ymm5, %ymm0
vpor %ymm2, %ymm7, %ymm7
vpsllq $8, %ymm1, %ymm6
vpsrlq $56, %ymm1, %ymm4
vpandn %ymm3, %ymm10, %ymm1
vpor %ymm6, %ymm4, %ymm2
vpxor %ymm7, %ymm0, %ymm4
vpxor %ymm5, %ymm1, %ymm0
vpandn %ymm5, %ymm7, %ymm6
vmovdqu %ymm4, 448(%rdi)
vpandn %ymm7, %ymm2, %ymm1
vpxor %ymm2, %ymm6, %ymm6
vpandn %ymm2, %ymm3, %ymm7
vpxor 160(%rsi), %ymm12, %ymm5
vpxor %ymm3, %ymm1, %ymm2
vpxor %ymm10, %ymm7, %ymm10
vmovdqu %ymm6, 416(%rdi)
vpxor 128(%rsi), %ymm13, %ymm3
vmovdqu %ymm2, 384(%rdi)
vpsllq $36, %ymm5, %ymm1
vpsrlq $28, %ymm5, %ymm5
vmovdqu %ymm10, 352(%rdi)
vpsllq $27, %ymm3, %ymm10
vpsrlq $37, %ymm3, %ymm2
vpor %ymm10, %ymm2, %ymm10
vmovdqu %ymm0, 320(%rdi)
vpxor 544(%rsi), %ymm15, %ymm4
vpxor 352(%rsi), %ymm9, %ymm0
vpor %ymm1, %ymm5, %ymm7
vpxor %ymm11, %ymm8, %ymm11
vpsrlq $8, %ymm11, %ymm2
vpsllq $56, %ymm11, %ymm11
vpor %ymm11, %ymm2, %ymm11
vpsrlq $49, %ymm4, %ymm6
vpsllq $15, %ymm4, %ymm2
vpor %ymm2, %ymm6, %ymm3
vpsllq $10, %ymm0, %ymm5
vpsrlq $54, %ymm0, %ymm6
vpandn %ymm10, %ymm11, %ymm2
vpor %ymm5, %ymm6, %ymm5
vpxor %ymm3, %ymm2, %ymm1
vpandn %ymm11, %ymm3, %ymm2
vpandn %ymm7, %ymm10, %ymm0
vpxor %ymm11, %ymm0, %ymm11
vpandn %ymm3, %ymm5, %ymm4
vpxor %ymm5, %ymm2, %ymm3
vpandn %ymm5, %ymm7, %ymm6
vmovdqu %ymm1, 576(%rdi)
vpxor %ymm10, %ymm6, %ymm10
vpxor %ymm7, %ymm4, %ymm5
vpxor 64(%rdi), %ymm3, %ymm2
vpxor 96(%rdi), %ymm1, %ymm4
vmovdqu %ymm3, 544(%rdi)
vpxor 128(%rdi), %ymm11, %ymm0
vpxor 32(%rdi), %ymm5, %ymm1
vmovdqu %ymm5, 512(%rdi)
vmovdqu %ymm11, 608(%rdi)
vpxor 0(%rdi), %ymm10, %ymm5
vpxor 192(%rdi), %ymm1, %ymm11
vmovdqu %ymm10, 480(%rdi)
vpxor 448(%rsi), %ymm13, %ymm13
vpxor 64(%rsi), %ymm15, %ymm10
vpxor 256(%rsi), %ymm8, %ymm15
vpxor 256(%rdi), %ymm4, %ymm8
vpxor 160(%rdi), %ymm5, %ymm5
vpsrlq $25, %ymm13, %ymm4
vpsllq $39, %ymm13, %ymm13
vpor %ymm13, %ymm4, %ymm13
vpxor 288(%rdi), %ymm0, %ymm4
vpsllq $62, %ymm10, %ymm6
vpsrlq $2, %ymm10, %ymm10
vpor %ymm6, %ymm10, %ymm10
vpxor 224(%rdi), %ymm2, %ymm6
vpxor 480(%rsi), %ymm12, %ymm12
vpsrlq $9, %ymm15, %ymm2
vpsllq $55, %ymm15, %ymm15
vpxor 448(%rdi), %ymm4, %ymm4
vpxor 320(%rdi), %ymm5, %ymm0
vpor %ymm15, %ymm2, %ymm15
vpsllq $41, %ymm12, %ymm1
vpsrlq $23, %ymm12, %ymm12
vpxor 384(%rdi), %ymm6, %ymm2
vpor %ymm1, %ymm12, %ymm12
vpxor 416(%rdi), %ymm8, %ymm3
vpxor 352(%rdi), %ymm11, %ymm11
vpxor %ymm14, %ymm9, %ymm14
vpsllq $2, %ymm14, %ymm8
vpsrlq $62, %ymm14, %ymm14
vpandn %ymm12, %ymm13, %ymm7
vpandn %ymm13, %ymm15, %ymm6
vpor %ymm8, %ymm14, %ymm14
vpxor %ymm10, %ymm6, %ymm5
vpxor %ymm15, %ymm7, %ymm6
vpandn %ymm15, %ymm10, %ymm15
vpandn %ymm10, %ymm14, %ymm10
vpxor %ymm14, %ymm15, %ymm9
vpandn %ymm14, %ymm12, %ymm14
vpxor %ymm5, %ymm0, %ymm0
vpxor %ymm13, %ymm14, %ymm7
vpxor %ymm12, %ymm10, %ymm8
vpxor %ymm6, %ymm11, %ymm1
vpxor %ymm9, %ymm4, %ymm4
vpxor %ymm7, %ymm2, %ymm2
vpxor %ymm8, %ymm3, %ymm3
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kC_30_1
.p2align 4
kC_30_1:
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
vpsrlq $63, %ymm3, %ymm10
vpaddq %ymm3, %ymm3, %ymm11
vpaddq %ymm2, %ymm2, %ymm14
vpxor %ymm1, %ymm10, %ymm13
vpxor %ymm0, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm15
vpsrlq $63, %ymm1, %ymm10
vpxor %ymm2, %ymm15, %ymm15
vpxor %ymm11, %ymm13, %ymm13
vpxor %ymm14, %ymm12, %ymm11
vpaddq %ymm1, %ymm1, %ymm12
vpxor %ymm4, %ymm10, %ymm10
vpaddq %ymm4, %ymm4, %ymm14
vpxor 192(%rdi), %ymm11, %ymm4
vpsrlq $63, %ymm0, %ymm1
vpxor %ymm14, %ymm15, %ymm14
vpxor %ymm3, %ymm1, %ymm15
vpxor %ymm12, %ymm10, %ymm10
vpaddq %ymm0, %ymm0, %ymm12
vpxor %ymm12, %ymm15, %ymm12
vpxor 384(%rdi), %ymm13, %ymm15
vpxor 576(%rdi), %ymm14, %ymm1
vpsllq $44, %ymm4, %ymm2
vpxor %ymm9, %ymm12, %ymm9
vpsrlq $20, %ymm4, %ymm3
vpxor 0(%rdi), %ymm10, %ymm4
vpor %ymm2, %ymm3, %ymm0
vpsrlq $21, %ymm15, %ymm3
vpsllq $43, %ymm15, %ymm15
vpor %ymm15, %ymm3, %ymm15
vpxor 96(%rdi), %ymm14, %ymm2
vpsllq $21, %ymm1, %ymm3
vpsrlq $43, %ymm1, %ymm1
vpor %ymm3, %ymm1, %ymm1
vpsllq $14, %ymm9, %ymm3
vpsrlq $50, %ymm9, %ymm9
vpor %ymm3, %ymm9, %ymm3
vpandn %ymm15, %ymm0, %ymm9
vpxor %ymm4, %ymm9, %ymm9
vpxor (%rdx), %ymm9, %ymm9
vmovdqu %ymm9, 0(%rsi)
vpandn %ymm1, %ymm15, %ymm9
vpxor %ymm0, %ymm9, %ymm9
vmovdqu %ymm9, 32(%rsi)
vpandn %ymm3, %ymm1, %ymm9
vpxor %ymm15, %ymm9, %ymm15
vmovdqu %ymm15, 64(%rsi)
vpxor %ymm7, %ymm13, %ymm15
vpandn %ymm0, %ymm4, %ymm7
vpandn %ymm4, %ymm3, %ymm0
vpxor 512(%rdi), %ymm11, %ymm9
vpxor %ymm1, %ymm0, %ymm4
vpxor %ymm3, %ymm7, %ymm3
vpxor 288(%rdi), %ymm12, %ymm7
vpsrlq $3, %ymm15, %ymm1
vmovdqu %ymm4, 96(%rsi)
vpsllq $61, %ymm15, %ymm15
vpxor 320(%rdi), %ymm10, %ymm0
vpor %ymm15, %ymm1, %ymm15
vmovdqu %ymm3, 128(%rsi)
vpsllq $28, %ymm2, %ymm1
vpsrlq $36, %ymm2, %ymm4
vpor %ymm1, %ymm4, %ymm1
vpsllq $45, %ymm9, %ymm3
vpsrlq $19, %ymm9, %ymm2
vpor %ymm3, %ymm2, %ymm2
vpsllq $3, %ymm0, %ymm9
vpsrlq $61, %ymm0, %ymm0
vpandn %ymm1, %ymm15, %ymm4
vpor %ymm9, %ymm0, %ymm9
vpxor %ymm2, %ymm4, %ymm3
vpsrlq $44, %ymm7, %ymm4
vpsllq $20, %ymm7, %ymm0
vpor %ymm0, %ymm4, %ymm7
vmovdqu %ymm3, 256(%rsi)
vpxor 416(%rdi), %ymm14, %ymm4
vpxor 608(%rdi), %ymm12, %ymm0
vpandn %ymm9, %ymm7, %ymm3
vpxor %ymm1, %ymm3, %ymm3
vmovdqu %ymm3, 160(%rsi)
vpandn %ymm2, %ymm9, %ymm3
vpxor %ymm7, %ymm3, %ymm3
vpandn %ymm7, %ymm1, %ymm7
vmovdqu %ymm3, 192(%rsi)
vpandn %ymm15, %ymm2, %ymm1
vpxor %ymm15, %ymm7, %ymm15
vpxor %ymm5, %ymm10, %ymm5
vpxor 224(%rdi), %ymm13, %ymm3
vpxor %ymm9, %ymm1, %ymm7
vmovdqu %ymm15, 288(%rsi)
vpxor 32(%rdi), %ymm11, %ymm15
vpsllq $8, %ymm0, %ymm2
vpsrlq $56, %ymm0, %ymm0
vmovdqu %ymm7, 224(%rsi)
vpor %ymm2, %ymm0, %ymm1
vpsllq $18, %ymm5, %ymm7
vpsrlq $46, %ymm5, %ymm2
vpor %ymm7, %ymm2, %ymm0
vpaddq %ymm15, %ymm15, %ymm7
vpsrlq $63, %ymm15, %ymm15
vpsllq $25, %ymm4, %ymm9
vpor %ymm7, %ymm15, %ymm15
vpsrlq $39, %ymm4, %ymm5
vpsrlq $58, %ymm3, %ymm4
vpandn %ymm0, %ymm1, %ymm7
vpor %ymm9, %ymm5, %ymm5
vpsllq $6, %ymm3, %ymm9
vpxor 128(%rdi), %ymm12, %ymm3
vpor %ymm9, %ymm4, %ymm2
vpxor %ymm5, %ymm7, %ymm9
vpxor 544(%rdi), %ymm13, %ymm7
vmovdqu %ymm9, 384(%rsi)
vpxor 352(%rdi), %ymm11, %ymm4
vpandn %ymm5, %ymm2, %ymm9
vpxor %ymm15, %ymm9, %ymm9
vmovdqu %ymm9, 320(%rsi)
vpandn %ymm1, %ymm5, %ymm5
vpxor %ymm2, %ymm5, %ymm5
vmovdqu %ymm5, 352(%rsi)
vpxor %ymm8, %ymm14, %ymm8
vpandn %ymm2, %ymm15, %ymm2
vpandn %ymm15, %ymm0, %ymm15
vpxor 160(%rdi), %ymm10, %ymm9
vpxor %ymm1, %ymm15, %ymm15
vpxor %ymm0, %ymm2, %ymm0
vpsllq $15, %ymm7, %ymm2
vpsrlq $49, %ymm7, %ymm7
vpor %ymm2, %ymm7, %ymm7
vmovdqu %ymm15, 416(%rsi)
vpsrlq $37, %ymm3, %ymm15
vpsllq $27, %ymm3, %ymm3
vpor %ymm3, %ymm15, %ymm15
vpsrlq $8, %ymm8, %ymm5
vmovdqu %ymm0, 448(%rsi)
vpsllq $56, %ymm8, %ymm8
vpor %ymm8, %ymm5, %ymm3
vpsrlq $54, %ymm4, %ymm5
vpsllq $10, %ymm4, %ymm1
vpor %ymm1, %ymm5, %ymm8
vpsrlq $28, %ymm9, %ymm4
vpsllq $36, %ymm9, %ymm1
vpandn %ymm15, %ymm3, %ymm9
vpor %ymm1, %ymm4, %ymm1
vpxor %ymm7, %ymm9, %ymm2
vpandn %ymm3, %ymm7, %ymm0
vpandn %ymm7, %ymm8, %ymm5
vpxor %ymm8, %ymm0, %ymm0
vpandn %ymm8, %ymm1, %ymm9
vpxor 64(%rdi), %ymm13, %ymm13
vpxor %ymm1, %ymm5, %ymm8
vmovdqu %ymm2, 576(%rsi)
vpandn %ymm1, %ymm15, %ymm7
vpxor %ymm15, %ymm9, %ymm15
vpxor 96(%rsi), %ymm2, %ymm4
vpxor 32(%rsi), %ymm8, %ymm5
vmovdqu %ymm8, 512(%rsi)
vpxor %ymm3, %ymm7, %ymm1
vpxor 64(%rsi), %ymm0, %ymm3
vpxor 0(%rsi), %ymm15, %ymm9
vmovdqu %ymm0, 544(%rsi)
vpsllq $62, %ymm13, %ymm8
vpxor 256(%rsi), %ymm4, %ymm0
vpxor 192(%rsi), %ymm5, %ymm5
vmovdqu %ymm1, 608(%rsi)
vpxor 128(%rsi), %ymm1, %ymm2
vpxor 224(%rsi), %ymm3, %ymm4
vmovdqu %ymm15, 480(%rsi)
vpxor %ymm6, %ymm11, %ymm15
vpsrlq $2, %ymm13, %ymm11
vpxor 480(%rdi), %ymm10, %ymm10
vpsllq $2, %ymm15, %ymm13
vpsrlq $62, %ymm15, %ymm15
vpor %ymm8, %ymm11, %ymm11
vpxor 448(%rdi), %ymm12, %ymm12
vpxor 256(%rdi), %ymm14, %ymm14
vpor %ymm13, %ymm15, %ymm15
vpsrlq $23, %ymm10, %ymm13
vpsllq $41, %ymm10, %ymm10
vpxor 384(%rsi), %ymm4, %ymm3
vpxor 160(%rsi), %ymm9, %ymm8
vpsrlq $9, %ymm14, %ymm7
vpor %ymm10, %ymm13, %ymm13
vpsllq $55, %ymm14, %ymm10
vpxor 416(%rsi), %ymm0, %ymm14
vpsrlq $25, %ymm12, %ymm4
vpor %ymm10, %ymm7, %ymm10
vpsllq $39, %ymm12, %ymm12
vpxor 288(%rsi), %ymm2, %ymm6
vpor %ymm12, %ymm4, %ymm12
vpandn %ymm15, %ymm13, %ymm4
vpxor 352(%rsi), %ymm5, %ymm2
vpxor 320(%rsi), %ymm8, %ymm9
vpxor %ymm12, %ymm4, %ymm7
vpandn %ymm12, %ymm10, %ymm8
vpxor 448(%rsi), %ymm6, %ymm1
vpandn %ymm13, %ymm12, %ymm12
vpxor %ymm7, %ymm3, %ymm6
vpxor %ymm10, %ymm12, %ymm4
vpandn %ymm10, %ymm11, %ymm10
vpxor %ymm11, %ymm8, %ymm12
vpandn %ymm11, %ymm15, %ymm11
vpxor %ymm15, %ymm10, %ymm15
vpxor %ymm12, %ymm9, %ymm10
vpxor %ymm4, %ymm2, %ymm5
vpxor %ymm13, %ymm11, %ymm13
vpsrlq $63, %ymm6, %ymm9
vpaddq %ymm6, %ymm6, %ymm11
vpxor %ymm15, %ymm1, %ymm2
vpxor %ymm13, %ymm14, %ymm14
vpxor %ymm10, %ymm9, %ymm1
vpsrlq $63, %ymm2, %ymm3
vpsrlq $63, %ymm10, %ymm0
vpxor %ymm11, %ymm1, %ymm11
vpxor %ymm6, %ymm3, %ymm8
vpaddq %ymm10, %ymm10, %ymm10
vpaddq %ymm14, %ymm14, %ymm6
vpxor %ymm14, %ymm0, %ymm3
vpsrlq $63, %ymm14, %ymm14
vpxor 192(%rsi), %ymm11, %ymm9
vpsrlq $63, %ymm5, %ymm0
vpxor %ymm10, %ymm3, %ymm10
vpxor %ymm5, %ymm14, %ymm14
vpaddq %ymm5, %ymm5, %ymm1
vpxor %ymm2, %ymm0, %ymm5
vpxor %ymm6, %ymm14, %ymm14
vpxor %ymm1, %ymm5, %ymm1
vpaddq %ymm2, %ymm2, %ymm2
vpxor %ymm15, %ymm10, %ymm15
vpxor %ymm2, %ymm8, %ymm6
vpxor 384(%rsi), %ymm14, %ymm3
vpsrlq $20, %ymm9, %ymm2
vpsllq $44, %ymm9, %ymm9
vpor %ymm9, %ymm2, %ymm2
vpxor 576(%rsi), %ymm6, %ymm9
vpsllq $14, %ymm15, %ymm5
vpsrlq $50, %ymm15, %ymm15
vpor %ymm5, %ymm15, %ymm15
vpsrlq $21, %ymm3, %ymm8
vpsllq $43, %ymm3, %ymm3
vpxor 0(%rsi), %ymm1, %ymm0
vpor %ymm3, %ymm8, %ymm8
vpxor 96(%rsi), %ymm6, %ymm5
vpsllq $21, %ymm9, %ymm3
vpsrlq $43, %ymm9, %ymm9
vpor %ymm3, %ymm9, %ymm3
vpandn %ymm8, %ymm2, %ymm9
vpxor %ymm0, %ymm9, %ymm9
vpxor 32(%rdx), %ymm9, %ymm9
vmovdqu %ymm9, 0(%rdi)
vpandn %ymm3, %ymm8, %ymm9
vpxor %ymm2, %ymm9, %ymm9
vmovdqu %ymm9, 32(%rdi)
vpandn %ymm15, %ymm3, %ymm9
vpxor %ymm8, %ymm9, %ymm8
vmovdqu %ymm8, 64(%rdi)
vpxor %ymm7, %ymm14, %ymm7
vpandn %ymm2, %ymm0, %ymm2
vpandn %ymm0, %ymm15, %ymm0
vpxor 512(%rsi), %ymm11, %ymm9
vpxor %ymm3, %ymm0, %ymm8
vpxor %ymm15, %ymm2, %ymm15
vpxor 320(%rsi), %ymm1, %ymm0
vpxor 288(%rsi), %ymm10, %ymm2
vmovdqu %ymm8, 96(%rdi)
vpsllq $45, %ymm9, %ymm8
vmovdqu %ymm15, 128(%rdi)
vpsrlq $19, %ymm9, %ymm15
vpsrlq $44, %ymm2, %ymm9
vpor %ymm8, %ymm15, %ymm15
vpsllq $20, %ymm2, %ymm8
vpsllq $3, %ymm0, %ymm2
vpor %ymm8, %ymm9, %ymm8
vpsrlq $61, %ymm0, %ymm3
vpsrlq $3, %ymm7, %ymm0
vpor %ymm2, %ymm3, %ymm9
vpsllq $61, %ymm7, %ymm2
vpsllq $28, %ymm5, %ymm3
vpor %ymm2, %ymm0, %ymm2
vpsrlq $36, %ymm5, %ymm0
vpandn %ymm9, %ymm8, %ymm7
vpor %ymm3, %ymm0, %ymm3
vpxor 416(%rsi), %ymm6, %ymm5
vpxor %ymm3, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rdi)
vpxor %ymm12, %ymm1, %ymm12
vpxor 32(%rsi), %ymm11, %ymm0
vpandn %ymm15, %ymm9, %ymm7
vpxor %ymm8, %ymm7, %ymm7
vmovdqu %ymm7, 192(%rdi)
vpandn %ymm2, %ymm15, %ymm7
vpxor %ymm9, %ymm7, %ymm7
vmovdqu %ymm7, 224(%rdi)
vpandn %ymm8, %ymm3, %ymm7
vpandn %ymm3, %ymm2, %ymm8
vpxor 224(%rsi), %ymm14, %ymm9
vpxor %ymm15, %ymm8, %ymm15
vpxor %ymm2, %ymm7, %ymm3
vpaddq %ymm0, %ymm0, %ymm8
vpsrlq $63, %ymm0, %ymm2
vpor %ymm8, %ymm2, %ymm7
vmovdqu %ymm15, 256(%rdi)
vpxor 608(%rsi), %ymm10, %ymm15
vpsrlq $46, %ymm12, %ymm2
vpsllq $18, %ymm12, %ymm12
vpor %ymm12, %ymm2, %ymm12
vmovdqu %ymm3, 288(%rdi)
vpsrlq $58, %ymm9, %ymm3
vpsllq $6, %ymm9, %ymm8
vpxor 128(%rsi), %ymm10, %ymm2
vpor %ymm8, %ymm3, %ymm3
vpsllq $8, %ymm15, %ymm9
vpsrlq $56, %ymm15, %ymm15
vpandn %ymm7, %ymm12, %ymm0
vpor %ymm9, %ymm15, %ymm15
vpsllq $25, %ymm5, %ymm8
vpsrlq $39, %ymm5, %ymm5
vpor %ymm8, %ymm5, %ymm5
vpxor %ymm15, %ymm0, %ymm9
vpxor 544(%rsi), %ymm14, %ymm8
vmovdqu %ymm9, 416(%rdi)
vpxor 160(%rsi), %ymm1, %ymm9
vpandn %ymm5, %ymm3, %ymm0
vpxor %ymm7, %ymm0, %ymm0
vmovdqu %ymm0, 320(%rdi)
vpandn %ymm15, %ymm5, %ymm0
vpxor %ymm3, %ymm0, %ymm0
vpandn %ymm3, %ymm7, %ymm3
vmovdqu %ymm0, 352(%rdi)
vpxor %ymm13, %ymm6, %ymm13
vpandn %ymm12, %ymm15, %ymm15
vpxor %ymm12, %ymm3, %ymm12
vpxor 352(%rsi), %ymm11, %ymm7
vmovdqu %ymm12, 448(%rdi)
vpxor %ymm5, %ymm15, %ymm15
vpsllq $15, %ymm8, %ymm12
vpsrlq $49, %ymm8, %ymm8
vpor %ymm12, %ymm8, %ymm12
vmovdqu %ymm15, 384(%rdi)
vpsllq $56, %ymm13, %ymm15
vpsrlq $8, %ymm13, %ymm13
vpor %ymm15, %ymm13, %ymm15
vpsllq $36, %ymm9, %ymm13
vpsrlq $28, %ymm9, %ymm0
vpor %ymm13, %ymm0, %ymm13
vpsrlq $37, %ymm2, %ymm9
vpsllq $27, %ymm2, %ymm5
vpandn %ymm15, %ymm12, %ymm2
vpor %ymm5, %ymm9, %ymm0
vpsllq $10, %ymm7, %ymm9
vpsrlq $54, %ymm7, %ymm3
vpor %ymm9, %ymm3, %ymm7
vpandn %ymm0, %ymm15, %ymm8
vpandn %ymm13, %ymm0, %ymm5
vpxor %ymm15, %ymm5, %ymm15
vpxor %ymm12, %ymm8, %ymm3
vpandn %ymm12, %ymm7, %ymm12
vpxor %ymm7, %ymm2, %ymm5
vpandn %ymm7, %ymm13, %ymm2
vpxor %ymm13, %ymm12, %ymm12
vpxor 64(%rsi), %ymm14, %ymm13
vpxor 128(%rdi), %ymm15, %ymm14
vmovdqu %ymm15, 608(%rdi)
vpxor %ymm0, %ymm2, %ymm15
vpxor 96(%rdi), %ymm3, %ymm0
vmovdqu %ymm3, 576(%rdi)
vpxor 64(%rdi), %ymm5, %ymm3
vpxor 288(%rdi), %ymm14, %ymm14
vpxor 32(%rdi), %ymm12, %ymm8
vmovdqu %ymm12, 512(%rdi)
vpsllq $62, %ymm13, %ymm12
vmovdqu %ymm5, 544(%rdi)
vpxor 0(%rdi), %ymm15, %ymm9
vpxor 256(%rdi), %ymm0, %ymm7
vmovdqu %ymm15, 480(%rdi)
vpxor %ymm4, %ymm11, %ymm11
vpxor 480(%rsi), %ymm1, %ymm15
vpxor 256(%rsi), %ymm6, %ymm4
vpsrlq $2, %ymm13, %ymm13
vpxor 448(%rsi), %ymm10, %ymm10
vpsllq $2, %ymm11, %ymm6
vpor %ymm12, %ymm13, %ymm12
vpxor 192(%rdi), %ymm8, %ymm13
vpxor 224(%rdi), %ymm3, %ymm3
vpsrlq $23, %ymm15, %ymm8
vpxor 160(%rdi), %ymm9, %ymm0
vpsllq $41, %ymm15, %ymm15
vpor %ymm15, %ymm8, %ymm15
vpsrlq $9, %ymm4, %ymm1
vpsllq $55, %ymm4, %ymm4
vpxor 448(%rdi), %ymm14, %ymm14
vpor %ymm4, %ymm1, %ymm5
vpsrlq $62, %ymm11, %ymm11
vpsrlq $25, %ymm10, %ymm2
vpxor 384(%rdi), %ymm3, %ymm4
vpor %ymm6, %ymm11, %ymm11
vpsllq $39, %ymm10, %ymm10
vpxor 320(%rdi), %ymm0, %ymm0
vpxor 416(%rdi), %ymm7, %ymm1
vpor %ymm10, %ymm2, %ymm10
vpxor 352(%rdi), %ymm13, %ymm13
vpandn %ymm12, %ymm11, %ymm6
vpandn %ymm5, %ymm12, %ymm2
vpxor %ymm11, %ymm2, %ymm9
vpandn %ymm11, %ymm15, %ymm11
vpxor %ymm15, %ymm6, %ymm8
vpandn %ymm15, %ymm10, %ymm15
vpxor %ymm10, %ymm11, %ymm7
vpxor %ymm5, %ymm15, %ymm6
vpandn %ymm10, %ymm5, %ymm10
vpxor %ymm8, %ymm1, %ymm3
vpxor %ymm6, %ymm13, %ymm1
vpxor %ymm12, %ymm10, %ymm5
vpxor %ymm7, %ymm4, %ymm2
vpxor %ymm9, %ymm14, %ymm4
vpxor %ymm5, %ymm0, %ymm0
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kD_12_7
.p2align 4
kD_12_7:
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
vpsrlq $63, %ymm2, %ymm15
vpaddq %ymm2, %ymm2, %ymm11
vpsrlq $63, %ymm3, %ymm13
vpaddq %ymm3, %ymm3, %ymm14
vpxor %ymm0, %ymm15, %ymm10
vpxor %ymm1, %ymm13, %ymm15
vpsrlq $63, %ymm1, %ymm12
vpxor %ymm11, %ymm10, %ymm13
vpxor %ymm14, %ymm15, %ymm10
vpxor %ymm4, %ymm12, %ymm11
vpaddq %ymm1, %ymm1, %ymm12
vpxor %ymm12, %ymm11, %ymm11
vpsrlq $63, %ymm4, %ymm12
vpxor 192(%rdi), %ymm13, %ymm14
vpaddq %ymm4, %ymm4, %ymm15
vpxor %ymm2, %ymm12, %ymm12
vpxor 384(%rdi), %ymm10, %ymm4
vpxor 0(%rdi), %ymm11, %ymm1
vpxor %ymm15, %ymm12, %ymm12
vpsrlq $63, %ymm0, %ymm15
vpxor %ymm3, %ymm15, %ymm15
vpaddq %ymm0, %ymm0, %ymm0
vpxor 576(%rdi), %ymm12, %ymm2
vpxor %ymm0, %ymm15, %ymm15
vpshufb kb_b2(%rip), %ymm14, %ymm14
vpsllq $15, %ymm4, %ymm0
vpsllq $36, %ymm1, %ymm3
vpsrlq $28, %ymm1, %ymm1
vpor %ymm3, %ymm1, %ymm1
vpsrlq $49, %ymm4, %ymm3
vpor %ymm0, %ymm3, %ymm4
vpxor %ymm9, %ymm15, %ymm9
vpsllq $57, %ymm2, %ymm0
vpsrlq $7, %ymm2, %ymm2
vpor %ymm0, %ymm2, %ymm0
vpsllq $50, %ymm9, %ymm3
vpsrlq $14, %ymm9, %ymm9
vpor %ymm3, %ymm9, %ymm2
vpandn %ymm0, %ymm4, %ymm3
vpandn %ymm4, %ymm14, %ymm9
vpxor %ymm1, %ymm9, %ymm9
vpxor (%rdx), %ymm9, %ymm9
vmovdqu %ymm9, 0(%rsi)
vpxor %ymm14, %ymm3, %ymm9
vmovdqu %ymm9, 32(%rsi)
vpxor 288(%rdi), %ymm15, %ymm9
vpandn %ymm2, %ymm0, %ymm3
vpxor %ymm4, %ymm3, %ymm4
vmovdqu %ymm4, 64(%rsi)
vpandn %ymm14, %ymm1, %ymm14
vpandn %ymm1, %ymm2, %ymm1
vpxor 320(%rdi), %ymm11, %ymm4
vpxor %ymm0, %ymm1, %ymm0
vpxor %ymm2, %ymm14, %ymm14
vpxor 512(%rdi), %ymm13, %ymm3
vpxor 96(%rdi), %ymm12, %ymm2
vmovdqu %ymm0, 96(%rsi)
vmovdqu %ymm14, 128(%rsi)
vpxor %ymm7, %ymm10, %ymm14
vpsllq $33, %ymm14, %ymm1
vpsrlq $31, %ymm14, %ymm14
vpshufb kb_b7(%rip), %ymm9, %ymm7
vpor %ymm1, %ymm14, %ymm14
vpsllq $39, %ymm4, %ymm0
vpsrlq $25, %ymm4, %ymm9
vpor %ymm0, %ymm9, %ymm0
vpsllq $17, %ymm3, %ymm4
vpsrlq $47, %ymm3, %ymm3
vpor %ymm4, %ymm3, %ymm3
vpandn %ymm2, %ymm14, %ymm4
vpxor %ymm3, %ymm4, %ymm1
vpandn %ymm14, %ymm3, %ymm9
vmovdqu %ymm1, 256(%rsi)
vpxor %ymm0, %ymm9, %ymm4
vpandn %ymm3, %ymm0, %ymm3
vmovdqu %ymm4, 224(%rsi)
vpandn %ymm0, %ymm7, %ymm1
vpxor %ymm7, %ymm3, %ymm4
vpandn %ymm7, %ymm2, %ymm7
vpxor %ymm2, %ymm1, %ymm9
vmovdqu %ymm4, 192(%rsi)
vpxor %ymm14, %ymm7, %ymm14
vmovdqu %ymm9, 160(%rsi)
vpxor 224(%rdi), %ymm10, %ymm0
vpxor 416(%rdi), %ymm12, %ymm7
vpxor 32(%rdi), %ymm13, %ymm9
vmovdqu %ymm14, 288(%rsi)
vpxor 608(%rdi), %ymm15, %ymm14
vpsllq $42, %ymm0, %ymm3
vpsrlq $22, %ymm0, %ymm1
vpor %ymm3, %ymm1, %ymm4
vpsllq $61, %ymm7, %ymm0
vpsrlq $3, %ymm7, %ymm7
vpor %ymm0, %ymm7, %ymm2
vpsllq $37, %ymm9, %ymm0
vpsrlq $27, %ymm9, %ymm3
vpor %ymm0, %ymm3, %ymm9
vpxor %ymm5, %ymm11, %ymm3
vpsllq $44, %ymm14, %ymm1
vpsrlq $20, %ymm14, %ymm14
vpor %ymm1, %ymm14, %ymm14
vpsllq $54, %ymm3, %ymm5
vpsrlq $10, %ymm3, %ymm0
vpandn %ymm2, %ymm4, %ymm1
vpor %ymm5, %ymm0, %ymm0
vpxor %ymm9, %ymm1, %ymm3
vpandn %ymm14, %ymm2, %ymm5
vpandn %ymm4, %ymm9, %ymm1
vmovdqu %ymm3, 320(%rsi)
vpxor 128(%rdi), %ymm15, %ymm3
vpxor %ymm4, %ymm5, %ymm5
vpandn %ymm9, %ymm0, %ymm4
vpandn %ymm0, %ymm14, %ymm9
vpxor %ymm2, %ymm9, %ymm9
vpxor %ymm14, %ymm4, %ymm14
vmovdqu %ymm5, 352(%rsi)
vpxor 160(%rdi), %ymm11, %ymm7
vpxor %ymm0, %ymm1, %ymm5
vmovdqu %ymm9, 384(%rsi)
vpxor 352(%rdi), %ymm13, %ymm1
vmovdqu %ymm14, 416(%rsi)
vpxor 544(%rdi), %ymm10, %ymm9
vmovdqu %ymm5, 448(%rsi)
vpsllq $63, %ymm3, %ymm14
vpsrlq $1, %ymm3, %ymm2
vpxor %ymm8, %ymm12, %ymm5
vpshufb kb_b1(%rip), %ymm7, %ymm8
vpor %ymm14, %ymm2, %ymm14
vpsllq $28, %ymm5, %ymm4
vpsrlq $36, %ymm5, %ymm7
vpor %ymm4, %ymm7, %ymm4
vpsllq $46, %ymm1, %ymm2
vpsrlq $18, %ymm1, %ymm3
vpor %ymm2, %ymm3, %ymm2
vpsllq $51, %ymm9, %ymm7
vpsrlq $13, %ymm9, %ymm5
vpor %ymm7, %ymm5, %ymm3
vpandn %ymm14, %ymm4, %ymm0
vpandn %ymm4, %ymm3, %ymm1
vpxor %ymm3, %ymm0, %ymm0
vpandn %ymm3, %ymm2, %ymm9
vpxor %ymm2, %ymm1, %ymm5
vmovdqu %ymm0, 576(%rsi)
vmovdqu %ymm5, 544(%rsi)
vpandn %ymm2, %ymm8, %ymm2
vpxor %ymm8, %ymm9, %ymm9
vpandn %ymm8, %ymm14, %ymm7
vpxor %ymm14, %ymm2, %ymm14
vpxor %ymm4, %ymm7, %ymm7
vmovdqu %ymm9, 512(%rsi)
vmovdqu %ymm14, 480(%rsi)
vpxor 64(%rsi), %ymm5, %ymm4
vpxor 0(%rsi), %ymm14, %ymm14
vpxor 96(%rsi), %ymm0, %ymm2
vpxor 32(%rsi), %ymm9, %ymm1
vmovdqu %ymm7, 608(%rsi)
vpxor 128(%rsi), %ymm7, %ymm3
vpxor 64(%rdi), %ymm10, %ymm10
vpxor 224(%rsi), %ymm4, %ymm8
vpxor 160(%rsi), %ymm14, %ymm14
vpxor 256(%rsi), %ymm2, %ymm4
vpxor 192(%rsi), %ymm1, %ymm5
vpxor 256(%rdi), %ymm12, %ymm12
vpxor 288(%rsi), %ymm3, %ymm3
vpsllq $34, %ymm10, %ymm0
vpsrlq $30, %ymm10, %ymm10
vpor %ymm0, %ymm10, %ymm10
vpxor 384(%rsi), %ymm8, %ymm1
vpxor 320(%rsi), %ymm14, %ymm14
vpxor 416(%rsi), %ymm4, %ymm9
vpxor 352(%rsi), %ymm5, %ymm4
vpxor 448(%rdi), %ymm15, %ymm15
vpsllq $27, %ymm12, %ymm2
vpsrlq $37, %ymm12, %ymm12
vpxor 448(%rsi), %ymm3, %ymm5
vpxor 480(%rdi), %ymm11, %ymm11
vpxor %ymm6, %ymm13, %ymm13
vpor %ymm2, %ymm12, %ymm12
vpsllq $38, %ymm13, %ymm3
vpsrlq $26, %ymm13, %ymm13
vpor %ymm3, %ymm13, %ymm13
vpsllq $11, %ymm15, %ymm7
vpsrlq $53, %ymm15, %ymm15
vpsllq $13, %ymm11, %ymm3
vpor %ymm7, %ymm15, %ymm15
vpsrlq $51, %ymm11, %ymm11
vpandn %ymm10, %ymm13, %ymm2
vpor %ymm3, %ymm11, %ymm11
vpandn %ymm15, %ymm12, %ymm7
vpandn %ymm12, %ymm10, %ymm6
vpxor %ymm10, %ymm7, %ymm10
vpandn %ymm13, %ymm11, %ymm0
vpxor %ymm13, %ymm6, %ymm13
vpxor %ymm11, %ymm2, %ymm8
vpxor %ymm15, %ymm0, %ymm6
vpxor %ymm10, %ymm14, %ymm14
vpandn %ymm11, %ymm15, %ymm15
vpxor %ymm8, %ymm9, %ymm11
vpxor %ymm6, %ymm1, %ymm7
vpxor %ymm12, %ymm15, %ymm12
vpxor %ymm13, %ymm5, %ymm15
vpsrlq $63, %ymm7, %ymm9
vpaddq %ymm7, %ymm7, %ymm1
vpxor %ymm12, %ymm4, %ymm5
vpsrlq $63, %ymm11, %ymm4
vpxor %ymm14, %ymm9, %ymm0
vpxor %ymm5, %ymm4, %ymm3
vpsrlq $63, %ymm5, %ymm4
vpaddq %ymm5, %ymm5, %ymm9
vpxor %ymm1, %ymm0, %ymm5
vpxor %ymm15, %ymm4, %ymm0
vpaddq %ymm11, %ymm11, %ymm2
vpsrlq $63, %ymm15, %ymm1
vpxor %ymm2, %ymm3, %ymm2
vpxor %ymm9, %ymm0, %ymm9
vpxor %ymm7, %ymm1, %ymm3
vpxor 192(%rsi), %ymm5, %ymm7
vpaddq %ymm15, %ymm15, %ymm15
vpxor 384(%rsi), %ymm2, %ymm0
vpxor 0(%rsi), %ymm9, %ymm4
vpxor %ymm15, %ymm3, %ymm15
vpsrlq $63, %ymm14, %ymm1
vpxor %ymm11, %ymm1, %ymm11
vpaddq %ymm14, %ymm14, %ymm14
vpxor 576(%rsi), %ymm15, %ymm3
vpxor %ymm14, %ymm11, %ymm14
vpshufb kb_b1(%rip), %ymm7, %ymm11
vpsllq $7, %ymm0, %ymm1
vpsllq $28, %ymm4, %ymm7
vpsrlq $36, %ymm4, %ymm4
vpor %ymm7, %ymm4, %ymm4
vpsrlq $57, %ymm0, %ymm7
vpor %ymm1, %ymm7, %ymm0
vpxor %ymm13, %ymm14, %ymm13
vpsllq $49, %ymm3, %ymm7
vpsrlq $15, %ymm3, %ymm1
vpor %ymm7, %ymm1, %ymm1
vpsllq $42, %ymm13, %ymm7
vpsrlq $22, %ymm13, %ymm13
vpor %ymm7, %ymm13, %ymm13
vpandn %ymm1, %ymm0, %ymm3
vpandn %ymm0, %ymm11, %ymm7
vpxor %ymm4, %ymm7, %ymm7
vpxor 32(%rdx), %ymm7, %ymm7
vmovdqu %ymm7, 0(%rdi)
vpxor %ymm11, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rdi)
vpandn %ymm11, %ymm4, %ymm11
vpandn %ymm4, %ymm13, %ymm4
vpxor 96(%rsi), %ymm15, %ymm3
vpandn %ymm13, %ymm1, %ymm7
vpxor %ymm0, %ymm7, %ymm0
vpxor %ymm1, %ymm4, %ymm1
vpxor %ymm13, %ymm11, %ymm13
vpxor 288(%rsi), %ymm14, %ymm11
vmovdqu %ymm0, 64(%rdi)
vpxor 320(%rsi), %ymm9, %ymm0
vmovdqu %ymm1, 96(%rdi)
vpxor 512(%rsi), %ymm5, %ymm7
vmovdqu %ymm13, 128(%rdi)
vpxor %ymm6, %ymm2, %ymm13
vpshufb kb_b7(%rip), %ymm3, %ymm4
vpsllq $25, %ymm13, %ymm1
vpsrlq $39, %ymm13, %ymm13
vpshufb kb_b6(%rip), %ymm11, %ymm11
vpor %ymm1, %ymm13, %ymm13
vpsllq $31, %ymm0, %ymm1
vpsrlq $33, %ymm0, %ymm0
vpor %ymm1, %ymm0, %ymm1
vpsllq $9, %ymm7, %ymm3
vpsrlq $55, %ymm7, %ymm0
vpor %ymm3, %ymm0, %ymm6
vpandn %ymm6, %ymm1, %ymm3
vpandn %ymm13, %ymm6, %ymm0
vpandn %ymm1, %ymm11, %ymm7
vpxor %ymm1, %ymm0, %ymm0
vmovdqu %ymm0, 224(%rdi)
vpxor %ymm4, %ymm7, %ymm1
vpxor %ymm11, %ymm3, %ymm7
vpandn %ymm11, %ymm4, %ymm11
vpandn %ymm4, %ymm13, %ymm3
vpxor %ymm6, %ymm3, %ymm3
vpxor %ymm13, %ymm11, %ymm11
vmovdqu %ymm1, 160(%rdi)
vpxor 32(%rsi), %ymm5, %ymm13
vmovdqu %ymm7, 192(%rdi)
vpxor 224(%rsi), %ymm2, %ymm0
vmovdqu %ymm3, 256(%rdi)
vpxor 416(%rsi), %ymm15, %ymm3
vmovdqu %ymm11, 288(%rdi)
vpxor 608(%rsi), %ymm14, %ymm11
vpsllq $29, %ymm13, %ymm1
vpsrlq $35, %ymm13, %ymm13
vpor %ymm1, %ymm13, %ymm13
vpxor %ymm10, %ymm9, %ymm10
vpsllq $34, %ymm0, %ymm6
vpsrlq $30, %ymm0, %ymm7
vpor %ymm6, %ymm7, %ymm6
vpsllq $53, %ymm3, %ymm4
vpsrlq $11, %ymm3, %ymm7
vpor %ymm4, %ymm7, %ymm3
vpsllq $36, %ymm11, %ymm4
vpsrlq $28, %ymm11, %ymm11
vpor %ymm4, %ymm11, %ymm11
vpsllq $46, %ymm10, %ymm4
vpsrlq $18, %ymm10, %ymm10
vpandn %ymm3, %ymm6, %ymm7
vpor %ymm4, %ymm10, %ymm10
vpxor %ymm13, %ymm7, %ymm4
vpandn %ymm11, %ymm3, %ymm1
vpandn %ymm6, %ymm13, %ymm7
vpxor %ymm6, %ymm1, %ymm0
vmovdqu %ymm4, 320(%rdi)
vpxor 128(%rsi), %ymm14, %ymm6
vpandn %ymm13, %ymm10, %ymm13
vpxor %ymm10, %ymm7, %ymm4
vmovdqu %ymm0, 352(%rdi)
vpandn %ymm10, %ymm11, %ymm10
vpxor %ymm11, %ymm13, %ymm11
vpxor %ymm3, %ymm10, %ymm10
vpxor 160(%rsi), %ymm9, %ymm13
vmovdqu %ymm11, 416(%rdi)
vmovdqu %ymm10, 384(%rdi)
vpxor 352(%rsi), %ymm5, %ymm11
vpxor 544(%rsi), %ymm2, %ymm10
vmovdqu %ymm4, 448(%rdi)
vpsllq $55, %ymm6, %ymm4
vpxor %ymm8, %ymm15, %ymm8
vpsrlq $9, %ymm6, %ymm1
vpor %ymm4, %ymm1, %ymm0
vpsllq $20, %ymm8, %ymm1
vpsrlq $44, %ymm8, %ymm3
vpor %ymm1, %ymm3, %ymm8
vpsllq $38, %ymm11, %ymm4
vpsrlq $26, %ymm11, %ymm11
vpor %ymm4, %ymm11, %ymm11
vpsllq $43, %ymm10, %ymm6
vpsrlq $21, %ymm10, %ymm10
vpor %ymm6, %ymm10, %ymm10
vpandn %ymm11, %ymm13, %ymm6
vpandn %ymm0, %ymm8, %ymm4
vpandn %ymm13, %ymm0, %ymm3
vpxor %ymm0, %ymm6, %ymm6
vpxor %ymm10, %ymm4, %ymm0
vpxor %ymm8, %ymm3, %ymm4
vpandn %ymm8, %ymm10, %ymm3
vpandn %ymm10, %ymm11, %ymm10
vpxor %ymm11, %ymm3, %ymm11
vmovdqu %ymm6, 480(%rdi)
vpxor 0(%rdi), %ymm6, %ymm1
vpxor %ymm13, %ymm10, %ymm10
vmovdqu %ymm11, 544(%rdi)
vpxor 32(%rdi), %ymm10, %ymm13
vmovdqu %ymm10, 512(%rdi)
vpxor 64(%rdi), %ymm11, %ymm11
vpxor 96(%rdi), %ymm0, %ymm10
vpxor 128(%rdi), %ymm4, %ymm7
vmovdqu %ymm0, 576(%rdi)
vmovdqu %ymm4, 608(%rdi)
vpxor 64(%rsi), %ymm2, %ymm4
vpxor 160(%rdi), %ymm1, %ymm8
vpxor 192(%rdi), %ymm13, %ymm13
vpxor 224(%rdi), %ymm11, %ymm11
vpxor 256(%rdi), %ymm10, %ymm10
vpxor 288(%rdi), %ymm7, %ymm2
vpxor 256(%rsi), %ymm15, %ymm15
vpsllq $26, %ymm4, %ymm1
vpsrlq $38, %ymm4, %ymm7
vpor %ymm1, %ymm7, %ymm0
vpxor 320(%rdi), %ymm8, %ymm1
vpxor 352(%rdi), %ymm13, %ymm13
vpxor 448(%rsi), %ymm14, %ymm14
vpxor 384(%rdi), %ymm11, %ymm11
vpxor 416(%rdi), %ymm10, %ymm10
vpxor 448(%rdi), %ymm2, %ymm4
vpxor 480(%rsi), %ymm9, %ymm6
vpxor %ymm12, %ymm5, %ymm12
vpsllq $19, %ymm15, %ymm8
vpsllq $30, %ymm12, %ymm3
vpsrlq $45, %ymm15, %ymm15
vpor %ymm8, %ymm15, %ymm15
vpsrlq $34, %ymm12, %ymm12
vpor %ymm3, %ymm12, %ymm12
vpsllq $3, %ymm14, %ymm3
vpsrlq $61, %ymm14, %ymm14
vpor %ymm3, %ymm14, %ymm14
vpsllq $5, %ymm6, %ymm5
vpsrlq $59, %ymm6, %ymm7
vpandn %ymm14, %ymm15, %ymm8
vpandn %ymm0, %ymm12, %ymm9
vpor %ymm5, %ymm7, %ymm2
vpxor %ymm0, %ymm8, %ymm5
vpandn %ymm15, %ymm0, %ymm6
vpxor %ymm2, %ymm9, %ymm8
vpxor %ymm12, %ymm6, %ymm9
vpandn %ymm12, %ymm2, %ymm12
vpandn %ymm2, %ymm14, %ymm7
vpxor %ymm15, %ymm7, %ymm6
vpxor %ymm14, %ymm12, %ymm7
vpxor %ymm5, %ymm1, %ymm0
vpxor %ymm8, %ymm10, %ymm3
vpxor %ymm6, %ymm13, %ymm1
vpxor %ymm7, %ymm11, %ymm2
vpxor %ymm9, %ymm4, %ymm4
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kD_20_7
.p2align 4
kD_20_7:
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
vpsrlq $63, %ymm2, %ymm15
vpaddq %ymm2, %ymm2, %ymm11
vpsrlq $63, %ymm3, %ymm14
vpaddq %ymm1, %ymm1, %ymm12
vpxor %ymm0, %ymm15, %ymm10
vpxor %ymm1, %ymm14, %ymm15
vpsrlq $63, %ymm1, %ymm13
vpaddq %ymm3, %ymm3, %ymm14
vpxor %ymm11, %ymm10, %ymm11
vpxor %ymm14, %ymm15, %ymm15
vpxor %ymm4, %ymm13, %ymm13
vpsrlq $63, %ymm4, %ymm10
vpxor %ymm12, %ymm13, %ymm14
vpxor %ymm2, %ymm10, %ymm13
vpxor 192(%rdi), %ymm11, %ymm10
vpxor 384(%rdi), %ymm15, %ymm12
vpaddq %ymm4, %ymm4, %ymm1
vpxor 0(%rdi), %ymm14, %ymm4
vpxor %ymm1, %ymm13, %ymm13
vpsrlq $63, %ymm0, %ymm2
vpxor %ymm3, %ymm2, %ymm1
vpaddq %ymm0, %ymm0, %ymm3
vpxor 576(%rdi), %ymm13, %ymm2
vpxor %ymm3, %ymm1, %ymm3
vpxor %ymm9, %ymm3, %ymm1
vpsrlq $14, %ymm1, %ymm9
vpsllq $36, %ymm4, %ymm0
vpsrlq $28, %ymm4, %ymm4
vpor %ymm0, %ymm4, %ymm4
vpshufb kb_b2(%rip), %ymm10, %ymm10
vpsllq $15, %ymm12, %ymm0
vpsrlq $49, %ymm12, %ymm12
vpor %ymm0, %ymm12, %ymm12
vpsllq $57, %ymm2, %ymm0
vpsrlq $7, %ymm2, %ymm2
vpor %ymm0, %ymm2, %ymm2
vpsllq $50, %ymm1, %ymm1
vpor %ymm1, %ymm9, %ymm9
vpxor 288(%rdi), %ymm3, %ymm0
vpandn %ymm12, %ymm10, %ymm1
vpxor %ymm4, %ymm1, %ymm1
vpxor (%rdx), %ymm1, %ymm1
vmovdqu %ymm1, 0(%rsi)
vpandn %ymm2, %ymm12, %ymm1
vpxor %ymm10, %ymm1, %ymm1
vmovdqu %ymm1, 32(%rsi)
vpandn %ymm9, %ymm2, %ymm1
vpxor %ymm12, %ymm1, %ymm12
vmovdqu %ymm12, 64(%rsi)
vpshufb kb_b7(%rip), %ymm0, %ymm12
vpxor %ymm7, %ymm15, %ymm1
vpxor 512(%rdi), %ymm11, %ymm0
vpandn %ymm4, %ymm9, %ymm7
vpxor %ymm2, %ymm7, %ymm7
vpandn %ymm10, %ymm4, %ymm10
vpxor 320(%rdi), %ymm14, %ymm4
vmovdqu %ymm7, 96(%rsi)
vpxor %ymm9, %ymm10, %ymm10
vpxor 96(%rdi), %ymm13, %ymm7
vpsrlq $31, %ymm1, %ymm9
vmovdqu %ymm10, 128(%rsi)
vpsllq $33, %ymm1, %ymm10
vpor %ymm10, %ymm9, %ymm10
vpsllq $17, %ymm0, %ymm1
vpsrlq $47, %ymm0, %ymm9
vpor %ymm1, %ymm9, %ymm9
vpsrlq $25, %ymm4, %ymm0
vpsllq $39, %ymm4, %ymm1
vpor %ymm1, %ymm0, %ymm1
vpxor 32(%rdi), %ymm11, %ymm2
vpandn %ymm10, %ymm9, %ymm0
vpandn %ymm1, %ymm12, %ymm4
vpxor %ymm7, %ymm4, %ymm4
vmovdqu %ymm4, 160(%rsi)
vpandn %ymm9, %ymm1, %ymm4
vpxor %ymm1, %ymm0, %ymm0
vmovdqu %ymm0, 224(%rsi)
vpxor 416(%rdi), %ymm13, %ymm1
vpxor %ymm12, %ymm4, %ymm0
vmovdqu %ymm0, 192(%rsi)
vpxor 608(%rdi), %ymm3, %ymm0
vpandn %ymm7, %ymm10, %ymm4
vpandn %ymm12, %ymm7, %ymm12
vpxor %ymm9, %ymm4, %ymm4
vpxor %ymm10, %ymm12, %ymm12
vpxor 224(%rdi), %ymm15, %ymm10
vmovdqu %ymm4, 256(%rsi)
vpxor %ymm5, %ymm14, %ymm9
vmovdqu %ymm12, 288(%rsi)
vpsllq $54, %ymm9, %ymm12
vpsrlq $10, %ymm9, %ymm4
vpor %ymm12, %ymm4, %ymm12
vpsllq $37, %ymm2, %ymm9
vpsrlq $27, %ymm2, %ymm2
vpor %ymm9, %ymm2, %ymm2
vpsllq $61, %ymm1, %ymm7
vpsrlq $3, %ymm1, %ymm1
vpor %ymm7, %ymm1, %ymm5
vpsllq $44, %ymm0, %ymm7
vpsrlq $20, %ymm0, %ymm9
vpor %ymm7, %ymm9, %ymm0
vpsllq $42, %ymm10, %ymm9
vpsrlq $22, %ymm10, %ymm10
vpor %ymm9, %ymm10, %ymm10
vpxor 160(%rdi), %ymm14, %ymm7
vpxor 128(%rdi), %ymm3, %ymm9
vpandn %ymm12, %ymm0, %ymm4
vpandn %ymm5, %ymm10, %ymm1
vpxor %ymm2, %ymm1, %ymm1
vmovdqu %ymm1, 320(%rsi)
vpandn %ymm0, %ymm5, %ymm1
vpxor %ymm5, %ymm4, %ymm5
vmovdqu %ymm5, 384(%rsi)
vpxor 352(%rdi), %ymm11, %ymm5
vpxor %ymm10, %ymm1, %ymm1
vmovdqu %ymm1, 352(%rsi)
vpxor 544(%rdi), %ymm15, %ymm1
vpandn %ymm2, %ymm12, %ymm4
vpandn %ymm10, %ymm2, %ymm10
vpxor %ymm0, %ymm4, %ymm4
vpxor %ymm8, %ymm13, %ymm8
vpxor %ymm12, %ymm10, %ymm10
vpsllq $28, %ymm8, %ymm12
vmovdqu %ymm4, 416(%rsi)
vpsrlq $36, %ymm8, %ymm8
vpshufb kb_b1(%rip), %ymm7, %ymm0
vpor %ymm12, %ymm8, %ymm12
vpsllq $63, %ymm9, %ymm7
vpsrlq $1, %ymm9, %ymm2
vmovdqu %ymm10, 448(%rsi)
vpor %ymm7, %ymm2, %ymm10
vpsrlq $18, %ymm5, %ymm4
vpsllq $46, %ymm5, %ymm7
vpandn %ymm10, %ymm12, %ymm5
vpor %ymm7, %ymm4, %ymm7
vpsrlq $13, %ymm1, %ymm9
vpsllq $51, %ymm1, %ymm2
vpor %ymm2, %ymm9, %ymm8
vpandn %ymm12, %ymm8, %ymm1
vpxor %ymm8, %ymm5, %ymm5
vpandn %ymm8, %ymm7, %ymm2
vpxor %ymm7, %ymm1, %ymm4
vpandn %ymm7, %ymm0, %ymm9
vpxor %ymm0, %ymm2, %ymm1
vpandn %ymm0, %ymm10, %ymm0
vmovdqu %ymm5, 576(%rsi)
vpxor %ymm10, %ymm9, %ymm10
vpxor 64(%rsi), %ymm4, %ymm9
vpxor %ymm12, %ymm0, %ymm12
vpxor 96(%rsi), %ymm5, %ymm0
vmovdqu %ymm4, 544(%rsi)
vpxor 0(%rsi), %ymm10, %ymm7
vpxor 32(%rsi), %ymm1, %ymm5
vmovdqu %ymm1, 512(%rsi)
vpxor 128(%rsi), %ymm12, %ymm4
vmovdqu %ymm12, 608(%rsi)
vmovdqu %ymm10, 480(%rsi)
vpxor 256(%rdi), %ymm13, %ymm12
vpxor 448(%rdi), %ymm3, %ymm10
vpxor 64(%rdi), %ymm15, %ymm15
vpxor 224(%rsi), %ymm9, %ymm13
vpxor 256(%rsi), %ymm0, %ymm1
vpxor 160(%rsi), %ymm7, %ymm7
vpxor 192(%rsi), %ymm5, %ymm2
vpxor 480(%rdi), %ymm14, %ymm14
vpxor 288(%rsi), %ymm4, %ymm4
vpsrlq $53, %ymm10, %ymm8
vpsllq $11, %ymm10, %ymm10
vpor %ymm10, %ymm8, %ymm10
vpsrlq $37, %ymm12, %ymm5
vpsllq $27, %ymm12, %ymm12
vpor %ymm12, %ymm5, %ymm12
vpsrlq $30, %ymm15, %ymm3
vpsllq $34, %ymm15, %ymm15
vpor %ymm15, %ymm3, %ymm15
vpxor 384(%rsi), %ymm13, %ymm13
vpxor 416(%rsi), %ymm1, %ymm8
vpxor 320(%rsi), %ymm7, %ymm0
vpxor 352(%rsi), %ymm2, %ymm3
vpxor %ymm6, %ymm11, %ymm11
vpsllq $38, %ymm11, %ymm7
vpsrlq $26, %ymm11, %ymm11
vpxor 448(%rsi), %ymm4, %ymm6
vpandn %ymm10, %ymm12, %ymm2
vpor %ymm7, %ymm11, %ymm11
vpsrlq $51, %ymm14, %ymm9
vpsllq $13, %ymm14, %ymm14
vpxor %ymm15, %ymm2, %ymm4
vpor %ymm14, %ymm9, %ymm14
vpandn %ymm12, %ymm15, %ymm1
vpandn %ymm15, %ymm11, %ymm15
vpandn %ymm11, %ymm14, %ymm5
vpxor %ymm11, %ymm1, %ymm11
vpxor %ymm14, %ymm15, %ymm15
vpandn %ymm14, %ymm10, %ymm14
vpxor %ymm10, %ymm5, %ymm10
vpxor %ymm12, %ymm14, %ymm14
vpxor %ymm10, %ymm13, %ymm9
vpxor %ymm15, %ymm8, %ymm12
vpsrlq $63, %ymm9, %ymm13
vpxor %ymm4, %ymm0, %ymm5
vpaddq %ymm9, %ymm9, %ymm0
vpxor %ymm14, %ymm3, %ymm1
vpxor %ymm5, %ymm13, %ymm13
vpxor %ymm11, %ymm6, %ymm2
vpsrlq $63, %ymm12, %ymm8
vpaddq %ymm12, %ymm12, %ymm7
vpxor %ymm0, %ymm13, %ymm13
vpxor %ymm1, %ymm8, %ymm0
vpaddq %ymm1, %ymm1, %ymm6
vpsrlq $63, %ymm1, %ymm1
vpxor %ymm7, %ymm0, %ymm0
vpxor %ymm2, %ymm1, %ymm1
vpsrlq $63, %ymm2, %ymm8
vpaddq %ymm2, %ymm2, %ymm2
vpxor %ymm6, %ymm1, %ymm6
vpxor %ymm9, %ymm8, %ymm8
vpxor 192(%rsi), %ymm13, %ymm3
vpxor 384(%rsi), %ymm0, %ymm1
vpxor %ymm2, %ymm8, %ymm8
vpxor 0(%rsi), %ymm6, %ymm7
vpsrlq $63, %ymm5, %ymm9
vpxor %ymm12, %ymm9, %ymm12
vpaddq %ymm5, %ymm5, %ymm2
vpxor 576(%rsi), %ymm8, %ymm5
vpxor %ymm2, %ymm12, %ymm12
vpxor %ymm11, %ymm12, %ymm11
vpsllq $42, %ymm11, %ymm2
vpsllq $28, %ymm7, %ymm9
vpsrlq $36, %ymm7, %ymm7
vpor %ymm9, %ymm7, %ymm9
vpshufb kb_b1(%rip), %ymm3, %ymm3
vpsllq $7, %ymm1, %ymm7
vpsrlq $57, %ymm1, %ymm1
vpor %ymm7, %ymm1, %ymm1
vpsllq $49, %ymm5, %ymm7
vpsrlq $15, %ymm5, %ymm5
vpor %ymm7, %ymm5, %ymm7
vpsrlq $22, %ymm11, %ymm11
vpor %ymm2, %ymm11, %ymm11
vpxor 96(%rsi), %ymm8, %ymm2
vpandn %ymm1, %ymm3, %ymm5
vpxor %ymm9, %ymm5, %ymm5
vpxor 32(%rdx), %ymm5, %ymm5
vmovdqu %ymm5, 0(%rdi)
vpandn %ymm7, %ymm1, %ymm5
vpxor %ymm3, %ymm5, %ymm5
vmovdqu %ymm5, 32(%rdi)
vpandn %ymm11, %ymm7, %ymm5
vpxor %ymm1, %ymm5, %ymm5
vmovdqu %ymm5, 64(%rdi)
vpshufb kb_b7(%rip), %ymm2, %ymm2
vpandn %ymm3, %ymm9, %ymm1
vpandn %ymm9, %ymm11, %ymm9
vpxor 288(%rsi), %ymm12, %ymm3
vpxor %ymm11, %ymm1, %ymm11
vpxor %ymm7, %ymm9, %ymm5
vpxor 512(%rsi), %ymm13, %ymm9
vpxor %ymm10, %ymm0, %ymm10
vmovdqu %ymm5, 96(%rdi)
vpxor 320(%rsi), %ymm6, %ymm5
vpsllq $25, %ymm10, %ymm1
vmovdqu %ymm11, 128(%rdi)
vpsrlq $39, %ymm10, %ymm10
vpor %ymm1, %ymm10, %ymm11
vpshufb kb_b6(%rip), %ymm3, %ymm10
vpsrlq $55, %ymm9, %ymm7
vpsllq $9, %ymm9, %ymm1
vpor %ymm1, %ymm7, %ymm1
vpsrlq $33, %ymm5, %ymm9
vpsllq $31, %ymm5, %ymm3
vpandn %ymm2, %ymm11, %ymm7
vpor %ymm3, %ymm9, %ymm3
vpxor %ymm1, %ymm7, %ymm9
vpxor 224(%rsi), %ymm0, %ymm5
vmovdqu %ymm9, 256(%rdi)
vpandn %ymm11, %ymm1, %ymm9
vpandn %ymm3, %ymm10, %ymm7
vpxor %ymm2, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rdi)
vpandn %ymm1, %ymm3, %ymm7
vpxor %ymm3, %ymm9, %ymm3
vpandn %ymm10, %ymm2, %ymm2
vpxor 416(%rsi), %ymm8, %ymm1
vpxor %ymm10, %ymm7, %ymm10
vpxor %ymm11, %ymm2, %ymm11
vmovdqu %ymm3, 224(%rdi)
vpxor 32(%rsi), %ymm13, %ymm7
vpsrlq $30, %ymm5, %ymm2
vmovdqu %ymm10, 192(%rdi)
vpxor 608(%rsi), %ymm12, %ymm10
vpxor %ymm4, %ymm6, %ymm9
vpsllq $34, %ymm5, %ymm5
vmovdqu %ymm11, 288(%rdi)
vpor %ymm5, %ymm2, %ymm11
vpsllq $46, %ymm9, %ymm5
vpsrlq $18, %ymm9, %ymm4
vpor %ymm5, %ymm4, %ymm3
vpsllq $53, %ymm1, %ymm5
vpsrlq $11, %ymm1, %ymm2
vpor %ymm5, %ymm2, %ymm5
vpsllq $29, %ymm7, %ymm1
vpsrlq $35, %ymm7, %ymm2
vpor %ymm1, %ymm2, %ymm2
vpsrlq $28, %ymm10, %ymm9
vpsllq $36, %ymm10, %ymm10
vpandn %ymm5, %ymm11, %ymm7
vpor %ymm10, %ymm9, %ymm10
vpxor 128(%rsi), %ymm12, %ymm9
vpxor 352(%rsi), %ymm13, %ymm4
vpxor %ymm2, %ymm7, %ymm1
vmovdqu %ymm1, 320(%rdi)
vpxor 160(%rsi), %ymm6, %ymm7
vpandn %ymm10, %ymm5, %ymm1
vpxor %ymm11, %ymm1, %ymm1
vmovdqu %ymm1, 352(%rdi)
vpandn %ymm3, %ymm10, %ymm1
vpxor %ymm5, %ymm1, %ymm5
vmovdqu %ymm5, 384(%rdi)
vpxor 544(%rsi), %ymm0, %ymm5
vpandn %ymm2, %ymm3, %ymm1
vpandn %ymm11, %ymm2, %ymm11
vpxor %ymm10, %ymm1, %ymm10
vpxor %ymm15, %ymm8, %ymm15
vpxor %ymm3, %ymm11, %ymm11
vpsllq $20, %ymm15, %ymm3
vpsrlq $44, %ymm15, %ymm15
vmovdqu %ymm11, 448(%rdi)
vpsrlq $9, %ymm9, %ymm11
vpsllq $55, %ymm9, %ymm9
vmovdqu %ymm10, 416(%rdi)
vpor %ymm3, %ymm15, %ymm10
vpor %ymm9, %ymm11, %ymm15
vpsrlq $26, %ymm4, %ymm11
vpsllq $38, %ymm4, %ymm3
vpor %ymm3, %ymm11, %ymm11
vpandn %ymm7, %ymm15, %ymm1
vpandn %ymm15, %ymm10, %ymm2
vpandn %ymm11, %ymm7, %ymm3
vpxor %ymm15, %ymm3, %ymm15
vpsrlq $21, %ymm5, %ymm9
vpsllq $43, %ymm5, %ymm3
vpxor %ymm10, %ymm1, %ymm5
vmovdqu %ymm15, 480(%rdi)
vpor %ymm3, %ymm9, %ymm3
vpxor 0(%rdi), %ymm15, %ymm15
vpxor 128(%rdi), %ymm5, %ymm1
vmovdqu %ymm5, 608(%rdi)
vpandn %ymm10, %ymm3, %ymm10
vpxor %ymm3, %ymm2, %ymm5
vpandn %ymm3, %ymm11, %ymm9
vpxor %ymm7, %ymm9, %ymm9
vpxor %ymm11, %ymm10, %ymm11
vpxor 96(%rdi), %ymm5, %ymm10
vmovdqu %ymm5, 576(%rdi)
vpxor 64(%rdi), %ymm11, %ymm7
vpxor 32(%rdi), %ymm9, %ymm4
vmovdqu %ymm11, 544(%rdi)
vmovdqu %ymm9, 512(%rdi)
vpxor 64(%rsi), %ymm0, %ymm11
vpxor 256(%rsi), %ymm8, %ymm3
vpxor 448(%rsi), %ymm12, %ymm12
vpxor 160(%rdi), %ymm15, %ymm15
vpxor 288(%rdi), %ymm1, %ymm1
vpxor 256(%rdi), %ymm10, %ymm10
vpxor 192(%rdi), %ymm4, %ymm8
vpxor 224(%rdi), %ymm7, %ymm9
vpxor 480(%rsi), %ymm6, %ymm5
vpsrlq $38, %ymm11, %ymm2
vpsllq $26, %ymm11, %ymm11
vpor %ymm11, %ymm2, %ymm11
vpsrlq $45, %ymm3, %ymm7
vpsllq $19, %ymm3, %ymm6
vpor %ymm6, %ymm7, %ymm7
vpsrlq $61, %ymm12, %ymm4
vpsllq $3, %ymm12, %ymm12
vpor %ymm12, %ymm4, %ymm12
vpxor 320(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm1, %ymm3
vpxor 416(%rdi), %ymm10, %ymm10
vpxor 352(%rdi), %ymm8, %ymm1
vpxor 384(%rdi), %ymm9, %ymm2
vpxor %ymm14, %ymm13, %ymm14
vpandn %ymm12, %ymm7, %ymm13
vpsllq $5, %ymm5, %ymm4
vpsrlq $59, %ymm5, %ymm8
vpxor %ymm11, %ymm13, %ymm5
vpandn %ymm7, %ymm11, %ymm13
vpor %ymm4, %ymm8, %ymm4
vpsllq $30, %ymm14, %ymm9
vpsrlq $34, %ymm14, %ymm14
vpor %ymm9, %ymm14, %ymm14
vpandn %ymm4, %ymm12, %ymm8
vpxor %ymm7, %ymm8, %ymm6
vpandn %ymm11, %ymm14, %ymm11
vpxor %ymm14, %ymm13, %ymm9
vpandn %ymm14, %ymm4, %ymm13
vpxor %ymm12, %ymm13, %ymm7
vpxor %ymm4, %ymm11, %ymm8
vpxor %ymm5, %ymm15, %ymm0
vpxor %ymm9, %ymm3, %ymm4
vpxor %ymm8, %ymm10, %ymm3
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm2, %ymm2
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kD_30_7
.p2align 4
kD_30_7:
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
vpsrlq $63, %ymm2, %ymm10
vpaddq %ymm2, %ymm2, %ymm12
vpsrlq $63, %ymm3, %ymm15
vpaddq %ymm3, %ymm3, %ymm11
vpxor %ymm0, %ymm10, %ymm13
vpxor %ymm1, %ymm15, %ymm15
vpsrlq $63, %ymm1, %ymm14
vpxor %ymm12, %ymm13, %ymm10
vpxor %ymm11, %ymm15, %ymm12
vpxor %ymm4, %ymm14, %ymm11
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm14, %ymm11, %ymm11
vpxor 192(%rdi), %ymm10, %ymm15
vpxor 384(%rdi), %ymm12, %ymm14
vpsrlq $63, %ymm4, %ymm13
vpxor %ymm2, %ymm13, %ymm13
vpaddq %ymm4, %ymm4, %ymm4
vpxor 0(%rdi), %ymm11, %ymm1
vpxor %ymm4, %ymm13, %ymm13
vpsrlq $63, %ymm0, %ymm4
vpxor %ymm3, %ymm4, %ymm4
vpaddq %ymm0, %ymm0, %ymm3
vpxor 576(%rdi), %ymm13, %ymm0
vpxor %ymm3, %ymm4, %ymm4
vpxor %ymm9, %ymm4, %ymm2
vpsllq $50, %ymm2, %ymm3
vpsllq $36, %ymm1, %ymm9
vpsrlq $28, %ymm1, %ymm1
vpor %ymm9, %ymm1, %ymm1
vpshufb kb_b2(%rip), %ymm15, %ymm15
vpsllq $15, %ymm14, %ymm9
vpsrlq $49, %ymm14, %ymm14
vpor %ymm9, %ymm14, %ymm14
vpsllq $57, %ymm0, %ymm9
vpsrlq $7, %ymm0, %ymm0
vpor %ymm9, %ymm0, %ymm9
vpsrlq $14, %ymm2, %ymm2
vpor %ymm3, %ymm2, %ymm0
vpxor 288(%rdi), %ymm4, %ymm2
vpandn %ymm14, %ymm15, %ymm3
vpxor %ymm1, %ymm3, %ymm3
vpxor (%rdx), %ymm3, %ymm3
vmovdqu %ymm3, 0(%rsi)
vpandn %ymm9, %ymm14, %ymm3
vpxor %ymm15, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rsi)
vpandn %ymm0, %ymm9, %ymm3
vpxor %ymm14, %ymm3, %ymm14
vmovdqu %ymm14, 64(%rsi)
vpshufb kb_b7(%rip), %ymm2, %ymm14
vpxor %ymm7, %ymm12, %ymm2
vpxor 512(%rdi), %ymm10, %ymm3
vpandn %ymm1, %ymm0, %ymm7
vpxor %ymm9, %ymm7, %ymm7
vpandn %ymm15, %ymm1, %ymm15
vpxor 320(%rdi), %ymm11, %ymm9
vmovdqu %ymm7, 96(%rsi)
vpxor %ymm0, %ymm15, %ymm15
vpxor 96(%rdi), %ymm13, %ymm7
vpsllq $33, %ymm2, %ymm0
vmovdqu %ymm15, 128(%rsi)
vpsrlq $31, %ymm2, %ymm15
vpxor 32(%rdi), %ymm10, %ymm2
vpor %ymm0, %ymm15, %ymm15
vpsrlq $47, %ymm3, %ymm0
vpsllq $39, %ymm9, %ymm1
vpsrlq $25, %ymm9, %ymm9
vpor %ymm1, %ymm9, %ymm9
vpsllq $17, %ymm3, %ymm3
vpor %ymm3, %ymm0, %ymm3
vpxor 608(%rdi), %ymm4, %ymm1
vpandn %ymm9, %ymm14, %ymm0
vpxor %ymm7, %ymm0, %ymm0
vmovdqu %ymm0, 160(%rsi)
vpandn %ymm3, %ymm9, %ymm0
vpxor %ymm14, %ymm0, %ymm0
vmovdqu %ymm0, 192(%rsi)
vpandn %ymm15, %ymm3, %ymm0
vpxor %ymm9, %ymm0, %ymm0
vmovdqu %ymm0, 224(%rsi)
vpxor %ymm5, %ymm11, %ymm0
vpxor 416(%rdi), %ymm13, %ymm9
vpandn %ymm7, %ymm15, %ymm5
vpandn %ymm14, %ymm7, %ymm14
vpxor %ymm3, %ymm5, %ymm5
vpxor %ymm15, %ymm14, %ymm14
vpxor 224(%rdi), %ymm12, %ymm15
vpsrlq $10, %ymm0, %ymm7
vmovdqu %ymm5, 256(%rsi)
vpsllq $54, %ymm0, %ymm0
vpsllq $44, %ymm1, %ymm5
vpor %ymm0, %ymm7, %ymm0
vmovdqu %ymm14, 288(%rsi)
vpsrlq $20, %ymm1, %ymm14
vpsllq $37, %ymm2, %ymm1
vpor %ymm5, %ymm14, %ymm14
vpsrlq $27, %ymm2, %ymm7
vpor %ymm1, %ymm7, %ymm2
vpandn %ymm0, %ymm14, %ymm3
vpandn %ymm2, %ymm0, %ymm7
vpxor %ymm14, %ymm7, %ymm1
vmovdqu %ymm1, 416(%rsi)
vpsrlq $3, %ymm9, %ymm7
vpsllq $61, %ymm9, %ymm9
vpor %ymm9, %ymm7, %ymm1
vpsllq $42, %ymm15, %ymm7
vpxor 128(%rdi), %ymm4, %ymm9
vpsrlq $22, %ymm15, %ymm15
vpor %ymm7, %ymm15, %ymm15
vpxor 160(%rdi), %ymm11, %ymm7
vpandn %ymm1, %ymm15, %ymm5
vpxor %ymm2, %ymm5, %ymm5
vmovdqu %ymm5, 320(%rsi)
vpandn %ymm14, %ymm1, %ymm14
vpxor %ymm1, %ymm3, %ymm1
vpxor %ymm8, %ymm13, %ymm8
vpxor 544(%rdi), %ymm12, %ymm3
vmovdqu %ymm1, 384(%rsi)
vpxor 352(%rdi), %ymm10, %ymm5
vpxor %ymm15, %ymm14, %ymm14
vpandn %ymm15, %ymm2, %ymm15
vpsrlq $36, %ymm8, %ymm1
vpxor %ymm0, %ymm15, %ymm15
vpsllq $28, %ymm8, %ymm2
vmovdqu %ymm14, 352(%rsi)
vpor %ymm2, %ymm1, %ymm14
vmovdqu %ymm15, 448(%rsi)
vpsrlq $1, %ymm9, %ymm15
vpsllq $63, %ymm9, %ymm2
vpshufb kb_b1(%rip), %ymm7, %ymm9
vpor %ymm2, %ymm15, %ymm15
vpandn %ymm15, %ymm14, %ymm1
vpsrlq $13, %ymm3, %ymm8
vpsllq $51, %ymm3, %ymm3
vpor %ymm3, %ymm8, %ymm7
vpsllq $46, %ymm5, %ymm0
vpsrlq $18, %ymm5, %ymm8
vpor %ymm0, %ymm8, %ymm2
vpandn %ymm14, %ymm7, %ymm3
vpxor %ymm7, %ymm1, %ymm1
vpxor %ymm2, %ymm3, %ymm0
vpandn %ymm7, %ymm2, %ymm7
vpxor 96(%rsi), %ymm1, %ymm3
vmovdqu %ymm1, 576(%rsi)
vpxor 64(%rsi), %ymm0, %ymm8
vmovdqu %ymm0, 544(%rsi)
vpandn %ymm2, %ymm9, %ymm0
vpxor %ymm9, %ymm7, %ymm5
vpandn %ymm9, %ymm15, %ymm1
vpxor 64(%rdi), %ymm12, %ymm12
vpxor %ymm15, %ymm0, %ymm15
vpxor %ymm14, %ymm1, %ymm14
vpxor 32(%rsi), %ymm5, %ymm1
vmovdqu %ymm5, 512(%rsi)
vpxor 0(%rsi), %ymm15, %ymm0
vpxor 128(%rsi), %ymm14, %ymm9
vmovdqu %ymm14, 608(%rsi)
vmovdqu %ymm15, 480(%rsi)
vpxor 480(%rdi), %ymm11, %ymm14
vpxor 256(%rdi), %ymm13, %ymm11
vpxor %ymm6, %ymm10, %ymm15
vpxor 448(%rdi), %ymm4, %ymm10
vpsrlq $26, %ymm15, %ymm13
vpsllq $38, %ymm15, %ymm15
vpor %ymm15, %ymm13, %ymm13
vpxor 256(%rsi), %ymm3, %ymm15
vpxor 224(%rsi), %ymm8, %ymm3
vpsrlq $30, %ymm12, %ymm4
vpsllq $34, %ymm12, %ymm12
vpxor 192(%rsi), %ymm1, %ymm2
vpor %ymm12, %ymm4, %ymm12
vpxor 160(%rsi), %ymm0, %ymm7
vpxor 288(%rsi), %ymm9, %ymm6
vpsllq $13, %ymm14, %ymm9
vpsrlq $51, %ymm14, %ymm14
vpsllq $11, %ymm10, %ymm1
vpor %ymm9, %ymm14, %ymm14
vpsllq $27, %ymm11, %ymm8
vpsrlq $37, %ymm11, %ymm11
vpsrlq $53, %ymm10, %ymm10
vpandn %ymm13, %ymm14, %ymm9
vpor %ymm8, %ymm11, %ymm11
vpor %ymm1, %ymm10, %ymm10
vpxor 416(%rsi), %ymm15, %ymm15
vpxor 384(%rsi), %ymm3, %ymm4
vpandn %ymm10, %ymm11, %ymm5
vpandn %ymm14, %ymm10, %ymm0
vpxor %ymm12, %ymm5, %ymm8
vpxor %ymm11, %ymm0, %ymm0
vpxor 352(%rsi), %ymm2, %ymm5
vpxor 320(%rsi), %ymm7, %ymm1
vpxor %ymm10, %ymm9, %ymm10
vpxor 448(%rsi), %ymm6, %ymm3
vpandn %ymm11, %ymm12, %ymm11
vpandn %ymm12, %ymm13, %ymm12
vpxor %ymm13, %ymm11, %ymm7
vpxor %ymm14, %ymm12, %ymm11
vpxor %ymm11, %ymm15, %ymm14
vpxor %ymm10, %ymm4, %ymm13
vpsrlq $63, %ymm14, %ymm12
vpaddq %ymm14, %ymm14, %ymm15
vpsrlq $63, %ymm13, %ymm6
vpaddq %ymm13, %ymm13, %ymm2
vpxor %ymm0, %ymm5, %ymm5
vpxor %ymm8, %ymm1, %ymm1
vpxor %ymm7, %ymm3, %ymm9
vpxor %ymm5, %ymm12, %ymm12
vpsrlq $63, %ymm5, %ymm4
vpxor %ymm15, %ymm12, %ymm12
vpxor %ymm1, %ymm6, %ymm15
vpxor %ymm9, %ymm4, %ymm6
vpaddq %ymm5, %ymm5, %ymm4
vpxor %ymm2, %ymm15, %ymm15
vpxor %ymm4, %ymm6, %ymm5
vpxor 384(%rsi), %ymm12, %ymm3
vpsrlq $63, %ymm9, %ymm6
vpxor %ymm13, %ymm6, %ymm13
vpxor 192(%rsi), %ymm15, %ymm6
vpaddq %ymm9, %ymm9, %ymm2
vpxor 0(%rsi), %ymm5, %ymm9
vpxor %ymm2, %ymm13, %ymm13
vpsrlq $63, %ymm1, %ymm4
vpxor %ymm14, %ymm4, %ymm14
vpaddq %ymm1, %ymm1, %ymm4
vpxor 576(%rsi), %ymm13, %ymm1
vpxor %ymm4, %ymm14, %ymm14
vpxor %ymm7, %ymm14, %ymm7
vpsrlq $22, %ymm7, %ymm4
vpsllq $28, %ymm9, %ymm2
vpsrlq $36, %ymm9, %ymm9
vpor %ymm2, %ymm9, %ymm2
vpshufb kb_b1(%rip), %ymm6, %ymm6
vpsllq $7, %ymm3, %ymm9
vpsrlq $57, %ymm3, %ymm3
vpor %ymm9, %ymm3, %ymm3
vpsllq $49, %ymm1, %ymm9
vpsrlq $15, %ymm1, %ymm1
vpor %ymm9, %ymm1, %ymm9
vpsllq $42, %ymm7, %ymm1
vpor %ymm1, %ymm4, %ymm7
vpxor 288(%rsi), %ymm14, %ymm4
vpandn %ymm3, %ymm6, %ymm1
vpxor %ymm2, %ymm1, %ymm1
vpxor 32(%rdx), %ymm1, %ymm1
vmovdqu %ymm1, 0(%rdi)
vpandn %ymm9, %ymm3, %ymm1
vpxor %ymm6, %ymm1, %ymm1
vmovdqu %ymm1, 32(%rdi)
vpandn %ymm7, %ymm9, %ymm1
vpxor %ymm3, %ymm1, %ymm1
vmovdqu %ymm1, 64(%rdi)
vpshufb kb_b6(%rip), %ymm4, %ymm1
vpandn %ymm6, %ymm2, %ymm6
vpandn %ymm2, %ymm7, %ymm2
vpxor 96(%rsi), %ymm13, %ymm3
vpxor %ymm7, %ymm6, %ymm6
vpxor %ymm9, %ymm2, %ymm9
vpxor 320(%rsi), %ymm5, %ymm4
vpxor %ymm10, %ymm12, %ymm10
vmovdqu %ymm6, 128(%rdi)
vpxor 512(%rsi), %ymm15, %ymm7
vpsrlq $39, %ymm10, %ymm2
vmovdqu %ymm9, 96(%rdi)
vpsllq $25, %ymm10, %ymm10
vpor %ymm10, %ymm2, %ymm10
vpshufb kb_b7(%rip), %ymm3, %ymm6
vpxor 32(%rsi), %ymm15, %ymm9
vpsllq $31, %ymm4, %ymm2
vpsrlq $33, %ymm4, %ymm3
vpor %ymm2, %ymm3, %ymm2
vpsrlq $55, %ymm7, %ymm4
vpsllq $9, %ymm7, %ymm3
vpor %ymm3, %ymm4, %ymm4
vpxor 608(%rsi), %ymm14, %ymm3
vpandn %ymm2, %ymm1, %ymm7
vpxor %ymm6, %ymm7, %ymm7
vmovdqu %ymm7, 160(%rdi)
vpandn %ymm4, %ymm2, %ymm7
vpxor %ymm1, %ymm7, %ymm7
vmovdqu %ymm7, 192(%rdi)
vpandn %ymm10, %ymm4, %ymm7
vpxor %ymm2, %ymm7, %ymm2
vmovdqu %ymm2, 224(%rdi)
vpandn %ymm1, %ymm6, %ymm1
vpandn %ymm6, %ymm10, %ymm2
vpxor %ymm8, %ymm5, %ymm6
vpxor 416(%rsi), %ymm13, %ymm8
vpxor %ymm10, %ymm1, %ymm10
vpxor %ymm4, %ymm2, %ymm4
vpxor 224(%rsi), %ymm12, %ymm2
vpsllq $46, %ymm6, %ymm7
vmovdqu %ymm10, 288(%rdi)
vpsrlq $18, %ymm6, %ymm10
vpsllq $36, %ymm3, %ymm1
vmovdqu %ymm4, 256(%rdi)
vpor %ymm7, %ymm10, %ymm10
vpsrlq $28, %ymm3, %ymm4
vpsllq $29, %ymm9, %ymm6
vpor %ymm1, %ymm4, %ymm7
vpsrlq $35, %ymm9, %ymm4
vpor %ymm6, %ymm4, %ymm3
vpandn %ymm10, %ymm7, %ymm9
vpandn %ymm3, %ymm10, %ymm4
vpxor %ymm7, %ymm4, %ymm6
vmovdqu %ymm6, 416(%rdi)
vpsrlq $11, %ymm8, %ymm6
vpsllq $53, %ymm8, %ymm1
vpor %ymm1, %ymm6, %ymm1
vpsrlq $30, %ymm2, %ymm8
vpsllq $34, %ymm2, %ymm4
vpxor 128(%rsi), %ymm14, %ymm6
vpor %ymm4, %ymm8, %ymm2
vpxor %ymm11, %ymm13, %ymm11
vpxor 544(%rsi), %ymm12, %ymm4
vpandn %ymm1, %ymm2, %ymm8
vpxor %ymm3, %ymm8, %ymm8
vmovdqu %ymm8, 320(%rdi)
vpandn %ymm7, %ymm1, %ymm8
vpxor %ymm1, %ymm9, %ymm1
vpxor 352(%rsi), %ymm15, %ymm9
vmovdqu %ymm1, 384(%rdi)
vpxor 160(%rsi), %ymm5, %ymm1
vpxor %ymm2, %ymm8, %ymm7
vpandn %ymm2, %ymm3, %ymm2
vpsllq $20, %ymm11, %ymm3
vpxor %ymm10, %ymm2, %ymm10
vpsrlq $44, %ymm11, %ymm11
vmovdqu %ymm7, 352(%rdi)
vpor %ymm3, %ymm11, %ymm11
vmovdqu %ymm10, 448(%rdi)
vpsrlq $9, %ymm6, %ymm10
vpsllq $55, %ymm6, %ymm2
vpor %ymm2, %ymm10, %ymm10
vpsllq $43, %ymm4, %ymm8
vpsrlq $21, %ymm4, %ymm6
vpor %ymm8, %ymm6, %ymm4
vpandn %ymm10, %ymm11, %ymm8
vpxor %ymm4, %ymm8, %ymm8
vpandn %ymm11, %ymm4, %ymm7
vpsllq $38, %ymm9, %ymm2
vpsrlq $26, %ymm9, %ymm3
vpxor 96(%rdi), %ymm8, %ymm6
vmovdqu %ymm8, 576(%rdi)
vpor %ymm2, %ymm3, %ymm9
vpandn %ymm1, %ymm10, %ymm8
vpxor %ymm11, %ymm8, %ymm11
vpandn %ymm4, %ymm9, %ymm4
vpxor %ymm9, %ymm7, %ymm3
vpandn %ymm9, %ymm1, %ymm8
vpxor %ymm10, %ymm8, %ymm10
vpxor %ymm1, %ymm4, %ymm8
vpxor 128(%rdi), %ymm11, %ymm1
vpxor 64(%rdi), %ymm3, %ymm7
vmovdqu %ymm11, 608(%rdi)
vpxor 32(%rdi), %ymm8, %ymm11
vpxor 0(%rdi), %ymm10, %ymm9
vmovdqu %ymm8, 512(%rdi)
vpxor 64(%rsi), %ymm12, %ymm12
vmovdqu %ymm3, 544(%rdi)
vmovdqu %ymm10, 480(%rdi)
vpxor 448(%rsi), %ymm14, %ymm14
vpxor 256(%rsi), %ymm13, %ymm10
vpxor %ymm0, %ymm15, %ymm13
vpxor 480(%rsi), %ymm5, %ymm8
vpsllq $30, %ymm13, %ymm15
vpsrlq $34, %ymm13, %ymm13
vpxor 256(%rdi), %ymm6, %ymm3
vpor %ymm15, %ymm13, %ymm13
vpxor 224(%rdi), %ymm7, %ymm15
vpxor 288(%rdi), %ymm1, %ymm6
vpxor 160(%rdi), %ymm9, %ymm0
vpxor 192(%rdi), %ymm11, %ymm11
vpsllq $26, %ymm12, %ymm2
vpsrlq $38, %ymm12, %ymm12
vpsllq $3, %ymm14, %ymm5
vpor %ymm2, %ymm12, %ymm12
vpsrlq $61, %ymm14, %ymm14
vpsrlq $45, %ymm10, %ymm9
vpor %ymm5, %ymm14, %ymm14
vpsllq $19, %ymm10, %ymm10
vpxor 416(%rdi), %ymm3, %ymm3
vpsrlq $59, %ymm8, %ymm4
vpor %ymm10, %ymm9, %ymm10
vpsllq $5, %ymm8, %ymm5
vpor %ymm5, %ymm4, %ymm2
vpandn %ymm14, %ymm10, %ymm5
vpandn %ymm13, %ymm2, %ymm9
vpxor %ymm12, %ymm5, %ymm5
vpandn %ymm2, %ymm14, %ymm8
vpxor 448(%rdi), %ymm6, %ymm4
vpxor 384(%rdi), %ymm15, %ymm15
vpxor %ymm10, %ymm8, %ymm6
vpxor 320(%rdi), %ymm0, %ymm1
vpxor 352(%rdi), %ymm11, %ymm11
vpxor %ymm14, %ymm9, %ymm7
vpandn %ymm10, %ymm12, %ymm10
vpandn %ymm12, %ymm13, %ymm12
vpxor %ymm13, %ymm10, %ymm9
vpxor %ymm2, %ymm12, %ymm8
vpxor %ymm8, %ymm3, %ymm3
vpxor %ymm9, %ymm4, %ymm4
vpxor %ymm7, %ymm15, %ymm2
vpxor %ymm5, %ymm1, %ymm0
vpxor %ymm6, %ymm11, %ymm1
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kD_12_1
.p2align 4
kD_12_1:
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
vpsrlq $63, %ymm3, %ymm15
vpaddq %ymm3, %ymm3, %ymm10
vpsrlq $63, %ymm2, %ymm11
vpaddq %ymm2, %ymm2, %ymm14
vpxor %ymm1, %ymm15, %ymm13
vpxor %ymm0, %ymm11, %ymm15
vpsrlq $63, %ymm1, %ymm12
vpxor %ymm14, %ymm15, %ymm15
vpxor %ymm10, %ymm13, %ymm11
vpxor %ymm4, %ymm12, %ymm14
vpaddq %ymm1, %ymm1, %ymm13
vpxor %ymm13, %ymm14, %ymm10
vpsrlq $63, %ymm0, %ymm14
vpaddq %ymm0, %ymm0, %ymm13
vpsrlq $63, %ymm4, %ymm12
vpxor %ymm3, %ymm14, %ymm14
vpxor %ymm2, %ymm12, %ymm12
vpaddq %ymm4, %ymm4, %ymm1
vpxor 192(%rdi), %ymm15, %ymm3
vpxor %ymm1, %ymm12, %ymm12
vpxor %ymm13, %ymm14, %ymm14
vpxor 384(%rdi), %ymm11, %ymm13
vpxor 0(%rdi), %ymm10, %ymm2
vpshufb kb_b2(%rip), %ymm3, %ymm1
vpxor 576(%rdi), %ymm12, %ymm4
vpsllq $15, %ymm13, %ymm3
vpsllq $36, %ymm2, %ymm0
vpsrlq $28, %ymm2, %ymm2
vpor %ymm0, %ymm2, %ymm2
vpsrlq $49, %ymm13, %ymm13
vpor %ymm3, %ymm13, %ymm13
vpxor %ymm9, %ymm14, %ymm9
vpsrlq $7, %ymm4, %ymm3
vpsllq $57, %ymm4, %ymm4
vpor %ymm4, %ymm3, %ymm4
vpsllq $50, %ymm9, %ymm3
vpsrlq $14, %ymm9, %ymm9
vpor %ymm3, %ymm9, %ymm0
vpandn %ymm13, %ymm1, %ymm3
vpxor %ymm2, %ymm3, %ymm9
vpxor (%rdx), %ymm9, %ymm9
vmovdqu %ymm9, 0(%rsi)
vpandn %ymm0, %ymm4, %ymm9
vpandn %ymm4, %ymm13, %ymm3
vpxor %ymm13, %ymm9, %ymm13
vpxor %ymm1, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rsi)
vpandn %ymm1, %ymm2, %ymm1
vpandn %ymm2, %ymm0, %ymm9
vpxor 320(%rdi), %ymm10, %ymm3
vpxor %ymm4, %ymm9, %ymm2
vpxor %ymm0, %ymm1, %ymm0
vmovdqu %ymm13, 64(%rsi)
vpxor 512(%rdi), %ymm15, %ymm13
vpxor 288(%rdi), %ymm14, %ymm9
vmovdqu %ymm2, 96(%rsi)
vpsllq $39, %ymm3, %ymm4
vpsrlq $25, %ymm3, %ymm3
vpxor 96(%rdi), %ymm12, %ymm2
vpor %ymm4, %ymm3, %ymm3
vmovdqu %ymm0, 128(%rsi)
vpshufb kb_b7(%rip), %ymm9, %ymm1
vpxor %ymm7, %ymm11, %ymm9
vpsllq $17, %ymm13, %ymm0
vpsrlq $47, %ymm13, %ymm13
vpsrlq $31, %ymm9, %ymm7
vpor %ymm0, %ymm13, %ymm13
vpsllq $33, %ymm9, %ymm9
vpandn %ymm3, %ymm1, %ymm4
vpor %ymm9, %ymm7, %ymm9
vpxor %ymm2, %ymm4, %ymm4
vpandn %ymm1, %ymm2, %ymm7
vmovdqu %ymm4, 160(%rsi)
vpandn %ymm2, %ymm9, %ymm2
vpxor %ymm9, %ymm7, %ymm7
vpandn %ymm9, %ymm13, %ymm0
vpandn %ymm13, %ymm3, %ymm9
vpxor %ymm1, %ymm9, %ymm9
vpxor %ymm13, %ymm2, %ymm13
vpxor %ymm3, %ymm0, %ymm0
vmovdqu %ymm7, 288(%rsi)
vpxor 32(%rdi), %ymm15, %ymm2
vmovdqu %ymm13, 256(%rsi)
vpsllq $37, %ymm2, %ymm13
vmovdqu %ymm0, 224(%rsi)
vmovdqu %ymm9, 192(%rsi)
vpxor 608(%rdi), %ymm14, %ymm9
vpxor 416(%rdi), %ymm12, %ymm0
vpsrlq $27, %ymm2, %ymm2
vpor %ymm13, %ymm2, %ymm13
vpxor 224(%rdi), %ymm11, %ymm7
vpxor %ymm5, %ymm10, %ymm2
vpsllq $44, %ymm9, %ymm4
vpsrlq $20, %ymm9, %ymm1
vpor %ymm4, %ymm1, %ymm4
vpsrlq $3, %ymm0, %ymm5
vpsllq $61, %ymm0, %ymm3
vpor %ymm3, %ymm5, %ymm0
vpsllq $42, %ymm7, %ymm9
vpsrlq $22, %ymm7, %ymm3
vpor %ymm9, %ymm3, %ymm5
vpsrlq $10, %ymm2, %ymm1
vpsllq $54, %ymm2, %ymm3
vpandn %ymm4, %ymm0, %ymm9
vpor %ymm3, %ymm1, %ymm2
vpxor %ymm5, %ymm9, %ymm1
vpandn %ymm0, %ymm5, %ymm3
vpandn %ymm5, %ymm13, %ymm9
vmovdqu %ymm1, 352(%rsi)
vpxor %ymm13, %ymm3, %ymm7
vpandn %ymm13, %ymm2, %ymm13
vpxor %ymm2, %ymm9, %ymm3
vpandn %ymm2, %ymm4, %ymm2
vpxor %ymm4, %ymm13, %ymm13
vpxor %ymm0, %ymm2, %ymm9
vmovdqu %ymm7, 320(%rsi)
vpxor 128(%rdi), %ymm14, %ymm2
vpxor 160(%rdi), %ymm10, %ymm0
vmovdqu %ymm9, 384(%rsi)
vpxor 352(%rdi), %ymm15, %ymm7
vmovdqu %ymm13, 416(%rsi)
vpxor 544(%rdi), %ymm11, %ymm1
vpshufb kb_b1(%rip), %ymm0, %ymm13
vpsrlq $1, %ymm2, %ymm9
vpsllq $63, %ymm2, %ymm0
vpor %ymm0, %ymm9, %ymm5
vmovdqu %ymm3, 448(%rsi)
vpxor %ymm8, %ymm12, %ymm9
vpsllq $46, %ymm7, %ymm4
vpsrlq $18, %ymm7, %ymm2
vpor %ymm4, %ymm2, %ymm4
vpsllq $28, %ymm9, %ymm8
vpsrlq $36, %ymm9, %ymm2
vpor %ymm8, %ymm2, %ymm7
vpsrlq $13, %ymm1, %ymm8
vpsllq $51, %ymm1, %ymm1
vpandn %ymm4, %ymm13, %ymm9
vpor %ymm1, %ymm8, %ymm2
vpxor %ymm5, %ymm9, %ymm8
vpandn %ymm13, %ymm5, %ymm0
vpandn %ymm5, %ymm7, %ymm3
vpxor %ymm2, %ymm3, %ymm1
vpxor %ymm7, %ymm0, %ymm3
vpandn %ymm7, %ymm2, %ymm9
vpandn %ymm2, %ymm4, %ymm0
vmovdqu %ymm8, 480(%rsi)
vpxor %ymm13, %ymm0, %ymm13
vpxor %ymm4, %ymm9, %ymm5
vpxor 0(%rsi), %ymm8, %ymm0
vmovdqu %ymm1, 576(%rsi)
vpxor 32(%rsi), %ymm13, %ymm2
vmovdqu %ymm13, 512(%rsi)
vpxor 64(%rsi), %ymm5, %ymm13
vpxor 96(%rsi), %ymm1, %ymm8
vpxor 128(%rsi), %ymm3, %ymm1
vmovdqu %ymm3, 608(%rsi)
vmovdqu %ymm5, 544(%rsi)
vpxor 64(%rdi), %ymm11, %ymm11
vpxor 192(%rsi), %ymm2, %ymm9
vpxor 256(%rsi), %ymm8, %ymm5
vpxor 224(%rsi), %ymm13, %ymm13
vpsllq $34, %ymm11, %ymm7
vpxor 288(%rsi), %ymm1, %ymm4
vpxor 160(%rsi), %ymm0, %ymm8
vpsrlq $30, %ymm11, %ymm11
vpor %ymm7, %ymm11, %ymm11
vpxor 256(%rdi), %ymm12, %ymm12
vpxor 384(%rsi), %ymm13, %ymm13
vpxor 416(%rsi), %ymm5, %ymm0
vpxor 320(%rsi), %ymm8, %ymm5
vpsrlq $37, %ymm12, %ymm3
vpsllq $27, %ymm12, %ymm12
vpxor 352(%rsi), %ymm9, %ymm7
vpxor 448(%rdi), %ymm14, %ymm14
vpor %ymm12, %ymm3, %ymm12
vpxor 448(%rsi), %ymm4, %ymm1
vpxor %ymm6, %ymm15, %ymm15
vpxor 480(%rdi), %ymm10, %ymm10
vpsrlq $26, %ymm15, %ymm4
vpsllq $38, %ymm15, %ymm15
vpor %ymm15, %ymm4, %ymm15
vpsrlq $51, %ymm10, %ymm2
vpsllq $13, %ymm10, %ymm10
vpsllq $11, %ymm14, %ymm9
vpor %ymm10, %ymm2, %ymm10
vpsrlq $53, %ymm14, %ymm14
vpor %ymm9, %ymm14, %ymm14
vpandn %ymm11, %ymm15, %ymm9
vpandn %ymm15, %ymm10, %ymm2
vpandn %ymm12, %ymm11, %ymm3
vpxor %ymm15, %ymm3, %ymm15
vpxor %ymm14, %ymm2, %ymm6
vpxor %ymm10, %ymm9, %ymm3
vpandn %ymm10, %ymm14, %ymm10
vpxor %ymm12, %ymm10, %ymm10
vpandn %ymm14, %ymm12, %ymm14
vpxor %ymm6, %ymm13, %ymm12
vpxor %ymm10, %ymm7, %ymm13
vpxor %ymm11, %ymm14, %ymm14
vpxor %ymm3, %ymm0, %ymm11
vpaddq %ymm12, %ymm12, %ymm4
vpxor %ymm15, %ymm1, %ymm7
vpxor %ymm14, %ymm5, %ymm8
vpsrlq $63, %ymm12, %ymm0
vpsrlq $63, %ymm11, %ymm9
vpxor %ymm13, %ymm9, %ymm2
vpxor %ymm8, %ymm0, %ymm9
vpsrlq $63, %ymm13, %ymm0
vpaddq %ymm13, %ymm13, %ymm13
vpxor %ymm4, %ymm9, %ymm9
vpxor %ymm7, %ymm0, %ymm1
vpaddq %ymm11, %ymm11, %ymm0
vpsrlq $63, %ymm7, %ymm4
vpxor %ymm13, %ymm1, %ymm13
vpxor %ymm0, %ymm2, %ymm0
vpxor %ymm12, %ymm4, %ymm12
vpaddq %ymm7, %ymm7, %ymm1
vpxor %ymm1, %ymm12, %ymm12
vpsrlq $63, %ymm8, %ymm2
vpaddq %ymm8, %ymm8, %ymm4
vpxor 192(%rsi), %ymm9, %ymm7
vpxor %ymm11, %ymm2, %ymm11
vpxor 384(%rsi), %ymm0, %ymm5
vpxor 576(%rsi), %ymm12, %ymm2
vpxor %ymm4, %ymm11, %ymm11
vpshufb kb_b1(%rip), %ymm7, %ymm7
vpxor 0(%rsi), %ymm13, %ymm8
vpsrlq $57, %ymm5, %ymm1
vpsllq $28, %ymm8, %ymm4
vpsrlq $36, %ymm8, %ymm8
vpor %ymm4, %ymm8, %ymm4
vpsllq $7, %ymm5, %ymm8
vpor %ymm8, %ymm1, %ymm8
vpxor %ymm15, %ymm11, %ymm15
vpsrlq $15, %ymm2, %ymm5
vpsllq $49, %ymm2, %ymm2
vpor %ymm2, %ymm5, %ymm5
vpsrlq $22, %ymm15, %ymm2
vpsllq $42, %ymm15, %ymm15
vpor %ymm15, %ymm2, %ymm15
vpandn %ymm8, %ymm7, %ymm1
vpxor %ymm4, %ymm1, %ymm1
vpxor 32(%rdx), %ymm1, %ymm2
vmovdqu %ymm2, 0(%rdi)
vpandn %ymm7, %ymm4, %ymm2
vpandn %ymm5, %ymm8, %ymm1
vpxor %ymm7, %ymm1, %ymm7
vmovdqu %ymm7, 32(%rdi)
vpandn %ymm4, %ymm15, %ymm1
vpxor %ymm15, %ymm2, %ymm7
vpandn %ymm15, %ymm5, %ymm15
vpxor 96(%rsi), %ymm12, %ymm2
vpxor %ymm8, %ymm15, %ymm15
vpxor %ymm5, %ymm1, %ymm4
vmovdqu %ymm7, 128(%rdi)
vpxor 288(%rsi), %ymm11, %ymm7
vpxor 320(%rsi), %ymm13, %ymm8
vmovdqu %ymm15, 64(%rdi)
vpshufb kb_b7(%rip), %ymm2, %ymm15
vmovdqu %ymm4, 96(%rdi)
vpxor %ymm6, %ymm0, %ymm2
vpshufb kb_b6(%rip), %ymm7, %ymm6
vpxor 512(%rsi), %ymm9, %ymm7
vpsrlq $33, %ymm8, %ymm4
vpsllq $31, %ymm8, %ymm1
vpsrlq $39, %ymm2, %ymm5
vpor %ymm1, %ymm4, %ymm8
vpsllq $25, %ymm2, %ymm2
vpsllq $9, %ymm7, %ymm1
vpor %ymm2, %ymm5, %ymm5
vpsrlq $55, %ymm7, %ymm2
vpandn %ymm8, %ymm6, %ymm7
vpor %ymm1, %ymm2, %ymm1
vpxor %ymm15, %ymm7, %ymm4
vpandn %ymm6, %ymm15, %ymm2
vmovdqu %ymm4, 160(%rdi)
vpandn %ymm15, %ymm5, %ymm15
vpxor %ymm5, %ymm2, %ymm4
vpandn %ymm5, %ymm1, %ymm7
vpandn %ymm1, %ymm8, %ymm5
vpxor %ymm6, %ymm5, %ymm6
vpxor %ymm8, %ymm7, %ymm2
vmovdqu %ymm4, 288(%rdi)
vpxor %ymm1, %ymm15, %ymm15
vpxor 32(%rsi), %ymm9, %ymm8
vmovdqu %ymm2, 224(%rdi)
vpsllq $29, %ymm8, %ymm5
vmovdqu %ymm15, 256(%rdi)
vmovdqu %ymm6, 192(%rdi)
vpxor 224(%rsi), %ymm0, %ymm15
vpxor 608(%rsi), %ymm11, %ymm4
vpsrlq $35, %ymm8, %ymm7
vpor %ymm5, %ymm7, %ymm6
vpxor %ymm14, %ymm13, %ymm14
vpxor 416(%rsi), %ymm12, %ymm7
vpsrlq $28, %ymm4, %ymm1
vpsllq $36, %ymm4, %ymm8
vpor %ymm8, %ymm1, %ymm1
vpsrlq $11, %ymm7, %ymm8
vpsllq $53, %ymm7, %ymm5
vpor %ymm5, %ymm8, %ymm4
vpsllq $34, %ymm15, %ymm5
vpsrlq $30, %ymm15, %ymm15
vpor %ymm5, %ymm15, %ymm15
vpsrlq $18, %ymm14, %ymm2
vpsllq $46, %ymm14, %ymm14
vpandn %ymm1, %ymm4, %ymm8
vpor %ymm14, %ymm2, %ymm14
vpxor %ymm15, %ymm8, %ymm7
vpandn %ymm4, %ymm15, %ymm8
vpandn %ymm15, %ymm6, %ymm15
vmovdqu %ymm7, 352(%rdi)
vpxor %ymm6, %ymm8, %ymm7
vpandn %ymm6, %ymm14, %ymm5
vpxor %ymm14, %ymm15, %ymm15
vpandn %ymm14, %ymm1, %ymm14
vpxor %ymm1, %ymm5, %ymm8
vpxor %ymm4, %ymm14, %ymm14
vmovdqu %ymm7, 320(%rdi)
vpxor 128(%rsi), %ymm11, %ymm5
vpxor 160(%rsi), %ymm13, %ymm6
vmovdqu %ymm14, 384(%rdi)
vpxor 352(%rsi), %ymm9, %ymm14
vmovdqu %ymm8, 416(%rdi)
vpxor 544(%rsi), %ymm0, %ymm8
vpsrlq $9, %ymm5, %ymm4
vpsllq $55, %ymm5, %ymm2
vpor %ymm2, %ymm4, %ymm1
vmovdqu %ymm15, 448(%rdi)
vpxor %ymm3, %ymm12, %ymm15
vpsrlq $26, %ymm14, %ymm3
vpsllq $38, %ymm14, %ymm14
vpor %ymm14, %ymm3, %ymm14
vpsrlq $21, %ymm8, %ymm7
vpsllq $43, %ymm8, %ymm3
vpor %ymm3, %ymm7, %ymm4
vpsllq $20, %ymm15, %ymm3
vpsrlq $44, %ymm15, %ymm15
vpandn %ymm14, %ymm6, %ymm7
vpor %ymm3, %ymm15, %ymm15
vpxor %ymm1, %ymm7, %ymm8
vpandn %ymm6, %ymm1, %ymm3
vpandn %ymm4, %ymm14, %ymm7
vpxor %ymm6, %ymm7, %ymm2
vpandn %ymm1, %ymm15, %ymm5
vpxor %ymm15, %ymm3, %ymm3
vpandn %ymm15, %ymm4, %ymm15
vmovdqu %ymm8, 480(%rdi)
vpxor %ymm4, %ymm5, %ymm7
vpxor %ymm14, %ymm15, %ymm15
vpxor 32(%rdi), %ymm2, %ymm14
vpxor 0(%rdi), %ymm8, %ymm6
vmovdqu %ymm2, 512(%rdi)
vpxor 64(%rdi), %ymm15, %ymm4
vpxor 128(%rdi), %ymm3, %ymm2
vmovdqu %ymm15, 544(%rdi)
vpxor 192(%rdi), %ymm14, %ymm15
vpxor 160(%rdi), %ymm6, %ymm14
vmovdqu %ymm3, 608(%rdi)
vpxor 96(%rdi), %ymm7, %ymm5
vpxor 224(%rdi), %ymm4, %ymm8
vmovdqu %ymm7, 576(%rdi)
vpxor 256(%rsi), %ymm12, %ymm12
vpxor 64(%rsi), %ymm0, %ymm3
vpxor 288(%rdi), %ymm2, %ymm7
vpxor 256(%rdi), %ymm5, %ymm0
vpsllq $19, %ymm12, %ymm5
vpsrlq $45, %ymm12, %ymm12
vpxor 384(%rdi), %ymm8, %ymm1
vpxor 352(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm7, %ymm4
vpxor 320(%rdi), %ymm14, %ymm14
vpor %ymm5, %ymm12, %ymm12
vpsllq $26, %ymm3, %ymm2
vpxor 448(%rsi), %ymm11, %ymm11
vpsrlq $38, %ymm3, %ymm7
vpxor 416(%rdi), %ymm0, %ymm6
vpxor 480(%rsi), %ymm13, %ymm13
vpor %ymm2, %ymm7, %ymm5
vpxor %ymm10, %ymm9, %ymm10
vpsllq $3, %ymm11, %ymm0
vpsrlq $34, %ymm10, %ymm8
vpsrlq $61, %ymm11, %ymm11
vpsllq $30, %ymm10, %ymm10
vpor %ymm0, %ymm11, %ymm11
vpsllq $5, %ymm13, %ymm2
vpsrlq $59, %ymm13, %ymm13
vpor %ymm10, %ymm8, %ymm10
vpor %ymm2, %ymm13, %ymm13
vpandn %ymm5, %ymm10, %ymm0
vpandn %ymm11, %ymm12, %ymm2
vpandn %ymm12, %ymm5, %ymm3
vpxor %ymm5, %ymm2, %ymm5
vpxor %ymm10, %ymm3, %ymm9
vpandn %ymm10, %ymm13, %ymm10
vpxor %ymm13, %ymm0, %ymm8
vpandn %ymm13, %ymm11, %ymm13
vpxor %ymm11, %ymm10, %ymm7
vpxor %ymm8, %ymm6, %ymm3
vpxor %ymm9, %ymm4, %ymm4
vpxor %ymm12, %ymm13, %ymm6
vpxor %ymm7, %ymm1, %ymm2
vpxor %ymm5, %ymm14, %ymm0
vpxor %ymm6, %ymm15, %ymm1
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kD_20_1
.p2align 4
kD_20_1:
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
vpsrlq $63, %ymm2, %ymm12
vpaddq %ymm3, %ymm3, %ymm15
vpaddq %ymm2, %ymm2, %ymm11
vpxor %ymm0, %ymm12, %ymm14
vpxor %ymm1, %ymm13, %ymm13
vpsrlq $63, %ymm4, %ymm10
vpsrlq $63, %ymm1, %ymm12
vpxor %ymm15, %ymm13, %ymm15
vpxor %ymm2, %ymm10, %ymm13
vpxor %ymm11, %ymm14, %ymm11
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm4, %ymm12, %ymm12
vpaddq %ymm4, %ymm4, %ymm10
vpsrlq $63, %ymm0, %ymm1
vpaddq %ymm0, %ymm0, %ymm2
vpxor %ymm3, %ymm1, %ymm1
vpxor %ymm14, %ymm12, %ymm14
vpxor %ymm10, %ymm13, %ymm10
vpxor 384(%rdi), %ymm15, %ymm13
vpxor %ymm2, %ymm1, %ymm12
vpxor 192(%rdi), %ymm11, %ymm1
vpxor 576(%rdi), %ymm10, %ymm0
vpxor %ymm9, %ymm12, %ymm9
vpxor 0(%rdi), %ymm14, %ymm3
vpsrlq $49, %ymm13, %ymm4
vpsllq $36, %ymm3, %ymm2
vpsrlq $28, %ymm3, %ymm3
vpor %ymm2, %ymm3, %ymm2
vpshufb kb_b2(%rip), %ymm1, %ymm1
vpsllq $15, %ymm13, %ymm13
vpor %ymm13, %ymm4, %ymm13
vpsllq $57, %ymm0, %ymm3
vpsrlq $7, %ymm0, %ymm0
vpor %ymm3, %ymm0, %ymm4
vpsllq $50, %ymm9, %ymm3
vpsrlq $14, %ymm9, %ymm9
vpor %ymm3, %ymm9, %ymm0
vpxor 288(%rdi), %ymm12, %ymm9
vpandn %ymm13, %ymm1, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vpxor (%rdx), %ymm3, %ymm3
vmovdqu %ymm3, 0(%rsi)
vpandn %ymm4, %ymm13, %ymm3
vpxor %ymm1, %ymm3, %ymm3
vmovdqu %ymm3, 32(%rsi)
vpandn %ymm0, %ymm4, %ymm3
vpxor %ymm13, %ymm3, %ymm13
vmovdqu %ymm13, 64(%rsi)
vpxor %ymm7, %ymm15, %ymm13
vpshufb kb_b7(%rip), %ymm9, %ymm9
vpandn %ymm1, %ymm2, %ymm7
vpandn %ymm2, %ymm0, %ymm3
vpxor %ymm4, %ymm3, %ymm1
vpxor %ymm0, %ymm7, %ymm4
vpxor 512(%rdi), %ymm11, %ymm3
vpxor 320(%rdi), %ymm14, %ymm0
vmovdqu %ymm1, 96(%rsi)
vpsllq $33, %ymm13, %ymm2
vpsrlq $31, %ymm13, %ymm13
vpxor 96(%rdi), %ymm10, %ymm1
vpor %ymm2, %ymm13, %ymm13
vmovdqu %ymm4, 128(%rsi)
vpsllq $17, %ymm3, %ymm2
vpsrlq $47, %ymm3, %ymm4
vpor %ymm2, %ymm4, %ymm7
vpsrlq $25, %ymm0, %ymm3
vpsllq $39, %ymm0, %ymm0
vpandn %ymm1, %ymm13, %ymm2
vpor %ymm0, %ymm3, %ymm0
vpxor %ymm7, %ymm2, %ymm2
vpxor 32(%rdi), %ymm11, %ymm4
vmovdqu %ymm2, 256(%rsi)
vpxor 224(%rdi), %ymm15, %ymm3
vpandn %ymm0, %ymm9, %ymm2
vpxor %ymm1, %ymm2, %ymm2
vmovdqu %ymm2, 160(%rsi)
vpandn %ymm7, %ymm0, %ymm2
vpxor %ymm9, %ymm2, %ymm2
vpandn %ymm9, %ymm1, %ymm1
vmovdqu %ymm2, 192(%rsi)
vpandn %ymm13, %ymm7, %ymm9
vpxor %ymm13, %ymm1, %ymm13
vpxor 416(%rdi), %ymm10, %ymm7
vpsllq $37, %ymm4, %ymm2
vpxor %ymm0, %ymm9, %ymm1
vmovdqu %ymm13, 288(%rsi)
vpsrlq $27, %ymm4, %ymm13
vpxor 608(%rdi), %ymm12, %ymm9
vpsrlq $22, %ymm3, %ymm4
vpor %ymm2, %ymm13, %ymm13
vmovdqu %ymm1, 224(%rsi)
vpxor %ymm5, %ymm14, %ymm2
vpsllq $42, %ymm3, %ymm0
vpsrlq $3, %ymm7, %ymm3
vpor %ymm0, %ymm4, %ymm5
vpsllq $61, %ymm7, %ymm0
vpsllq $54, %ymm2, %ymm4
vpor %ymm0, %ymm3, %ymm1
vpsrlq $10, %ymm2, %ymm3
vpsrlq $20, %ymm9, %ymm0
vpandn %ymm5, %ymm13, %ymm2
vpor %ymm4, %ymm3, %ymm7
vpsllq $44, %ymm9, %ymm4
vpandn %ymm1, %ymm5, %ymm9
vpor %ymm4, %ymm0, %ymm3
vpxor %ymm13, %ymm9, %ymm4
vpandn %ymm13, %ymm7, %ymm13
vpxor %ymm7, %ymm2, %ymm2
vmovdqu %ymm4, 320(%rsi)
vpandn %ymm7, %ymm3, %ymm0
vpxor %ymm3, %ymm13, %ymm13
vpandn %ymm3, %ymm1, %ymm9
vpxor 128(%rdi), %ymm12, %ymm7
vpxor %ymm1, %ymm0, %ymm4
vpxor %ymm5, %ymm9, %ymm1
vmovdqu %ymm13, 416(%rsi)
vpxor 352(%rdi), %ymm11, %ymm13
vpxor 160(%rdi), %ymm14, %ymm0
vmovdqu %ymm4, 384(%rsi)
vpsrlq $1, %ymm7, %ymm5
vpsllq $63, %ymm7, %ymm3
vpor %ymm3, %ymm5, %ymm4
vpshufb kb_b1(%rip), %ymm0, %ymm0
vmovdqu %ymm1, 352(%rsi)
vpxor 544(%rdi), %ymm15, %ymm1
vpxor %ymm8, %ymm10, %ymm9
vmovdqu %ymm2, 448(%rsi)
vpsllq $28, %ymm9, %ymm3
vpsrlq $36, %ymm9, %ymm2
vpor %ymm3, %ymm2, %ymm7
vpsllq $51, %ymm1, %ymm2
vpsrlq $13, %ymm1, %ymm5
vpor %ymm2, %ymm5, %ymm3
vpsrlq $18, %ymm13, %ymm2
vpsllq $46, %ymm13, %ymm13
vpandn %ymm4, %ymm7, %ymm1
vpor %ymm13, %ymm2, %ymm13
vpxor %ymm3, %ymm1, %ymm9
vpandn %ymm7, %ymm3, %ymm8
vpandn %ymm0, %ymm4, %ymm1
vpxor %ymm7, %ymm1, %ymm1
vpxor %ymm13, %ymm8, %ymm7
vpandn %ymm3, %ymm13, %ymm3
vpandn %ymm13, %ymm0, %ymm13
vmovdqu %ymm9, 576(%rsi)
vpxor %ymm0, %ymm3, %ymm8
vpxor %ymm4, %ymm13, %ymm13
vpxor 64(%rsi), %ymm7, %ymm4
vpxor 96(%rsi), %ymm9, %ymm2
vmovdqu %ymm7, 544(%rsi)
vpxor 0(%rsi), %ymm13, %ymm0
vpxor 32(%rsi), %ymm8, %ymm9
vmovdqu %ymm8, 512(%rsi)
vpxor 128(%rsi), %ymm1, %ymm3
vmovdqu %ymm1, 608(%rsi)
vpxor 192(%rsi), %ymm9, %ymm9
vpxor 160(%rsi), %ymm0, %ymm1
vmovdqu %ymm13, 480(%rsi)
vpxor 64(%rdi), %ymm15, %ymm15
vpxor 448(%rdi), %ymm12, %ymm12
vpxor 256(%rdi), %ymm10, %ymm13
vpxor 256(%rsi), %ymm2, %ymm10
vpsllq $34, %ymm15, %ymm0
vpxor 224(%rsi), %ymm4, %ymm2
vpxor 480(%rdi), %ymm14, %ymm14
vpsrlq $30, %ymm15, %ymm15
vpor %ymm0, %ymm15, %ymm15
vpsllq $11, %ymm12, %ymm5
vpsrlq $53, %ymm12, %ymm12
vpxor 288(%rsi), %ymm3, %ymm3
vpor %ymm5, %ymm12, %ymm12
vpsllq $13, %ymm14, %ymm4
vpsrlq $51, %ymm14, %ymm14
vpxor 416(%rsi), %ymm10, %ymm10
vpxor 384(%rsi), %ymm2, %ymm7
vpxor 352(%rsi), %ymm9, %ymm5
vpsrlq $37, %ymm13, %ymm0
vpsllq $27, %ymm13, %ymm13
vpor %ymm13, %ymm0, %ymm13
vpxor 320(%rsi), %ymm1, %ymm0
vpxor %ymm6, %ymm11, %ymm11
vpor %ymm4, %ymm14, %ymm14
vpsrlq $26, %ymm11, %ymm1
vpsllq $38, %ymm11, %ymm11
vpxor 448(%rsi), %ymm3, %ymm8
vpandn %ymm12, %ymm13, %ymm3
vpor %ymm11, %ymm1, %ymm11
vpandn %ymm14, %ymm12, %ymm6
vpxor %ymm15, %ymm3, %ymm9
vpandn %ymm13, %ymm15, %ymm4
vpxor %ymm13, %ymm6, %ymm13
vpandn %ymm15, %ymm11, %ymm15
vpxor %ymm11, %ymm4, %ymm4
vpandn %ymm11, %ymm14, %ymm11
vpxor %ymm14, %ymm15, %ymm15
vpxor %ymm12, %ymm11, %ymm12
vpxor %ymm9, %ymm0, %ymm11
vpxor %ymm13, %ymm5, %ymm14
vpxor %ymm15, %ymm10, %ymm10
vpxor %ymm12, %ymm7, %ymm6
vpxor %ymm4, %ymm8, %ymm7
vpsrlq $63, %ymm14, %ymm8
vpsrlq $63, %ymm10, %ymm3
vpxor %ymm7, %ymm8, %ymm0
vpsrlq $63, %ymm6, %ymm5
vpaddq %ymm6, %ymm6, %ymm2
vpxor %ymm14, %ymm3, %ymm8
vpxor %ymm11, %ymm5, %ymm3
vpaddq %ymm14, %ymm14, %ymm14
vpaddq %ymm10, %ymm10, %ymm1
vpxor %ymm1, %ymm8, %ymm1
vpxor %ymm2, %ymm3, %ymm5
vpxor %ymm14, %ymm0, %ymm14
vpsrlq $63, %ymm7, %ymm8
vpxor %ymm6, %ymm8, %ymm2
vpaddq %ymm7, %ymm7, %ymm8
vpxor 384(%rsi), %ymm1, %ymm7
vpsrlq $63, %ymm11, %ymm6
vpxor %ymm10, %ymm6, %ymm10
vpxor %ymm8, %ymm2, %ymm8
vpaddq %ymm11, %ymm11, %ymm11
vpxor 192(%rsi), %ymm5, %ymm0
vpxor %ymm11, %ymm10, %ymm11
vpxor 0(%rsi), %ymm14, %ymm10
vpsrlq $57, %ymm7, %ymm6
vpsllq $7, %ymm7, %ymm7
vpor %ymm7, %ymm6, %ymm6
vpshufb kb_b1(%rip), %ymm0, %ymm0
vpxor %ymm4, %ymm11, %ymm7
vpxor 576(%rsi), %ymm8, %ymm3
vpsrlq $36, %ymm10, %ymm2
vpsllq $28, %ymm10, %ymm10
vpor %ymm10, %ymm2, %ymm10
vpandn %ymm6, %ymm0, %ymm4
vpsllq $49, %ymm3, %ymm2
vpsrlq $15, %ymm3, %ymm3
vpor %ymm2, %ymm3, %ymm3
vpsllq $42, %ymm7, %ymm2
vpsrlq $22, %ymm7, %ymm7
vpor %ymm2, %ymm7, %ymm7
vpxor %ymm10, %ymm4, %ymm2
vpxor 32(%rdx), %ymm2, %ymm4
vmovdqu %ymm4, 0(%rdi)
vpxor 288(%rsi), %ymm11, %ymm4
vpandn %ymm3, %ymm6, %ymm2
vpxor %ymm0, %ymm2, %ymm2
vmovdqu %ymm2, 32(%rdi)
vpandn %ymm7, %ymm3, %ymm2
vpxor %ymm6, %ymm2, %ymm6
vmovdqu %ymm6, 64(%rdi)
vpxor %ymm12, %ymm1, %ymm12
vpshufb kb_b6(%rip), %ymm4, %ymm6
vpandn %ymm0, %ymm10, %ymm4
vpandn %ymm10, %ymm7, %ymm10
vpxor %ymm7, %ymm4, %ymm0
vpxor %ymm3, %ymm10, %ymm10
vpxor 512(%rsi), %ymm5, %ymm4
vpxor 96(%rsi), %ymm8, %ymm3
vmovdqu %ymm10, 96(%rdi)
vpxor 320(%rsi), %ymm14, %ymm10
vpsllq $25, %ymm12, %ymm7
vmovdqu %ymm0, 128(%rdi)
vpshufb kb_b7(%rip), %ymm3, %ymm3
vpsrlq $39, %ymm12, %ymm12
vpsllq $9, %ymm4, %ymm0
vpor %ymm7, %ymm12, %ymm12
vpsrlq $55, %ymm4, %ymm4
vpsllq $31, %ymm10, %ymm2
vpor %ymm0, %ymm4, %ymm7
vpsrlq $33, %ymm10, %ymm10
vpandn %ymm3, %ymm12, %ymm4
vpor %ymm2, %ymm10, %ymm10
vpxor %ymm7, %ymm4, %ymm0
vpxor 32(%rsi), %ymm5, %ymm2
vmovdqu %ymm0, 256(%rdi)
vpxor 224(%rsi), %ymm1, %ymm0
vpandn %ymm10, %ymm6, %ymm4
vpxor %ymm3, %ymm4, %ymm4
vmovdqu %ymm4, 160(%rdi)
vpandn %ymm7, %ymm10, %ymm4
vpxor %ymm6, %ymm4, %ymm4
vpandn %ymm6, %ymm3, %ymm3
vmovdqu %ymm4, 192(%rdi)
vpandn %ymm12, %ymm7, %ymm6
vpxor %ymm12, %ymm3, %ymm12
vpxor 416(%rsi), %ymm8, %ymm3
vpsrlq $30, %ymm0, %ymm7
vpxor %ymm10, %ymm6, %ymm10
vmovdqu %ymm12, 288(%rdi)
vpsllq $34, %ymm0, %ymm12
vpxor 608(%rsi), %ymm11, %ymm0
vpsllq $29, %ymm2, %ymm4
vpor %ymm12, %ymm7, %ymm12
vmovdqu %ymm10, 224(%rdi)
vpxor %ymm9, %ymm14, %ymm10
vpsrlq $35, %ymm2, %ymm7
vpsrlq $11, %ymm3, %ymm9
vpor %ymm4, %ymm7, %ymm7
vpsllq $53, %ymm3, %ymm4
vpsrlq $18, %ymm10, %ymm3
vpor %ymm4, %ymm9, %ymm6
vpsllq $46, %ymm10, %ymm10
vpsllq $36, %ymm0, %ymm9
vpandn %ymm12, %ymm7, %ymm4
vpor %ymm10, %ymm3, %ymm10
vpsrlq $28, %ymm0, %ymm0
vpandn %ymm6, %ymm12, %ymm2
vpor %ymm9, %ymm0, %ymm9
vpxor %ymm7, %ymm2, %ymm3
vpandn %ymm7, %ymm10, %ymm0
vpxor %ymm10, %ymm4, %ymm4
vmovdqu %ymm4, 448(%rdi)
vpandn %ymm10, %ymm9, %ymm10
vpxor %ymm9, %ymm0, %ymm2
vpandn %ymm9, %ymm6, %ymm4
vpxor 352(%rsi), %ymm5, %ymm9
vpxor %ymm12, %ymm4, %ymm12
vpxor %ymm6, %ymm10, %ymm10
vmovdqu %ymm2, 416(%rdi)
vpxor 128(%rsi), %ymm11, %ymm0
vpxor 160(%rsi), %ymm14, %ymm4
vmovdqu %ymm3, 320(%rdi)
vpxor 544(%rsi), %ymm1, %ymm3
vpsrlq $26, %ymm9, %ymm7
vpsllq $38, %ymm9, %ymm9
vpor %ymm9, %ymm7, %ymm7
vmovdqu %ymm12, 352(%rdi)
vpsrlq $9, %ymm0, %ymm12
vpsllq $55, %ymm0, %ymm2
vpor %ymm2, %ymm12, %ymm12
vmovdqu %ymm10, 384(%rdi)
vpxor %ymm15, %ymm8, %ymm15
vpsllq $43, %ymm3, %ymm10
vpsrlq $21, %ymm3, %ymm2
vpor %ymm10, %ymm2, %ymm10
vpsllq $20, %ymm15, %ymm6
vpsrlq $44, %ymm15, %ymm15
vpandn %ymm4, %ymm12, %ymm3
vpor %ymm6, %ymm15, %ymm15
vpandn %ymm7, %ymm4, %ymm9
vpandn %ymm10, %ymm7, %ymm6
vpxor %ymm4, %ymm6, %ymm4
vpxor %ymm15, %ymm3, %ymm6
vpxor %ymm12, %ymm9, %ymm0
vpandn %ymm12, %ymm15, %ymm12
vpandn %ymm15, %ymm10, %ymm15
vpxor %ymm10, %ymm12, %ymm12
vpxor 128(%rdi), %ymm6, %ymm10
vmovdqu %ymm6, 608(%rdi)
vpxor 32(%rdi), %ymm4, %ymm9
vpxor %ymm7, %ymm15, %ymm15
vpxor 0(%rdi), %ymm0, %ymm2
vmovdqu %ymm4, 512(%rdi)
vpxor 96(%rdi), %ymm12, %ymm3
vmovdqu %ymm12, 576(%rdi)
vpxor 192(%rdi), %ymm9, %ymm12
vpxor 64(%rdi), %ymm15, %ymm7
vmovdqu %ymm15, 544(%rdi)
vpxor 160(%rdi), %ymm2, %ymm15
vmovdqu %ymm0, 480(%rdi)
vpxor 64(%rsi), %ymm1, %ymm6
vpxor 256(%rsi), %ymm8, %ymm8
vpxor 448(%rsi), %ymm11, %ymm4
vpxor 224(%rdi), %ymm7, %ymm11
vpxor 480(%rsi), %ymm14, %ymm14
vpsllq $19, %ymm8, %ymm9
vpxor 288(%rdi), %ymm10, %ymm10
vpsrlq $45, %ymm8, %ymm2
vpor %ymm9, %ymm2, %ymm8
vpsllq $3, %ymm4, %ymm1
vpsrlq $61, %ymm4, %ymm2
vpxor 256(%rdi), %ymm3, %ymm0
vpor %ymm1, %ymm2, %ymm1
vpsrlq $59, %ymm14, %ymm2
vpsllq $5, %ymm14, %ymm14
vpxor 352(%rdi), %ymm12, %ymm12
vpxor 448(%rdi), %ymm10, %ymm10
vpxor 416(%rdi), %ymm0, %ymm0
vpsllq $26, %ymm6, %ymm9
vpsrlq $38, %ymm6, %ymm3
vpor %ymm9, %ymm3, %ymm7
vpxor 320(%rdi), %ymm15, %ymm15
vpxor %ymm13, %ymm5, %ymm13
vpor %ymm14, %ymm2, %ymm14
vpxor 384(%rdi), %ymm11, %ymm11
vpsrlq $34, %ymm13, %ymm9
vpsllq $30, %ymm13, %ymm13
vpandn %ymm1, %ymm8, %ymm6
vpor %ymm13, %ymm9, %ymm13
vpandn %ymm8, %ymm7, %ymm3
vpxor %ymm7, %ymm6, %ymm5
vpandn %ymm14, %ymm1, %ymm4
vpxor %ymm8, %ymm4, %ymm6
vpandn %ymm7, %ymm13, %ymm4
vpxor %ymm13, %ymm3, %ymm9
vpandn %ymm13, %ymm14, %ymm13
vpxor %ymm14, %ymm4, %ymm8
vpxor %ymm1, %ymm13, %ymm7
vpxor %ymm6, %ymm12, %ymm1
vpxor %ymm9, %ymm10, %ymm4
vpxor %ymm8, %ymm0, %ymm3
vpxor %ymm7, %ymm11, %ymm2
vpxor %ymm5, %ymm15, %ymm0
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.globl kD_30_1
.p2align 4
kD_30_1:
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
vpsrlq $63, %ymm2, %ymm14
vpsrlq $63, %ymm3, %ymm10
vpaddq %ymm3, %ymm3, %ymm15
vpaddq %ymm4, %ymm4, %ymm13
vpxor %ymm0, %ymm14, %ymm11
vpxor %ymm1, %ymm10, %ymm10
vpsrlq $63, %ymm1, %ymm12
vpxor %ymm15, %ymm10, %ymm10
vpaddq %ymm1, %ymm1, %ymm14
vpxor %ymm4, %ymm12, %ymm12
vpsrlq $63, %ymm4, %ymm15
vpxor %ymm14, %ymm12, %ymm12
vpxor %ymm2, %ymm15, %ymm14
vpaddq %ymm2, %ymm2, %ymm15
vpxor 384(%rdi), %ymm10, %ymm4
vpxor %ymm15, %ymm11, %ymm15
vpxor %ymm13, %ymm14, %ymm14
vpsrlq $63, %ymm0, %ymm13
vpaddq %ymm0, %ymm0, %ymm11
vpxor %ymm3, %ymm13, %ymm13
vpsrlq $49, %ymm4, %ymm2
vpsllq $15, %ymm4, %ymm3
vpxor 192(%rdi), %ymm15, %ymm1
vpxor %ymm11, %ymm13, %ymm11
vpor %ymm3, %ymm2, %ymm13
vpxor 576(%rdi), %ymm14, %ymm0
vpxor 0(%rdi), %ymm12, %ymm3
vpshufb kb_b2(%rip), %ymm1, %ymm2
vpxor %ymm9, %ymm11, %ymm9
vpsllq $50, %ymm9, %ymm1
vpsllq $36, %ymm3, %ymm4
vpsrlq $28, %ymm3, %ymm3
vpor %ymm4, %ymm3, %ymm3
vpsllq $57, %ymm0, %ymm4
vpsrlq $7, %ymm0, %ymm0
vpor %ymm4, %ymm0, %ymm0
vpsrlq $14, %ymm9, %ymm9
vpor %ymm1, %ymm9, %ymm1
vpxor %ymm7, %ymm10, %ymm4
vpandn %ymm13, %ymm2, %ymm7
vpxor %ymm3, %ymm7, %ymm9
vpxor (%rdx), %ymm9, %ymm7
vmovdqu %ymm7, 0(%rsi)
vpxor 512(%rdi), %ymm15, %ymm9
vpandn %ymm0, %ymm13, %ymm7
vpxor %ymm2, %ymm7, %ymm7
vmovdqu %ymm7, 32(%rsi)
vpandn %ymm1, %ymm0, %ymm7
vpxor %ymm13, %ymm7, %ymm13
vmovdqu %ymm13, 64(%rsi)
vpandn %ymm2, %ymm3, %ymm13
vpandn %ymm3, %ymm1, %ymm2
vpxor 288(%rdi), %ymm11, %ymm7
vpxor %ymm0, %ymm2, %ymm3
vpxor %ymm1, %ymm13, %ymm13
vpxor 320(%rdi), %ymm12, %ymm0
vpsrlq $47, %ymm9, %ymm1
vmovdqu %ymm3, 96(%rsi)
vpsllq $17, %ymm9, %ymm3
vpshufb kb_b7(%rip), %ymm7, %ymm2
vpsrlq $31, %ymm4, %ymm9
vpor %ymm3, %ymm1, %ymm7
vmovdqu %ymm13, 128(%rsi)
vpsllq $33, %ymm4, %ymm13
vpsllq $39, %ymm0, %ymm1
vpxor 96(%rdi), %ymm14, %ymm3
vpor %ymm13, %ymm9, %ymm13
vpsrlq $25, %ymm0, %ymm4
vpxor 32(%rdi), %ymm15, %ymm0
vpor %ymm1, %ymm4, %ymm4
vpxor 608(%rdi), %ymm11, %ymm9
vpandn %ymm4, %ymm2, %ymm1
vpxor %ymm3, %ymm1, %ymm1
vmovdqu %ymm1, 160(%rsi)
vpandn %ymm7, %ymm4, %ymm1
vpxor %ymm2, %ymm1, %ymm1
vmovdqu %ymm1, 192(%rsi)
vpandn %ymm13, %ymm7, %ymm1
vpxor %ymm4, %ymm1, %ymm1
vmovdqu %ymm1, 224(%rsi)
vpxor %ymm5, %ymm12, %ymm4
vpandn %ymm2, %ymm3, %ymm1
vpandn %ymm3, %ymm13, %ymm3
vpxor 224(%rdi), %ymm10, %ymm5
vpxor %ymm7, %ymm3, %ymm2
vpxor %ymm13, %ymm1, %ymm13
vpsllq $37, %ymm0, %ymm3
vpsrlq $27, %ymm0, %ymm0
vmovdqu %ymm2, 256(%rsi)
vpor %ymm3, %ymm0, %ymm2
vpxor 416(%rdi), %ymm14, %ymm0
vpsllq $54, %ymm4, %ymm1
vpsrlq $10, %ymm4, %ymm4
vpor %ymm1, %ymm4, %ymm4
vmovdqu %ymm13, 288(%rsi)
vpsrlq $20, %ymm9, %ymm13
vpsllq $44, %ymm9, %ymm3
vpor %ymm3, %ymm13, %ymm13
vpsllq $42, %ymm5, %ymm3
vpsrlq $22, %ymm5, %ymm1
vpxor 128(%rdi), %ymm11, %ymm7
vpor %ymm3, %ymm1, %ymm5
vpandn %ymm2, %ymm4, %ymm3
vpsrlq $3, %ymm0, %ymm9
vpsllq $61, %ymm0, %ymm0
vpor %ymm0, %ymm9, %ymm9
vpxor %ymm8, %ymm14, %ymm1
vpxor %ymm13, %ymm3, %ymm3
vpxor 544(%rdi), %ymm10, %ymm8
vmovdqu %ymm3, 416(%rsi)
vpxor 160(%rdi), %ymm12, %ymm0
vpandn %ymm9, %ymm5, %ymm3
vpxor %ymm2, %ymm3, %ymm3
vmovdqu %ymm3, 320(%rsi)
vpandn %ymm13, %ymm9, %ymm3
vpxor %ymm5, %ymm3, %ymm3
vpandn %ymm5, %ymm2, %ymm2
vmovdqu %ymm3, 352(%rsi)
vpshufb kb_b1(%rip), %ymm0, %ymm5
vpandn %ymm4, %ymm13, %ymm13
vpxor %ymm4, %ymm2, %ymm0
vpxor 352(%rdi), %ymm15, %ymm4
vpxor %ymm9, %ymm13, %ymm13
vmovdqu %ymm0, 448(%rsi)
vpsllq $28, %ymm1, %ymm9
vpsrlq $36, %ymm1, %ymm3
vpor %ymm9, %ymm3, %ymm2
vmovdqu %ymm13, 384(%rsi)
vpsrlq $13, %ymm8, %ymm13
vpsllq $51, %ymm8, %ymm9
vpor %ymm9, %ymm13, %ymm13
vpsllq $63, %ymm7, %ymm3
vpsrlq $1, %ymm7, %ymm9
vpor %ymm3, %ymm9, %ymm1
vpandn %ymm2, %ymm13, %ymm8
vpsrlq $18, %ymm4, %ymm3
vpsllq $46, %ymm4, %ymm9
vpor %ymm9, %ymm3, %ymm9
vpandn %ymm1, %ymm2, %ymm4
vpandn %ymm5, %ymm1, %ymm7
vpxor %ymm2, %ymm7, %ymm3
vpxor %ymm9, %ymm8, %ymm7
vpxor %ymm13, %ymm4, %ymm8
vpandn %ymm13, %ymm9, %ymm13
vpandn %ymm9, %ymm5, %ymm2
vpxor %ymm5, %ymm13, %ymm13
vpxor 64(%rdi), %ymm10, %ymm10
vpxor 96(%rsi), %ymm8, %ymm9
vmovdqu %ymm8, 576(%rsi)
vpxor %ymm1, %ymm2, %ymm5
vpxor 64(%rsi), %ymm7, %ymm4
vpxor 32(%rsi), %ymm13, %ymm0
vmovdqu %ymm13, 512(%rsi)
vpxor 256(%rsi), %ymm9, %ymm13
vpxor 0(%rsi), %ymm5, %ymm9
vmovdqu %ymm7, 544(%rsi)
vpsllq $34, %ymm10, %ymm7
vpxor 224(%rsi), %ymm4, %ymm4
vpxor 192(%rsi), %ymm0, %ymm0
vmovdqu %ymm5, 480(%rsi)
vpsrlq $30, %ymm10, %ymm10
vpxor 448(%rdi), %ymm11, %ymm11
vpxor 480(%rdi), %ymm12, %ymm12
vpor %ymm7, %ymm10, %ymm10
vmovdqu %ymm3, 608(%rsi)
vpxor %ymm6, %ymm15, %ymm15
vpsllq $38, %ymm15, %ymm5
vpxor 128(%rsi), %ymm3, %ymm7
vpsrlq $26, %ymm15, %ymm15
vpxor 256(%rdi), %ymm14, %ymm14
vpsrlq $51, %ymm12, %ymm1
vpor %ymm5, %ymm15, %ymm15
vpsllq $13, %ymm12, %ymm12
vpxor 384(%rsi), %ymm4, %ymm5
vpor %ymm12, %ymm1, %ymm12
vpsrlq $37, %ymm14, %ymm2
vpxor 160(%rsi), %ymm9, %ymm1
vpsrlq $53, %ymm11, %ymm6
vpsllq $11, %ymm11, %ymm11
vpsllq $27, %ymm14, %ymm14
vpxor 416(%rsi), %ymm13, %ymm13
vpxor 288(%rsi), %ymm7, %ymm4
vpor %ymm11, %ymm6, %ymm11
vpandn %ymm15, %ymm12, %ymm7
vpor %ymm14, %ymm2, %ymm14
vpxor 352(%rsi), %ymm0, %ymm3
vpandn %ymm12, %ymm11, %ymm0
vpxor 320(%rsi), %ymm1, %ymm1
vpxor 448(%rsi), %ymm4, %ymm2
vpxor %ymm11, %ymm7, %ymm4
vpxor %ymm14, %ymm0, %ymm7
vpandn %ymm11, %ymm14, %ymm11
vpxor %ymm4, %ymm5, %ymm9
vpandn %ymm14, %ymm10, %ymm14
vpxor %ymm15, %ymm14, %ymm14
vpandn %ymm10, %ymm15, %ymm15
vpxor %ymm10, %ymm11, %ymm11
vpsrlq $63, %ymm9, %ymm10
vpxor %ymm12, %ymm15, %ymm12
vpaddq %ymm9, %ymm9, %ymm15
vpxor %ymm7, %ymm3, %ymm8
vpxor %ymm11, %ymm1, %ymm6
vpxor %ymm12, %ymm13, %ymm13
vpxor %ymm6, %ymm10, %ymm10
vpxor %ymm14, %ymm2, %ymm0
vpaddq %ymm8, %ymm8, %ymm3
vpxor %ymm15, %ymm10, %ymm10
vpsrlq $63, %ymm13, %ymm15
vpsrlq $63, %ymm8, %ymm2
vpaddq %ymm13, %ymm13, %ymm5
vpxor %ymm8, %ymm15, %ymm15
vpxor %ymm0, %ymm2, %ymm8
vpaddq %ymm0, %ymm0, %ymm2
vpxor %ymm5, %ymm15, %ymm15
vpxor %ymm3, %ymm8, %ymm1
vpsrlq $63, %ymm0, %ymm8
vpsrlq $63, %ymm6, %ymm5
vpxor %ymm9, %ymm8, %ymm3
vpxor %ymm13, %ymm5, %ymm13
vpaddq %ymm6, %ymm6, %ymm8
vpxor 0(%rsi), %ymm1, %ymm6
vpxor %ymm2, %ymm3, %ymm2
vpxor %ymm8, %ymm13, %ymm13
vpxor 192(%rsi), %ymm10, %ymm9
vpxor 384(%rsi), %ymm15, %ymm5
vpxor %ymm14, %ymm13, %ymm14
vpsllq $28, %ymm6, %ymm3
vpsrlq $36, %ymm6, %ymm6
vpxor 576(%rsi), %ymm2, %ymm0
vpor %ymm3, %ymm6, %ymm3
vpshufb kb_b1(%rip), %ymm9, %ymm6
vpsrlq $57, %ymm5, %ymm8
vpsllq $7, %ymm5, %ymm5
vpor %ymm5, %ymm8, %ymm9
vpsrlq $15, %ymm0, %ymm5
vpsllq $49, %ymm0, %ymm8
vpor %ymm8, %ymm5, %ymm0
vpandn %ymm9, %ymm6, %ymm8
vpsllq $42, %ymm14, %ymm5
vpsrlq $22, %ymm14, %ymm14
vpor %ymm5, %ymm14, %ymm14
vpxor %ymm3, %ymm8, %ymm5
vpxor 32(%rdx), %ymm5, %ymm5
vmovdqu %ymm5, 0(%rdi)
vpxor %ymm4, %ymm15, %ymm8
vpxor 288(%rsi), %ymm13, %ymm5
vpandn %ymm0, %ymm9, %ymm4
vpxor %ymm6, %ymm4, %ymm4
vmovdqu %ymm4, 32(%rdi)
vpandn %ymm14, %ymm0, %ymm4
vpxor %ymm9, %ymm4, %ymm4
vmovdqu %ymm4, 64(%rdi)
vpandn %ymm6, %ymm3, %ymm6
vpshufb kb_b6(%rip), %ymm5, %ymm4
vpandn %ymm3, %ymm14, %ymm9
vpxor 320(%rsi), %ymm1, %ymm5
vpxor %ymm14, %ymm6, %ymm14
vpxor %ymm0, %ymm9, %ymm3
vpxor 512(%rsi), %ymm10, %ymm9
vpxor 96(%rsi), %ymm2, %ymm0
vmovdqu %ymm14, 128(%rdi)
vpsrlq $33, %ymm5, %ymm14
vmovdqu %ymm3, 96(%rdi)
vpshufb kb_b7(%rip), %ymm0, %ymm6
vpsllq $31, %ymm5, %ymm3
vpsrlq $55, %ymm9, %ymm0
vpor %ymm3, %ymm14, %ymm14
vpsllq $9, %ymm9, %ymm3
vpxor 416(%rsi), %ymm2, %ymm9
vpor %ymm3, %ymm0, %ymm5
vpxor 32(%rsi), %ymm10, %ymm0
vpsllq $25, %ymm8, %ymm3
vpsrlq $39, %ymm8, %ymm8
vpor %ymm3, %ymm8, %ymm3
vpandn %ymm14, %ymm4, %ymm8
vpxor %ymm6, %ymm8, %ymm8
vmovdqu %ymm8, 160(%rdi)
vpandn %ymm5, %ymm14, %ymm8
vpxor %ymm4, %ymm8, %ymm8
vmovdqu %ymm8, 192(%rdi)
vpandn %ymm3, %ymm5, %ymm8
vpxor %ymm14, %ymm8, %ymm14
vmovdqu %ymm14, 224(%rdi)
vpxor %ymm11, %ymm1, %ymm14
vpandn %ymm4, %ymm6, %ymm11
vpandn %ymm6, %ymm3, %ymm4
vpxor 224(%rsi), %ymm15, %ymm8
vpxor %ymm3, %ymm11, %ymm11
vpxor %ymm5, %ymm4, %ymm5
vpxor 608(%rsi), %ymm13, %ymm4
vpsllq $53, %ymm9, %ymm3
vmovdqu %ymm5, 256(%rdi)
vpsrlq $11, %ymm9, %ymm6
vpsrlq $18, %ymm14, %ymm9
vpor %ymm3, %ymm6, %ymm3
vmovdqu %ymm11, 288(%rdi)
vpsllq $46, %ymm14, %ymm11
vpsrlq $35, %ymm0, %ymm14
vpor %ymm11, %ymm9, %ymm11
vpsllq $29, %ymm0, %ymm9
vpsllq $34, %ymm8, %ymm6
vpor %ymm9, %ymm14, %ymm14
vpsrlq $30, %ymm8, %ymm0
vpsllq $36, %ymm4, %ymm9
vpxor 128(%rsi), %ymm13, %ymm8
vpor %ymm6, %ymm0, %ymm6
vpsrlq $28, %ymm4, %ymm5
vpxor 352(%rsi), %ymm10, %ymm0
vpor %ymm9, %ymm5, %ymm5
vpxor %ymm12, %ymm2, %ymm12
vpxor 544(%rsi), %ymm15, %ymm4
vpandn %ymm3, %ymm6, %ymm9
vpxor %ymm14, %ymm9, %ymm9
vmovdqu %ymm9, 320(%rdi)
vpandn %ymm5, %ymm3, %ymm9
vpxor %ymm6, %ymm9, %ymm9
vmovdqu %ymm9, 352(%rdi)
vpandn %ymm11, %ymm5, %ymm9
vpxor %ymm3, %ymm9, %ymm9
vmovdqu %ymm9, 384(%rdi)
vpandn %ymm6, %ymm14, %ymm6
vpandn %ymm14, %ymm11, %ymm14
vpsllq $20, %ymm12, %ymm9
vpxor %ymm11, %ymm6, %ymm11
vpxor %ymm5, %ymm14, %ymm14
vpsrlq $44, %ymm12, %ymm12
vpsrlq $26, %ymm0, %ymm5
vpor %ymm9, %ymm12, %ymm12
vmovdqu %ymm11, 448(%rdi)
vpsllq $38, %ymm0, %ymm11
vpsllq $43, %ymm4, %ymm6
vpxor 160(%rsi), %ymm1, %ymm3
vpor %ymm11, %ymm5, %ymm11
vmovdqu %ymm14, 416(%rdi)
vpsrlq $21, %ymm4, %ymm14
vpsrlq $9, %ymm8, %ymm0
vpor %ymm6, %ymm14, %ymm14
vpsllq $55, %ymm8, %ymm8
vpandn %ymm11, %ymm3, %ymm9
vpor %ymm8, %ymm0, %ymm5
vpandn %ymm12, %ymm14, %ymm4
vpxor 64(%rsi), %ymm15, %ymm15
vpandn %ymm14, %ymm11, %ymm0
vpxor %ymm11, %ymm4, %ymm11
vpxor %ymm5, %ymm9, %ymm4
vpxor %ymm3, %ymm0, %ymm8
vpandn %ymm3, %ymm5, %ymm0
vpxor %ymm12, %ymm0, %ymm6
vpandn %ymm5, %ymm12, %ymm12
vpxor 32(%rdi), %ymm8, %ymm0
vmovdqu %ymm8, 512(%rdi)
vpxor 0(%rdi), %ymm4, %ymm8
vpxor %ymm14, %ymm12, %ymm14
vpxor 64(%rdi), %ymm11, %ymm12
vmovdqu %ymm4, 480(%rdi)
vpxor 256(%rsi), %ymm2, %ymm2
vpsrlq $38, %ymm15, %ymm3
vmovdqu %ymm11, 544(%rdi)
vpxor 448(%rsi), %ymm13, %ymm11
vpxor 160(%rdi), %ymm8, %ymm13
vpsllq $26, %ymm15, %ymm15
vpor %ymm15, %ymm3, %ymm15
vpxor 128(%rdi), %ymm6, %ymm8
vpxor 96(%rdi), %ymm14, %ymm9
vmovdqu %ymm14, 576(%rdi)
vpsrlq $45, %ymm2, %ymm14
vpxor 480(%rsi), %ymm1, %ymm4
vmovdqu %ymm6, 608(%rdi)
vpxor %ymm7, %ymm10, %ymm10
vpxor 224(%rdi), %ymm12, %ymm12
vpsllq $3, %ymm11, %ymm6
vpxor 192(%rdi), %ymm0, %ymm5
vpxor 256(%rdi), %ymm9, %ymm7
vpsllq $19, %ymm2, %ymm2
vpsrlq $61, %ymm11, %ymm11
vpor %ymm2, %ymm14, %ymm14
vpxor 288(%rdi), %ymm8, %ymm2
vpsllq $5, %ymm4, %ymm0
vpor %ymm6, %ymm11, %ymm11
vpsrlq $34, %ymm10, %ymm6
vpsllq $30, %ymm10, %ymm10
vpxor 416(%rdi), %ymm7, %ymm7
vpxor 352(%rdi), %ymm5, %ymm1
vpor %ymm10, %ymm6, %ymm10
vpsrlq $59, %ymm4, %ymm5
vpxor 448(%rdi), %ymm2, %ymm4
vpxor 320(%rdi), %ymm13, %ymm13
vpor %ymm0, %ymm5, %ymm3
vpandn %ymm11, %ymm14, %ymm5
vpandn %ymm15, %ymm10, %ymm0
vpxor 384(%rdi), %ymm12, %ymm12
vpxor %ymm15, %ymm5, %ymm5
vpandn %ymm14, %ymm15, %ymm15
vpxor %ymm3, %ymm0, %ymm8
vpandn %ymm3, %ymm11, %ymm9
vpxor %ymm14, %ymm9, %ymm6
vpxor %ymm10, %ymm15, %ymm9
vpandn %ymm10, %ymm3, %ymm14
vpxor %ymm5, %ymm13, %ymm0
vpxor %ymm8, %ymm7, %ymm3
vpxor %ymm11, %ymm14, %ymm7
vpxor %ymm9, %ymm4, %ymm4
vpxor %ymm6, %ymm1, %ymm1
vpxor %ymm7, %ymm12, %ymm2
add $64, %rdx
cmp %rcx, %rdx
jne 1b
vmovdqu %ymm5, 640(%rdi)
vmovdqu %ymm6, 672(%rdi)
vmovdqu %ymm7, 704(%rdi)
vmovdqu %ymm8, 736(%rdi)
vmovdqu %ymm9, 768(%rdi)
vzeroupper
ret

.text
