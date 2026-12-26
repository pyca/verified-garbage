// Unproven benchmark prototype: crypto-notes' one-state AVX-512 Keccak rounds in our Lean generator's lines layout (bench/ branch only).
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_keccak_absorb_blocks_avx512() {
    core::arch::naked_asm!(
        r#"mov r11, 1
mov rcx, r15
shr rcx, 3
shl r11, cl
sub r11, 1
lea r8, [rip + .Lvglnb_tbl]
mov rax, 8
kmovq k2, rax
mov rax, 18
kmovq k3, rax
mov rax, 4
kmovq k4, rax
mov rax, 16
kmovq k5, rax
mov rax, 31
kmovw k1, eax
vmovdqu64 zmm9 {{k1}}{{z}}, ZMMWORD PTR [rdi]
kmovw k1, eax
vmovdqu64 zmm10 {{k1}}{{z}}, ZMMWORD PTR [rdi+40]
kmovw k1, eax
vmovdqu64 zmm11 {{k1}}{{z}}, ZMMWORD PTR [rdi+80]
kmovw k1, eax
vmovdqu64 zmm12 {{k1}}{{z}}, ZMMWORD PTR [rdi+120]
kmovw k1, eax
vmovdqu64 zmm13 {{k1}}{{z}}, ZMMWORD PTR [rdi+160]
vpblendmq zmm0 {{k4}}, zmm9, zmm10
vpblendmq zmm0 {{k2}}, zmm0, zmm12
vpblendmq zmm0 {{k5}}, zmm0, zmm13
vpblendmq zmm1 {{k4}}, zmm13, zmm9
vpblendmq zmm1 {{k2}}, zmm1, zmm11
vpblendmq zmm1 {{k5}}, zmm1, zmm12
vpblendmq zmm2 {{k4}}, zmm12, zmm13
vpblendmq zmm2 {{k2}}, zmm2, zmm10
vpblendmq zmm2 {{k5}}, zmm2, zmm11
vpblendmq zmm3 {{k4}}, zmm11, zmm12
vpblendmq zmm3 {{k2}}, zmm3, zmm9
vpblendmq zmm3 {{k5}}, zmm3, zmm10
vpblendmq zmm4 {{k4}}, zmm10, zmm11
vpblendmq zmm4 {{k2}}, zmm4, zmm13
vpblendmq zmm4 {{k5}}, zmm4, zmm9
vmovdqu32 zmm8, ZMMWORD PTR [r8]
vmovdqu32 zmm6, ZMMWORD PTR [r8+40]
vmovdqu32 zmm5, ZMMWORD PTR [r8+80]
vmovdqu32 zmm7, ZMMWORD PTR [r8+120]
mov rcx, -192
20:
21:
vmovdqu32 zmm31, ZMMWORD PTR [r8+160]
vmovdqa64 zmm29, zmm1
vpternlogq zmm29, zmm2, zmm3, 150
vpblendmq zmm22 {{k3}}, zmm0, zmm2
vpternlogq zmm29, zmm4, zmm0, 150
vpermq zmm16, zmm5, zmm29
vprorq zmm13, zmm16, 63
vmovdqu32 zmm27, ZMMWORD PTR [r8+200]
vmovdqu32 zmm20, ZMMWORD PTR [r8+240]
vpblendmq zmm2 {{k3}}, zmm2, zmm4
vpblendmq zmm25 {{k3}}, zmm1, zmm3
vpermq zmm19, zmm8, zmm29
vpternlogq zmm25, zmm19, zmm13, 150
vprolvq zmm28, zmm25, ZMMWORD PTR [r8+280]
vpblendmq zmm21 {{k3}}, zmm3, zmm0
vpternlogq zmm2, zmm19, zmm13, 150
vprolvq zmm23, zmm2, ZMMWORD PTR [r8+320]
vpternlogq zmm22, zmm19, zmm13, 150
vprolvq zmm14, zmm22, ZMMWORD PTR [r8+360]
vpermi2q zmm27, zmm28, zmm23
vmovdqa64 zmm10, zmm27
vpternlogq zmm21, zmm19, zmm13, 150
vprolvq zmm15, zmm21, ZMMWORD PTR [r8+400]
vpermi2q zmm31, zmm23, zmm15
vpblendmq zmm25 {{k3}}, zmm4, zmm1
vmovdqu32 zmm1, ZMMWORD PTR [r8+440]
vpternlogq zmm25, zmm19, zmm13, 150
vprolvq zmm9, zmm25, ZMMWORD PTR [r8+480]
vpermi2q zmm20, zmm14, zmm28
vpermi2q zmm1, zmm15, zmm9
vpblendmq zmm15 {{k2}}, zmm14, zmm9
vmovdqa64 zmm2, zmm15
vpternlogq zmm15, zmm27, zmm1, 210
vpternlogq zmm27, zmm1, zmm20, 210
vpternlogq zmm1, zmm20, zmm31, 210
vpternlogq zmm20, zmm31, zmm2, 210
vpermq zmm4, zmm8, zmm20
vpermq zmm17, zmm7, zmm27
vpternlogq zmm31, zmm2, zmm10, 210
vmovdqa64 zmm23, zmm17
vpermq zmm24, zmm5, zmm1
vpxorq zmm15, zmm15, ZMMWORD PTR [r8+rcx*8+2688]
vpermq zmm29, zmm6, zmm31
vpternlogq zmm23, zmm24, zmm4, 150
vpternlogq zmm23, zmm29, zmm15, 150
vpermq zmm26, zmm6, zmm23
vprorq zmm10, zmm26, 63
vpermq zmm27, zmm7, zmm23
vpternlogq zmm17, zmm27, zmm10, 150
vprolvq zmm11, zmm17, ZMMWORD PTR [r8+520]
vpternlogq zmm29, zmm27, zmm10, 150
vprolvq zmm30, zmm29, ZMMWORD PTR [r8+560]
vpternlogq zmm4, zmm27, zmm10, 150
vprolvq zmm4, zmm4, ZMMWORD PTR [r8+600]
vpternlogq zmm24, zmm27, zmm10, 150
vprolvq zmm14, zmm24, ZMMWORD PTR [r8+640]
vpermq zmm1, zmm6, zmm4
vmovdqa64 zmm16, zmm1
vpternlogq zmm15, zmm27, zmm10, 150
vprolvq zmm9, zmm15, ZMMWORD PTR [r8+680]
vmovdqa64 zmm29, zmm9
vpermq zmm28, zmm8, zmm11
vpermq zmm20, zmm7, zmm14
vmovdqu32 zmm4, ZMMWORD PTR [r8+720]
vpternlogq zmm9, zmm1, zmm28, 210
vpermq zmm27, zmm5, zmm30
vpternlogq zmm1, zmm28, zmm27, 210
vpternlogq zmm28, zmm27, zmm20, 210
vpermq zmm24, zmm8, zmm1
vpermq zmm10, zmm7, zmm28
vpternlogq zmm27, zmm20, zmm29, 210
vpermq zmm14, zmm6, zmm27
vmovdqa64 zmm11, zmm24
vpternlogq zmm20, zmm29, zmm16, 210
vmovdqu32 zmm0, ZMMWORD PTR [r8+760]
vpxorq zmm9, zmm9, ZMMWORD PTR [r8+rcx*8+2752]
vpermq zmm29, zmm5, zmm20
vpternlogq zmm11, zmm10, zmm14, 150
vpternlogq zmm11, zmm29, zmm9, 150
vpermq zmm18, zmm5, zmm11
vpermq zmm26, zmm8, zmm11
vprorq zmm22, zmm18, 63
vpternlogq zmm29, zmm26, zmm22, 150
vprolvq zmm11, zmm29, ZMMWORD PTR [r8+800]
vpternlogq zmm24, zmm26, zmm22, 150
vprolvq zmm16, zmm24, ZMMWORD PTR [r8+840]
vpternlogq zmm14, zmm26, zmm22, 150
vprolvq zmm12, zmm14, ZMMWORD PTR [r8+880]
vpternlogq zmm10, zmm26, zmm22, 150
vprolvq zmm24, zmm10, ZMMWORD PTR [r8+920]
vpermq zmm13, zmm5, zmm24
vmovdqa64 zmm17, zmm13
vpermq zmm24, zmm6, zmm11
vmovdqu32 zmm3, ZMMWORD PTR [r8+960]
vpermq zmm20, zmm7, zmm16
vpermq zmm18, zmm8, zmm12
vpternlogq zmm9, zmm26, zmm22, 150
vprolvq zmm9, zmm9, ZMMWORD PTR [r8+1000]
vmovdqa64 zmm27, zmm9
vpternlogq zmm9, zmm13, zmm24, 210
vpternlogq zmm13, zmm24, zmm20, 210
vpermi2q zmm0, zmm9, zmm13
vpternlogq zmm24, zmm20, zmm18, 210
vpternlogq zmm20, zmm18, zmm27, 210
vpternlogq zmm18, zmm27, zmm17, 210
vmovdqu32 zmm1, ZMMWORD PTR [r8+1040]
vpermi2q zmm3, zmm20, zmm18
vmovdqu32 zmm2, ZMMWORD PTR [r8+1080]
vpermi2q zmm2, zmm24, zmm20
vpermi2q zmm1, zmm13, zmm24
vpermi2q zmm4, zmm9, zmm18
vpxorq zmm0, zmm0, ZMMWORD PTR [r8+rcx*8+2816]
add rcx, 24
jne 21b
cmp r14, r15
jb 22f
mov r10, r11
kmovw k1, r10d
vmovdqu64 zmm9 {{k1}}{{z}}, ZMMWORD PTR [r13]
mov r10, r11
shr r10, 5
kmovw k1, r10d
vmovdqu64 zmm10 {{k1}}{{z}}, ZMMWORD PTR [r13+40]
mov r10, r11
shr r10, 10
kmovw k1, r10d
vmovdqu64 zmm11 {{k1}}{{z}}, ZMMWORD PTR [r13+80]
mov r10, r11
shr r10, 15
kmovw k1, r10d
vmovdqu64 zmm12 {{k1}}{{z}}, ZMMWORD PTR [r13+120]
mov r10, r11
shr r10, 20
kmovw k1, r10d
vmovdqu64 zmm13 {{k1}}{{z}}, ZMMWORD PTR [r13+160]
vpblendmq zmm14 {{k4}}, zmm9, zmm10
vpblendmq zmm14 {{k2}}, zmm14, zmm12
vpblendmq zmm14 {{k5}}, zmm14, zmm13
vpxorq zmm0, zmm0, zmm14
vpblendmq zmm14 {{k4}}, zmm13, zmm9
vpblendmq zmm14 {{k2}}, zmm14, zmm11
vpblendmq zmm14 {{k5}}, zmm14, zmm12
vpxorq zmm1, zmm1, zmm14
vpblendmq zmm14 {{k4}}, zmm12, zmm13
vpblendmq zmm14 {{k2}}, zmm14, zmm10
vpblendmq zmm14 {{k5}}, zmm14, zmm11
vpxorq zmm2, zmm2, zmm14
vpblendmq zmm14 {{k4}}, zmm11, zmm12
vpblendmq zmm14 {{k2}}, zmm14, zmm9
vpblendmq zmm14 {{k5}}, zmm14, zmm10
vpxorq zmm3, zmm3, zmm14
vpblendmq zmm14 {{k4}}, zmm10, zmm11
vpblendmq zmm14 {{k2}}, zmm14, zmm13
vpblendmq zmm14 {{k5}}, zmm14, zmm9
vpxorq zmm4, zmm4, zmm14
add r13, r15
sub r14, r15
mov rcx, -192
22:
test rcx, rcx
jne 20b
vpblendmq zmm9 {{k4}}, zmm0, zmm1
vpblendmq zmm9 {{k2}}, zmm9, zmm3
vpblendmq zmm9 {{k5}}, zmm9, zmm4
vpblendmq zmm10 {{k4}}, zmm4, zmm0
vpblendmq zmm10 {{k2}}, zmm10, zmm2
vpblendmq zmm10 {{k5}}, zmm10, zmm3
vpblendmq zmm11 {{k4}}, zmm3, zmm4
vpblendmq zmm11 {{k2}}, zmm11, zmm1
vpblendmq zmm11 {{k5}}, zmm11, zmm2
vpblendmq zmm12 {{k4}}, zmm2, zmm3
vpblendmq zmm12 {{k2}}, zmm12, zmm0
vpblendmq zmm12 {{k5}}, zmm12, zmm1
vpblendmq zmm13 {{k4}}, zmm1, zmm2
vpblendmq zmm13 {{k2}}, zmm13, zmm4
vpblendmq zmm13 {{k5}}, zmm13, zmm0
mov rax, 31
kmovw k1, eax
vmovdqu64 ZMMWORD PTR [rdi] {{k1}}, zmm9
kmovw k1, eax
vmovdqu64 ZMMWORD PTR [rdi+40] {{k1}}, zmm10
kmovw k1, eax
vmovdqu64 ZMMWORD PTR [rdi+80] {{k1}}, zmm11
kmovw k1, eax
vmovdqu64 ZMMWORD PTR [rdi+120] {{k1}}, zmm12
kmovw k1, eax
vmovdqu64 ZMMWORD PTR [rdi+160] {{k1}}, zmm13
vzeroupper
ret
.pushsection .rodata.vglnb,"a",@progbits
.p2align 6
.Lvglnb_tbl:
.quad 4, 0, 1, 2, 3, 2, 3, 4
.quad 0, 1, 1, 2, 3, 4, 0, 3
.quad 4, 0, 1, 2, 12, 8, 9, 10
.quad 3, 9, 10, 3, 12, 8, 3, 12
.quad 8, 9, 10, 18, 10, 62, 25, 20
.quad 41, 44, 61, 55, 27, 0, 45, 6
.quad 21, 39, 3, 1, 15, 28, 14, 10
.quad 3, 12, 8, 9, 36, 2, 43, 56
.quad 8, 41, 56, 1, 20, 43, 3, 21
.quad 2, 27, 6, 18, 28, 44, 39, 15
.quad 36, 25, 45, 14, 62, 0, 55, 10
.quad 8, 61, 12, 4, 3, 9, 8, 0
.quad 8, 12, 2, 1, 18, 45, 43, 55
.quad 27, 36, 1, 61, 21, 39, 41, 10
.quad 6, 28, 14, 3, 44, 62, 56, 8
.quad 3, 11, 10, 0, 4, 0, 2, 15
.quad 25, 20, 1, 9, 8, 3, 2, 2
.quad 10, 9, 4, 3, 0, 0, 0, 0
.quad 1, 0, 0, 0, 0, 0, 0, 0
.quad 32898, 0, 0, 0, 0, 0, 0, 0
.quad 9223372036854808714, 0, 0, 0, 0, 0, 0, 0
.quad 9223372039002292224, 0, 0, 0, 0, 0, 0, 0
.quad 32907, 0, 0, 0, 0, 0, 0, 0
.quad 2147483649, 0, 0, 0, 0, 0, 0, 0
.quad 9223372039002292353, 0, 0, 0, 0, 0, 0, 0
.quad 9223372036854808585, 0, 0, 0, 0, 0, 0, 0
.quad 138, 0, 0, 0, 0, 0, 0, 0
.quad 136, 0, 0, 0, 0, 0, 0, 0
.quad 2147516425, 0, 0, 0, 0, 0, 0, 0
.quad 2147483658, 0, 0, 0, 0, 0, 0, 0
.quad 2147516555, 0, 0, 0, 0, 0, 0, 0
.quad 9223372036854775947, 0, 0, 0, 0, 0, 0, 0
.quad 9223372036854808713, 0, 0, 0, 0, 0, 0, 0
.quad 9223372036854808579, 0, 0, 0, 0, 0, 0, 0
.quad 9223372036854808578, 0, 0, 0, 0, 0, 0, 0
.quad 9223372036854775936, 0, 0, 0, 0, 0, 0, 0
.quad 32778, 0, 0, 0, 0, 0, 0, 0
.quad 9223372039002259466, 0, 0, 0, 0, 0, 0, 0
.quad 9223372039002292353, 0, 0, 0, 0, 0, 0, 0
.quad 9223372036854808704, 0, 0, 0, 0, 0, 0, 0
.quad 2147483649, 0, 0, 0, 0, 0, 0, 0
.quad 9223372039002292232, 0, 0, 0, 0, 0, 0, 0
.popsection"#,
    )
}
