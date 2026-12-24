//! bench/ only: a prototype of [k]P on P-384 by the slope-plane shared comb, unverified.
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_comb384() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm29, YMMWORD PTR [rip+97f+0]
vmovdqu64 YMMWORD PTR [rdi+8192], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rip+97f+32]
vmovdqu64 YMMWORD PTR [rdi+8224], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rip+97f+64]
vmovdqu64 YMMWORD PTR [rdi+8256], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rip+97f+96]
vmovdqu64 YMMWORD PTR [rdi+8288], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rip+97f+128]
vmovdqu64 YMMWORD PTR [rdi+8384], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rip+97f+160]
vmovdqu64 YMMWORD PTR [rdi+8416], ymm29
mov r8, QWORD PTR [rdi+1552]
mov r9, QWORD PTR [rdi+1560]
mov r11, QWORD PTR [rdi+1568]
mov r12, QWORD PTR [rdi+1576]
mov r13, QWORD PTR [rdi+1584]
mov r14, QWORD PTR [rdi+1592]
shrd r8, r9, 1
shrd r9, r11, 1
shrd r11, r12, 1
shrd r12, r13, 1
shrd r13, r14, 1
shr r14, 1
sub r9, 1
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
mov rax, 1
shl rax, 63
add r14, rax
mov QWORD PTR [rdi+8320], r8
mov QWORD PTR [rdi+8328], r9
mov QWORD PTR [rdi+8336], r11
mov QWORD PTR [rdi+8344], r12
mov QWORD PTR [rdi+8352], r13
mov QWORD PTR [rdi+8360], r14
push rsi
lea rsi, [rip+201f]
call 98f
pop rsi
mov eax, 12
kmovw k2, eax
mov eax, 8
kmovw k3, eax
mov eax, 14
kmovw k4, eax
mov eax, 2
kmovw k5, eax
mov eax, 4
kmovw k6, eax
lea rdx, [rdi+14848]
call 57f
call 61f
lea rdx, [rdi+16384]
call 57f
mov ebx, 63
62:
call 61f
sub ebx, 1
jne 62b
lea rdx, [rdi+15104]
call 57f
mov ebx, 64
63:
call 61f
sub ebx, 1
jne 63b
lea rdx, [rdi+15360]
call 57f
mov ebx, 64
64:
call 61f
sub ebx, 1
jne 64b
lea rdx, [rdi+15616]
call 57f
mov ebx, 64
65:
call 61f
sub ebx, 1
jne 65b
lea rdx, [rdi+15872]
call 57f
mov ebx, 64
66:
call 61f
sub ebx, 1
jne 66b
lea rdx, [rdi+16128]
call 57f
jmp 67f
61:
vpermq ymm0, YMMWORD PTR [rdi+13824], 248
vpsubq ymm0{{k2}}, ymm0, QWORD PTR [rdi+13824]{{1to4}}
vpsubq ymm0{{k3}}, ymm0, QWORD PTR [rdi+13840]{{1to4}}
vpaddq ymm0{{k2}}, ymm0, QWORD PTR [rip+96f+0]{{1to4}}
vpermq ymm8, ymm0, 231
vpermq ymm1, YMMWORD PTR [rdi+13856], 248
vpsubq ymm1{{k2}}, ymm1, QWORD PTR [rdi+13856]{{1to4}}
vpsubq ymm1{{k3}}, ymm1, QWORD PTR [rdi+13872]{{1to4}}
vpaddq ymm1{{k2}}, ymm1, QWORD PTR [rip+96f+8]{{1to4}}
vpermq ymm9, ymm1, 231
vpermq ymm2, YMMWORD PTR [rdi+13888], 248
vpsubq ymm2{{k2}}, ymm2, QWORD PTR [rdi+13888]{{1to4}}
vpsubq ymm2{{k3}}, ymm2, QWORD PTR [rdi+13904]{{1to4}}
vpaddq ymm2{{k2}}, ymm2, QWORD PTR [rip+96f+16]{{1to4}}
vpermq ymm10, ymm2, 231
vpermq ymm3, YMMWORD PTR [rdi+13920], 248
vpsubq ymm3{{k2}}, ymm3, QWORD PTR [rdi+13920]{{1to4}}
vpsubq ymm3{{k3}}, ymm3, QWORD PTR [rdi+13936]{{1to4}}
vpaddq ymm3{{k2}}, ymm3, QWORD PTR [rip+96f+24]{{1to4}}
vpermq ymm11, ymm3, 231
vpermq ymm4, YMMWORD PTR [rdi+13952], 248
vpsubq ymm4{{k2}}, ymm4, QWORD PTR [rdi+13952]{{1to4}}
vpsubq ymm4{{k3}}, ymm4, QWORD PTR [rdi+13968]{{1to4}}
vpaddq ymm4{{k2}}, ymm4, QWORD PTR [rip+96f+32]{{1to4}}
vpermq ymm12, ymm4, 231
vpermq ymm5, YMMWORD PTR [rdi+13984], 248
vpsubq ymm5{{k2}}, ymm5, QWORD PTR [rdi+13984]{{1to4}}
vpsubq ymm5{{k3}}, ymm5, QWORD PTR [rdi+14000]{{1to4}}
vpaddq ymm5{{k2}}, ymm5, QWORD PTR [rip+96f+40]{{1to4}}
vpermq ymm13, ymm5, 231
vpermq ymm6, YMMWORD PTR [rdi+14016], 248
vpsubq ymm6{{k2}}, ymm6, QWORD PTR [rdi+14016]{{1to4}}
vpsubq ymm6{{k3}}, ymm6, QWORD PTR [rdi+14032]{{1to4}}
vpaddq ymm6{{k2}}, ymm6, QWORD PTR [rip+96f+48]{{1to4}}
vpermq ymm14, ymm6, 231
vpermq ymm7, YMMWORD PTR [rdi+14048], 248
vpsubq ymm7{{k2}}, ymm7, QWORD PTR [rdi+14048]{{1to4}}
vpsubq ymm7{{k3}}, ymm7, QWORD PTR [rdi+14064]{{1to4}}
vpaddq ymm7{{k2}}, ymm7, QWORD PTR [rip+96f+56]{{1to4}}
vpermq ymm15, ymm7, 231
call 54f
vmovdqu64 YMMWORD PTR [rdi+16640], ymm0
vpbroadcastq ymm8, QWORD PTR [rdi+16640]
vpsubq ymm8{{k4}}, ymm8, QWORD PTR [rdi+16656]{{1to4}}
vpaddq ymm8{{k4}}, ymm8, QWORD PTR [rip+96f+0]{{1to4}}
vpermq ymm0, ymm0, 67
vpbroadcastq ymm0{{k5}}, QWORD PTR [rdi+13832]
vpblendmq ymm0{{k6}}, ymm0, ymm8
vmovdqu64 YMMWORD PTR [rdi+16672], ymm1
vpbroadcastq ymm9, QWORD PTR [rdi+16672]
vpsubq ymm9{{k4}}, ymm9, QWORD PTR [rdi+16688]{{1to4}}
vpaddq ymm9{{k4}}, ymm9, QWORD PTR [rip+96f+8]{{1to4}}
vpermq ymm1, ymm1, 67
vpbroadcastq ymm1{{k5}}, QWORD PTR [rdi+13864]
vpblendmq ymm1{{k6}}, ymm1, ymm9
vmovdqu64 YMMWORD PTR [rdi+16704], ymm2
vpbroadcastq ymm10, QWORD PTR [rdi+16704]
vpsubq ymm10{{k4}}, ymm10, QWORD PTR [rdi+16720]{{1to4}}
vpaddq ymm10{{k4}}, ymm10, QWORD PTR [rip+96f+16]{{1to4}}
vpermq ymm2, ymm2, 67
vpbroadcastq ymm2{{k5}}, QWORD PTR [rdi+13896]
vpblendmq ymm2{{k6}}, ymm2, ymm10
vmovdqu64 YMMWORD PTR [rdi+16736], ymm3
vpbroadcastq ymm11, QWORD PTR [rdi+16736]
vpsubq ymm11{{k4}}, ymm11, QWORD PTR [rdi+16752]{{1to4}}
vpaddq ymm11{{k4}}, ymm11, QWORD PTR [rip+96f+24]{{1to4}}
vpermq ymm3, ymm3, 67
vpbroadcastq ymm3{{k5}}, QWORD PTR [rdi+13928]
vpblendmq ymm3{{k6}}, ymm3, ymm11
vmovdqu64 YMMWORD PTR [rdi+16768], ymm4
vpbroadcastq ymm12, QWORD PTR [rdi+16768]
vpsubq ymm12{{k4}}, ymm12, QWORD PTR [rdi+16784]{{1to4}}
vpaddq ymm12{{k4}}, ymm12, QWORD PTR [rip+96f+32]{{1to4}}
vpermq ymm4, ymm4, 67
vpbroadcastq ymm4{{k5}}, QWORD PTR [rdi+13960]
vpblendmq ymm4{{k6}}, ymm4, ymm12
vmovdqu64 YMMWORD PTR [rdi+16800], ymm5
vpbroadcastq ymm13, QWORD PTR [rdi+16800]
vpsubq ymm13{{k4}}, ymm13, QWORD PTR [rdi+16816]{{1to4}}
vpaddq ymm13{{k4}}, ymm13, QWORD PTR [rip+96f+40]{{1to4}}
vpermq ymm5, ymm5, 67
vpbroadcastq ymm5{{k5}}, QWORD PTR [rdi+13992]
vpblendmq ymm5{{k6}}, ymm5, ymm13
vmovdqu64 YMMWORD PTR [rdi+16832], ymm6
vpbroadcastq ymm14, QWORD PTR [rdi+16832]
vpsubq ymm14{{k4}}, ymm14, QWORD PTR [rdi+16848]{{1to4}}
vpaddq ymm14{{k4}}, ymm14, QWORD PTR [rip+96f+48]{{1to4}}
vpermq ymm6, ymm6, 67
vpbroadcastq ymm6{{k5}}, QWORD PTR [rdi+14024]
vpblendmq ymm6{{k6}}, ymm6, ymm14
vmovdqu64 YMMWORD PTR [rdi+16864], ymm7
vpbroadcastq ymm15, QWORD PTR [rdi+16864]
vpsubq ymm15{{k4}}, ymm15, QWORD PTR [rdi+16880]{{1to4}}
vpaddq ymm15{{k4}}, ymm15, QWORD PTR [rip+96f+56]{{1to4}}
vpermq ymm7, ymm7, 67
vpbroadcastq ymm7{{k5}}, QWORD PTR [rdi+14056]
vpblendmq ymm7{{k6}}, ymm7, ymm15
call 54f
vmovdqu64 YMMWORD PTR [rdi+13824], ymm0
vmovdqu64 YMMWORD PTR [rdi+13856], ymm1
vmovdqu64 YMMWORD PTR [rdi+13888], ymm2
vmovdqu64 YMMWORD PTR [rdi+13920], ymm3
vmovdqu64 YMMWORD PTR [rdi+13952], ymm4
vmovdqu64 YMMWORD PTR [rdi+13984], ymm5
vmovdqu64 YMMWORD PTR [rdi+14016], ymm6
vmovdqu64 YMMWORD PTR [rdi+14048], ymm7
ret
67:
vmovdqu64 ymm29, YMMWORD PTR [rip+97f+192]
vmovdqu64 YMMWORD PTR [rdi+8768], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rip+97f+224]
vmovdqu64 YMMWORD PTR [rdi+8800], ymm29
push rsi
lea rsi, [rip+202f]
call 98f
pop rsi
jmp 69f
68:
mov rax, QWORD PTR [rdi+8360]
shr rax, cl
and eax, 1
mov r8d, eax
xor edx, edx
mov r9, QWORD PTR [rdi+8320]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
or edx, r9d
mov r9, QWORD PTR [rdi+8328]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 1
or edx, r9d
mov r9, QWORD PTR [rdi+8336]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 2
or edx, r9d
mov r9, QWORD PTR [rdi+8344]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 3
or edx, r9d
mov r9, QWORD PTR [rdi+8352]
shr r9, cl
xor r9d, r8d
not r9d
and r9d, 1
shl r9d, 4
or edx, r9d
sub rax, 1
vpbroadcastq ymm25, rax
cmp BYTE PTR [rdi+24008], 0
je 1960f
shl rdx, 7
lea r9, [rdi+9216]
add r9, rdx
vmovdqu64 ymm20, YMMWORD PTR [r9+0]
vmovdqu64 ymm21, YMMWORD PTR [r9+32]
vmovdqu64 ymm22, YMMWORD PTR [r9+64]
vmovdqu64 ymm23, YMMWORD PTR [r9+96]
jmp 1961f
1960:
vpbroadcastq ymm16, rdx
vpxorq ymm17, ymm17, ymm17
mov eax, 1
vpbroadcastq ymm18, rax
lea r9, [rdi+9216]
mov r11d, 16
70:
vpcmpeqq k1, ymm16, ymm17
vmovdqu64 ymm20{{k1}}, YMMWORD PTR [r9+0]
vmovdqu64 ymm21{{k1}}, YMMWORD PTR [r9+32]
vmovdqu64 ymm22{{k1}}, YMMWORD PTR [r9+64]
vmovdqu64 ymm23{{k1}}, YMMWORD PTR [r9+96]
vpaddq ymm17, ymm17, ymm18
vpcmpeqq k1, ymm16, ymm17
vmovdqu64 ymm20{{k1}}, YMMWORD PTR [r9+128]
vmovdqu64 ymm21{{k1}}, YMMWORD PTR [r9+160]
vmovdqu64 ymm22{{k1}}, YMMWORD PTR [r9+192]
vmovdqu64 ymm23{{k1}}, YMMWORD PTR [r9+224]
vpaddq ymm17, ymm17, ymm18
add r9, 256
sub r11d, 1
jne 70b
1961:
vpxorq ymm22, ymm22, ymm25
vpsubq ymm22, ymm22, ymm25
vpxorq ymm23, ymm23, ymm25
vpsubq ymm23, ymm23, ymm25
vmovdqu64 YMMWORD PTR [rdi+8576], ymm20
vmovdqu64 YMMWORD PTR [rdi+8608], ymm21
vmovdqu64 YMMWORD PTR [rdi+8640], ymm22
vmovdqu64 YMMWORD PTR [rdi+8672], ymm23
ret
69:
mov ecx, 63
call 68b
vmovdqu64 ymm29, YMMWORD PTR [rdi+8576]
vmovdqu64 YMMWORD PTR [rdi+8448], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8608]
vmovdqu64 YMMWORD PTR [rdi+8480], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8640]
vmovdqu64 YMMWORD PTR [rdi+8512], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8672]
vmovdqu64 YMMWORD PTR [rdi+8544], ymm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8704], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8712], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8720], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8728], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8736], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8744], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8752], xmm29
vpxorq ymm29, ymm29, ymm29
vmovq QWORD PTR [rdi+8760], xmm29
mov eax, 1
kmovw k2, eax
mov eax, 2
kmovw k3, eax
mov eax, 4
kmovw k4, eax
mov eax, 8
kmovw k5, eax
mov eax, 6
kmovw k6, eax
mov eax, 12
kmovw k7, eax
vmovdqu64 ymm16, YMMWORD PTR [rdi+8192]
vmovdqu64 ymm20, YMMWORD PTR [rdi+8224]
vpxorq ymm17, ymm17, ymm17
vpxorq ymm21, ymm21, ymm21
vpxorq ymm18, ymm18, ymm18
vpxorq ymm22, ymm22, ymm22
vpxorq ymm19, ymm19, ymm19
vpxorq ymm23, ymm23, ymm23
call 47f
vmovdqu64 YMMWORD PTR [rdi+22272], ymm0
vmovdqu64 YMMWORD PTR [rdi+22304], ymm1
vmovdqu64 YMMWORD PTR [rdi+22336], ymm2
vmovdqu64 YMMWORD PTR [rdi+22368], ymm3
vmovdqu64 YMMWORD PTR [rdi+22400], ymm4
vmovdqu64 YMMWORD PTR [rdi+22432], ymm5
vmovdqu64 YMMWORD PTR [rdi+22464], ymm6
vmovdqu64 YMMWORD PTR [rdi+22496], ymm7
vmovdqu64 ymm16, YMMWORD PTR [rdi+8448]
vmovdqu64 ymm20, YMMWORD PTR [rdi+8480]
vmovdqu64 ymm17, YMMWORD PTR [rdi+8192]
vmovdqu64 ymm21, YMMWORD PTR [rdi+8224]
vmovdqu64 ymm18, YMMWORD PTR [rdi+9088]
vmovdqu64 ymm22, YMMWORD PTR [rdi+9120]
vmovdqu64 ymm19, YMMWORD PTR [rdi+9024]
vmovdqu64 ymm23, YMMWORD PTR [rdi+9056]
call 47f
mov ebx, 63
71:
lea ecx, [rbx-1]
and ecx, 63
call 68b
vmovdqu64 ymm16, YMMWORD PTR [rip+96f+128]
vpsubq ymm16, ymm16, YMMWORD PTR [rdi+8512]
vpsubq ymm16, ymm16, YMMWORD PTR [rdi+8704]
vmovdqu64 YMMWORD PTR [rdi+8832], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rip+96f+192]
vpsubq ymm17, ymm17, YMMWORD PTR [rdi+8704]
vmovdqu64 YMMWORD PTR [rdi+8896], ymm17
vmovdqu64 ymm18, YMMWORD PTR [rip+96f+64]
vpsubq ymm18, ymm18, YMMWORD PTR [rdi+8448]
vmovdqu64 YMMWORD PTR [rdi+8960], ymm18
vmovdqu64 ymm16, YMMWORD PTR [rip+96f+160]
vpsubq ymm16, ymm16, YMMWORD PTR [rdi+8544]
vpsubq ymm16, ymm16, YMMWORD PTR [rdi+8736]
vmovdqu64 YMMWORD PTR [rdi+8864], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rip+96f+224]
vpsubq ymm17, ymm17, YMMWORD PTR [rdi+8736]
vmovdqu64 YMMWORD PTR [rdi+8928], ymm17
vmovdqu64 ymm18, YMMWORD PTR [rip+96f+96]
vpsubq ymm18, ymm18, YMMWORD PTR [rdi+8480]
vmovdqu64 YMMWORD PTR [rdi+8992], ymm18
vmovdqu64 YMMWORD PTR [rdi+22528], ymm0
vpermq ymm16, ymm0, 20
vpaddq ymm0{{k5}}, ymm0, YMMWORD PTR [rdi+22272]
vpsllq ymm30, ymm0, 1
vpsubq ymm31, ymm16, ymm30
vpaddq ymm31, ymm31, QWORD PTR [rip+96f+0]{{1to4}}
vpaddq ymm0{{k5}}, ymm0, ymm16
vpbroadcastq ymm0{{k4}}, QWORD PTR [rdi+8896]
vpermq ymm31{{k4}}, ymm0, 255
vmovdqu64 YMMWORD PTR [rdi+23552], ymm31
vpbroadcastq ymm8, QWORD PTR [rdi+8832]
vpblendmq ymm8{{k4}}, ymm8, ymm16
vpblendmq ymm8{{k5}}, ymm8, ymm0
vmovdqu64 YMMWORD PTR [rdi+22560], ymm1
vpermq ymm17, ymm1, 20
vpaddq ymm1{{k5}}, ymm1, YMMWORD PTR [rdi+22304]
vpsllq ymm30, ymm1, 1
vpsubq ymm31, ymm17, ymm30
vpaddq ymm31, ymm31, QWORD PTR [rip+96f+8]{{1to4}}
vpaddq ymm1{{k5}}, ymm1, ymm17
vpbroadcastq ymm1{{k4}}, QWORD PTR [rdi+8904]
vpermq ymm31{{k4}}, ymm1, 255
vmovdqu64 YMMWORD PTR [rdi+23584], ymm31
vpbroadcastq ymm9, QWORD PTR [rdi+8840]
vpblendmq ymm9{{k4}}, ymm9, ymm17
vpblendmq ymm9{{k5}}, ymm9, ymm1
vmovdqu64 YMMWORD PTR [rdi+22592], ymm2
vpermq ymm18, ymm2, 20
vpaddq ymm2{{k5}}, ymm2, YMMWORD PTR [rdi+22336]
vpsllq ymm30, ymm2, 1
vpsubq ymm31, ymm18, ymm30
vpaddq ymm31, ymm31, QWORD PTR [rip+96f+16]{{1to4}}
vpaddq ymm2{{k5}}, ymm2, ymm18
vpbroadcastq ymm2{{k4}}, QWORD PTR [rdi+8912]
vpermq ymm31{{k4}}, ymm2, 255
vmovdqu64 YMMWORD PTR [rdi+23616], ymm31
vpbroadcastq ymm10, QWORD PTR [rdi+8848]
vpblendmq ymm10{{k4}}, ymm10, ymm18
vpblendmq ymm10{{k5}}, ymm10, ymm2
vmovdqu64 YMMWORD PTR [rdi+22624], ymm3
vpermq ymm19, ymm3, 20
vpaddq ymm3{{k5}}, ymm3, YMMWORD PTR [rdi+22368]
vpsllq ymm30, ymm3, 1
vpsubq ymm31, ymm19, ymm30
vpaddq ymm31, ymm31, QWORD PTR [rip+96f+24]{{1to4}}
vpaddq ymm3{{k5}}, ymm3, ymm19
vpbroadcastq ymm3{{k4}}, QWORD PTR [rdi+8920]
vpermq ymm31{{k4}}, ymm3, 255
vmovdqu64 YMMWORD PTR [rdi+23648], ymm31
vpbroadcastq ymm11, QWORD PTR [rdi+8856]
vpblendmq ymm11{{k4}}, ymm11, ymm19
vpblendmq ymm11{{k5}}, ymm11, ymm3
vmovdqu64 YMMWORD PTR [rdi+22656], ymm4
vpermq ymm20, ymm4, 20
vpaddq ymm4{{k5}}, ymm4, YMMWORD PTR [rdi+22400]
vpsllq ymm30, ymm4, 1
vpsubq ymm31, ymm20, ymm30
vpaddq ymm31, ymm31, QWORD PTR [rip+96f+32]{{1to4}}
vpaddq ymm4{{k5}}, ymm4, ymm20
vpbroadcastq ymm4{{k4}}, QWORD PTR [rdi+8928]
vpermq ymm31{{k4}}, ymm4, 255
vmovdqu64 YMMWORD PTR [rdi+23680], ymm31
vpbroadcastq ymm12, QWORD PTR [rdi+8864]
vpblendmq ymm12{{k4}}, ymm12, ymm20
vpblendmq ymm12{{k5}}, ymm12, ymm4
vmovdqu64 YMMWORD PTR [rdi+22688], ymm5
vpermq ymm21, ymm5, 20
vpaddq ymm5{{k5}}, ymm5, YMMWORD PTR [rdi+22432]
vpsllq ymm30, ymm5, 1
vpsubq ymm31, ymm21, ymm30
vpaddq ymm31, ymm31, QWORD PTR [rip+96f+40]{{1to4}}
vpaddq ymm5{{k5}}, ymm5, ymm21
vpbroadcastq ymm5{{k4}}, QWORD PTR [rdi+8936]
vpermq ymm31{{k4}}, ymm5, 255
vmovdqu64 YMMWORD PTR [rdi+23712], ymm31
vpbroadcastq ymm13, QWORD PTR [rdi+8872]
vpblendmq ymm13{{k4}}, ymm13, ymm21
vpblendmq ymm13{{k5}}, ymm13, ymm5
vmovdqu64 YMMWORD PTR [rdi+22720], ymm6
vpermq ymm22, ymm6, 20
vpaddq ymm6{{k5}}, ymm6, YMMWORD PTR [rdi+22464]
vpsllq ymm30, ymm6, 1
vpsubq ymm31, ymm22, ymm30
vpaddq ymm31, ymm31, QWORD PTR [rip+96f+48]{{1to4}}
vpaddq ymm6{{k5}}, ymm6, ymm22
vpbroadcastq ymm6{{k4}}, QWORD PTR [rdi+8944]
vpermq ymm31{{k4}}, ymm6, 255
vmovdqu64 YMMWORD PTR [rdi+23744], ymm31
vpbroadcastq ymm14, QWORD PTR [rdi+8880]
vpblendmq ymm14{{k4}}, ymm14, ymm22
vpblendmq ymm14{{k5}}, ymm14, ymm6
vmovdqu64 YMMWORD PTR [rdi+22752], ymm7
vpermq ymm23, ymm7, 20
vpaddq ymm7{{k5}}, ymm7, YMMWORD PTR [rdi+22496]
vpsllq ymm30, ymm7, 1
vpsubq ymm31, ymm23, ymm30
vpaddq ymm31, ymm31, QWORD PTR [rip+96f+56]{{1to4}}
vpaddq ymm7{{k5}}, ymm7, ymm23
vpbroadcastq ymm7{{k4}}, QWORD PTR [rdi+8952]
vpermq ymm31{{k4}}, ymm7, 255
vmovdqu64 YMMWORD PTR [rdi+23776], ymm31
vpbroadcastq ymm15, QWORD PTR [rdi+8888]
vpblendmq ymm15{{k4}}, ymm15, ymm23
vpblendmq ymm15{{k5}}, ymm15, ymm7
call 54f
vpaddq ymm0{{k6}}, ymm0, QWORD PTR [rdi+22544]{{1to4}}
vpblendmq ymm8{{k7}}, ymm0, YMMWORD PTR [rdi+23552]
vmovdqu64 YMMWORD PTR [rdi+22784], ymm0
vpaddq ymm1{{k6}}, ymm1, QWORD PTR [rdi+22576]{{1to4}}
vpblendmq ymm9{{k7}}, ymm1, YMMWORD PTR [rdi+23584]
vmovdqu64 YMMWORD PTR [rdi+22816], ymm1
vpaddq ymm2{{k6}}, ymm2, QWORD PTR [rdi+22608]{{1to4}}
vpblendmq ymm10{{k7}}, ymm2, YMMWORD PTR [rdi+23616]
vmovdqu64 YMMWORD PTR [rdi+22848], ymm2
vpaddq ymm3{{k6}}, ymm3, QWORD PTR [rdi+22640]{{1to4}}
vpblendmq ymm11{{k7}}, ymm3, YMMWORD PTR [rdi+23648]
vmovdqu64 YMMWORD PTR [rdi+22880], ymm3
vpaddq ymm4{{k6}}, ymm4, QWORD PTR [rdi+22672]{{1to4}}
vpblendmq ymm12{{k7}}, ymm4, YMMWORD PTR [rdi+23680]
vmovdqu64 YMMWORD PTR [rdi+22912], ymm4
vpaddq ymm5{{k6}}, ymm5, QWORD PTR [rdi+22704]{{1to4}}
vpblendmq ymm13{{k7}}, ymm5, YMMWORD PTR [rdi+23712]
vmovdqu64 YMMWORD PTR [rdi+22944], ymm5
vpaddq ymm6{{k6}}, ymm6, QWORD PTR [rdi+22736]{{1to4}}
vpblendmq ymm14{{k7}}, ymm6, YMMWORD PTR [rdi+23744]
vmovdqu64 YMMWORD PTR [rdi+22976], ymm6
vpaddq ymm7{{k6}}, ymm7, QWORD PTR [rdi+22768]{{1to4}}
vpblendmq ymm15{{k7}}, ymm7, YMMWORD PTR [rdi+23776]
vmovdqu64 YMMWORD PTR [rdi+23008], ymm7
call 54f
vpsllq ymm16, ymm0, 2
vpermq ymm17, ymm0, 110
vpsllq ymm18, ymm17, 2
vpsubq ymm18{{k5}}, ymm16, ymm17
vpsubq ymm18{{k3}}, ymm0, ymm18
vpaddq ymm0, ymm18, YMMWORD PTR [rip+39f+0]
vpermq ymm8, YMMWORD PTR [rdi+22784], 115
vpblendmq ymm8{{k3}}, ymm8, ymm0
vmovdqu64 YMMWORD PTR [rdi+23040], ymm0
vpsllq ymm16, ymm1, 2
vpermq ymm17, ymm1, 110
vpsllq ymm18, ymm17, 2
vpsubq ymm18{{k5}}, ymm16, ymm17
vpsubq ymm18{{k3}}, ymm1, ymm18
vpaddq ymm1, ymm18, YMMWORD PTR [rip+39f+32]
vpermq ymm9, YMMWORD PTR [rdi+22816], 115
vpblendmq ymm9{{k3}}, ymm9, ymm1
vmovdqu64 YMMWORD PTR [rdi+23072], ymm1
vpsllq ymm16, ymm2, 2
vpermq ymm17, ymm2, 110
vpsllq ymm18, ymm17, 2
vpsubq ymm18{{k5}}, ymm16, ymm17
vpsubq ymm18{{k3}}, ymm2, ymm18
vpaddq ymm2, ymm18, YMMWORD PTR [rip+39f+64]
vpermq ymm10, YMMWORD PTR [rdi+22848], 115
vpblendmq ymm10{{k3}}, ymm10, ymm2
vmovdqu64 YMMWORD PTR [rdi+23104], ymm2
vpsllq ymm16, ymm3, 2
vpermq ymm17, ymm3, 110
vpsllq ymm18, ymm17, 2
vpsubq ymm18{{k5}}, ymm16, ymm17
vpsubq ymm18{{k3}}, ymm3, ymm18
vpaddq ymm3, ymm18, YMMWORD PTR [rip+39f+96]
vpermq ymm11, YMMWORD PTR [rdi+22880], 115
vpblendmq ymm11{{k3}}, ymm11, ymm3
vmovdqu64 YMMWORD PTR [rdi+23136], ymm3
vpsllq ymm16, ymm4, 2
vpermq ymm17, ymm4, 110
vpsllq ymm18, ymm17, 2
vpsubq ymm18{{k5}}, ymm16, ymm17
vpsubq ymm18{{k3}}, ymm4, ymm18
vpaddq ymm4, ymm18, YMMWORD PTR [rip+39f+128]
vpermq ymm12, YMMWORD PTR [rdi+22912], 115
vpblendmq ymm12{{k3}}, ymm12, ymm4
vmovdqu64 YMMWORD PTR [rdi+23168], ymm4
vpsllq ymm16, ymm5, 2
vpermq ymm17, ymm5, 110
vpsllq ymm18, ymm17, 2
vpsubq ymm18{{k5}}, ymm16, ymm17
vpsubq ymm18{{k3}}, ymm5, ymm18
vpaddq ymm5, ymm18, YMMWORD PTR [rip+39f+160]
vpermq ymm13, YMMWORD PTR [rdi+22944], 115
vpblendmq ymm13{{k3}}, ymm13, ymm5
vmovdqu64 YMMWORD PTR [rdi+23200], ymm5
vpsllq ymm16, ymm6, 2
vpermq ymm17, ymm6, 110
vpsllq ymm18, ymm17, 2
vpsubq ymm18{{k5}}, ymm16, ymm17
vpsubq ymm18{{k3}}, ymm6, ymm18
vpaddq ymm6, ymm18, YMMWORD PTR [rip+39f+192]
vpermq ymm14, YMMWORD PTR [rdi+22976], 115
vpblendmq ymm14{{k3}}, ymm14, ymm6
vmovdqu64 YMMWORD PTR [rdi+23232], ymm6
vpsllq ymm16, ymm7, 2
vpermq ymm17, ymm7, 110
vpsllq ymm18, ymm17, 2
vpsubq ymm18{{k5}}, ymm16, ymm17
vpsubq ymm18{{k3}}, ymm7, ymm18
vpaddq ymm7, ymm18, YMMWORD PTR [rip+39f+224]
vpermq ymm15, YMMWORD PTR [rdi+23008], 115
vpblendmq ymm15{{k3}}, ymm15, ymm7
vmovdqu64 YMMWORD PTR [rdi+23264], ymm7
call 54f
vpermq ymm16, ymm0, 53
vpaddq ymm0{{k4}}, ymm0, ymm0
vpaddq ymm0{{k7}}, ymm0, ymm16
vpblendmq ymm0{{k2}}, ymm0, ymm16
vmovdqu64 YMMWORD PTR [rdi+23296], ymm0
vmovdqu64 ymm8, YMMWORD PTR [rdi+22784]
vmovdqu64 ymm8{{k2}}, YMMWORD PTR [rdi+22272]
vmovdqu64 ymm8{{k3}}, YMMWORD PTR [rdi+23040]
vpbroadcastq ymm17, QWORD PTR [rip+96f+64]
vpsubq ymm8{{k5}}, ymm17, QWORD PTR [rdi+23040]{{1to4}}
vpermq ymm16, ymm1, 53
vpaddq ymm1{{k4}}, ymm1, ymm1
vpaddq ymm1{{k7}}, ymm1, ymm16
vpblendmq ymm1{{k2}}, ymm1, ymm16
vmovdqu64 YMMWORD PTR [rdi+23328], ymm1
vmovdqu64 ymm9, YMMWORD PTR [rdi+22816]
vmovdqu64 ymm9{{k2}}, YMMWORD PTR [rdi+22304]
vmovdqu64 ymm9{{k3}}, YMMWORD PTR [rdi+23072]
vpbroadcastq ymm17, QWORD PTR [rip+96f+72]
vpsubq ymm9{{k5}}, ymm17, QWORD PTR [rdi+23072]{{1to4}}
vpermq ymm16, ymm2, 53
vpaddq ymm2{{k4}}, ymm2, ymm2
vpaddq ymm2{{k7}}, ymm2, ymm16
vpblendmq ymm2{{k2}}, ymm2, ymm16
vmovdqu64 YMMWORD PTR [rdi+23360], ymm2
vmovdqu64 ymm10, YMMWORD PTR [rdi+22848]
vmovdqu64 ymm10{{k2}}, YMMWORD PTR [rdi+22336]
vmovdqu64 ymm10{{k3}}, YMMWORD PTR [rdi+23104]
vpbroadcastq ymm17, QWORD PTR [rip+96f+80]
vpsubq ymm10{{k5}}, ymm17, QWORD PTR [rdi+23104]{{1to4}}
vpermq ymm16, ymm3, 53
vpaddq ymm3{{k4}}, ymm3, ymm3
vpaddq ymm3{{k7}}, ymm3, ymm16
vpblendmq ymm3{{k2}}, ymm3, ymm16
vmovdqu64 YMMWORD PTR [rdi+23392], ymm3
vmovdqu64 ymm11, YMMWORD PTR [rdi+22880]
vmovdqu64 ymm11{{k2}}, YMMWORD PTR [rdi+22368]
vmovdqu64 ymm11{{k3}}, YMMWORD PTR [rdi+23136]
vpbroadcastq ymm17, QWORD PTR [rip+96f+88]
vpsubq ymm11{{k5}}, ymm17, QWORD PTR [rdi+23136]{{1to4}}
vpermq ymm16, ymm4, 53
vpaddq ymm4{{k4}}, ymm4, ymm4
vpaddq ymm4{{k7}}, ymm4, ymm16
vpblendmq ymm4{{k2}}, ymm4, ymm16
vmovdqu64 YMMWORD PTR [rdi+23424], ymm4
vmovdqu64 ymm12, YMMWORD PTR [rdi+22912]
vmovdqu64 ymm12{{k2}}, YMMWORD PTR [rdi+22400]
vmovdqu64 ymm12{{k3}}, YMMWORD PTR [rdi+23168]
vpbroadcastq ymm17, QWORD PTR [rip+96f+96]
vpsubq ymm12{{k5}}, ymm17, QWORD PTR [rdi+23168]{{1to4}}
vpermq ymm16, ymm5, 53
vpaddq ymm5{{k4}}, ymm5, ymm5
vpaddq ymm5{{k7}}, ymm5, ymm16
vpblendmq ymm5{{k2}}, ymm5, ymm16
vmovdqu64 YMMWORD PTR [rdi+23456], ymm5
vmovdqu64 ymm13, YMMWORD PTR [rdi+22944]
vmovdqu64 ymm13{{k2}}, YMMWORD PTR [rdi+22432]
vmovdqu64 ymm13{{k3}}, YMMWORD PTR [rdi+23200]
vpbroadcastq ymm17, QWORD PTR [rip+96f+104]
vpsubq ymm13{{k5}}, ymm17, QWORD PTR [rdi+23200]{{1to4}}
vpermq ymm16, ymm6, 53
vpaddq ymm6{{k4}}, ymm6, ymm6
vpaddq ymm6{{k7}}, ymm6, ymm16
vpblendmq ymm6{{k2}}, ymm6, ymm16
vmovdqu64 YMMWORD PTR [rdi+23488], ymm6
vmovdqu64 ymm14, YMMWORD PTR [rdi+22976]
vmovdqu64 ymm14{{k2}}, YMMWORD PTR [rdi+22464]
vmovdqu64 ymm14{{k3}}, YMMWORD PTR [rdi+23232]
vpbroadcastq ymm17, QWORD PTR [rip+96f+112]
vpsubq ymm14{{k5}}, ymm17, QWORD PTR [rdi+23232]{{1to4}}
vpermq ymm16, ymm7, 53
vpaddq ymm7{{k4}}, ymm7, ymm7
vpaddq ymm7{{k7}}, ymm7, ymm16
vpblendmq ymm7{{k2}}, ymm7, ymm16
vmovdqu64 YMMWORD PTR [rdi+23520], ymm7
vmovdqu64 ymm15, YMMWORD PTR [rdi+23008]
vmovdqu64 ymm15{{k2}}, YMMWORD PTR [rdi+22496]
vmovdqu64 ymm15{{k3}}, YMMWORD PTR [rdi+23264]
vpbroadcastq ymm17, QWORD PTR [rip+96f+120]
vpsubq ymm15{{k5}}, ymm17, QWORD PTR [rdi+23264]{{1to4}}
call 54f
vmovdqu64 YMMWORD PTR [rdi+22272], ymm0
vpsllq ymm16, ymm0, 1
vpaddq ymm16, ymm16, QWORD PTR [rdi+23296]{{1to4}}
vpermq ymm0, ymm0, 36
vpblendmq ymm0{{k4}}, ymm0, ymm16
vpbroadcastq ymm8, QWORD PTR [rdi+8576]
vmovdqu64 ymm8{{k3}}, YMMWORD PTR [rdi+22528]
vpbroadcastq ymm17, QWORD PTR [rdi+23320]
vpsllq ymm8{{k4}}, ymm17, 1
vpbroadcastq ymm8{{k5}}, QWORD PTR [rdi+8960]
vmovdqu64 YMMWORD PTR [rdi+22304], ymm1
vpsllq ymm16, ymm1, 1
vpaddq ymm16, ymm16, QWORD PTR [rdi+23328]{{1to4}}
vpermq ymm1, ymm1, 36
vpblendmq ymm1{{k4}}, ymm1, ymm16
vpbroadcastq ymm9, QWORD PTR [rdi+8584]
vmovdqu64 ymm9{{k3}}, YMMWORD PTR [rdi+22560]
vpbroadcastq ymm17, QWORD PTR [rdi+23352]
vpsllq ymm9{{k4}}, ymm17, 1
vpbroadcastq ymm9{{k5}}, QWORD PTR [rdi+8968]
vmovdqu64 YMMWORD PTR [rdi+22336], ymm2
vpsllq ymm16, ymm2, 1
vpaddq ymm16, ymm16, QWORD PTR [rdi+23360]{{1to4}}
vpermq ymm2, ymm2, 36
vpblendmq ymm2{{k4}}, ymm2, ymm16
vpbroadcastq ymm10, QWORD PTR [rdi+8592]
vmovdqu64 ymm10{{k3}}, YMMWORD PTR [rdi+22592]
vpbroadcastq ymm17, QWORD PTR [rdi+23384]
vpsllq ymm10{{k4}}, ymm17, 1
vpbroadcastq ymm10{{k5}}, QWORD PTR [rdi+8976]
vmovdqu64 YMMWORD PTR [rdi+22368], ymm3
vpsllq ymm16, ymm3, 1
vpaddq ymm16, ymm16, QWORD PTR [rdi+23392]{{1to4}}
vpermq ymm3, ymm3, 36
vpblendmq ymm3{{k4}}, ymm3, ymm16
vpbroadcastq ymm11, QWORD PTR [rdi+8600]
vmovdqu64 ymm11{{k3}}, YMMWORD PTR [rdi+22624]
vpbroadcastq ymm17, QWORD PTR [rdi+23416]
vpsllq ymm11{{k4}}, ymm17, 1
vpbroadcastq ymm11{{k5}}, QWORD PTR [rdi+8984]
vmovdqu64 YMMWORD PTR [rdi+22400], ymm4
vpsllq ymm16, ymm4, 1
vpaddq ymm16, ymm16, QWORD PTR [rdi+23424]{{1to4}}
vpermq ymm4, ymm4, 36
vpblendmq ymm4{{k4}}, ymm4, ymm16
vpbroadcastq ymm12, QWORD PTR [rdi+8608]
vmovdqu64 ymm12{{k3}}, YMMWORD PTR [rdi+22656]
vpbroadcastq ymm17, QWORD PTR [rdi+23448]
vpsllq ymm12{{k4}}, ymm17, 1
vpbroadcastq ymm12{{k5}}, QWORD PTR [rdi+8992]
vmovdqu64 YMMWORD PTR [rdi+22432], ymm5
vpsllq ymm16, ymm5, 1
vpaddq ymm16, ymm16, QWORD PTR [rdi+23456]{{1to4}}
vpermq ymm5, ymm5, 36
vpblendmq ymm5{{k4}}, ymm5, ymm16
vpbroadcastq ymm13, QWORD PTR [rdi+8616]
vmovdqu64 ymm13{{k3}}, YMMWORD PTR [rdi+22688]
vpbroadcastq ymm17, QWORD PTR [rdi+23480]
vpsllq ymm13{{k4}}, ymm17, 1
vpbroadcastq ymm13{{k5}}, QWORD PTR [rdi+9000]
vmovdqu64 YMMWORD PTR [rdi+22464], ymm6
vpsllq ymm16, ymm6, 1
vpaddq ymm16, ymm16, QWORD PTR [rdi+23488]{{1to4}}
vpermq ymm6, ymm6, 36
vpblendmq ymm6{{k4}}, ymm6, ymm16
vpbroadcastq ymm14, QWORD PTR [rdi+8624]
vmovdqu64 ymm14{{k3}}, YMMWORD PTR [rdi+22720]
vpbroadcastq ymm17, QWORD PTR [rdi+23512]
vpsllq ymm14{{k4}}, ymm17, 1
vpbroadcastq ymm14{{k5}}, QWORD PTR [rdi+9008]
vmovdqu64 YMMWORD PTR [rdi+22496], ymm7
vpsllq ymm16, ymm7, 1
vpaddq ymm16, ymm16, QWORD PTR [rdi+23520]{{1to4}}
vpermq ymm7, ymm7, 36
vpblendmq ymm7{{k4}}, ymm7, ymm16
vpbroadcastq ymm15, QWORD PTR [rdi+8632]
vmovdqu64 ymm15{{k3}}, YMMWORD PTR [rdi+22752]
vpbroadcastq ymm17, QWORD PTR [rdi+23544]
vpsllq ymm15{{k4}}, ymm17, 1
vpbroadcastq ymm15{{k5}}, QWORD PTR [rdi+9016]
call 54f
vmovdqu64 ymm29, YMMWORD PTR [rdi+8512]
vmovdqu64 YMMWORD PTR [rdi+8704], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8544]
vmovdqu64 YMMWORD PTR [rdi+8736], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8576]
vmovdqu64 YMMWORD PTR [rdi+8448], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8608]
vmovdqu64 YMMWORD PTR [rdi+8480], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8640]
vmovdqu64 YMMWORD PTR [rdi+8512], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8672]
vmovdqu64 YMMWORD PTR [rdi+8544], ymm29
sub ebx, 1
jns 71b
call 49f
vmovdqu64 YMMWORD PTR [rdi+14976], ymm21
vmovdqu64 YMMWORD PTR [rdi+15008], ymm25
vmovdqu64 YMMWORD PTR [rdi+15040], ymm22
vmovdqu64 YMMWORD PTR [rdi+15072], ymm26
vmovdqu64 YMMWORD PTR [rdi+23808], ymm23
vmovdqu64 YMMWORD PTR [rdi+23840], ymm27
vmovdqu64 ymm0, YMMWORD PTR [rdi+22272]
vmovdqu64 ymm1, YMMWORD PTR [rdi+22304]
vmovdqu64 ymm2, YMMWORD PTR [rdi+22336]
vmovdqu64 ymm3, YMMWORD PTR [rdi+22368]
vmovdqu64 ymm4, YMMWORD PTR [rdi+22400]
vmovdqu64 ymm5, YMMWORD PTR [rdi+22432]
vmovdqu64 ymm6, YMMWORD PTR [rdi+22464]
vmovdqu64 ymm7, YMMWORD PTR [rdi+22496]
call 49f
vmovdqu64 YMMWORD PTR [rdi+23872], ymm20
vmovdqu64 YMMWORD PTR [rdi+23904], ymm24
vmovdqu64 YMMWORD PTR [rdi+23936], ymm23
vmovdqu64 YMMWORD PTR [rdi+23968], ymm27
push rsi
lea rsi, [rip+203f]
call 98f
pop rsi
ret
57:
vmovdqu64 ymm29, YMMWORD PTR [rdi+13824]
vmovdqu64 YMMWORD PTR [rdx+0], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13856]
vmovdqu64 YMMWORD PTR [rdx+32], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13888]
vmovdqu64 YMMWORD PTR [rdx+64], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13920]
vmovdqu64 YMMWORD PTR [rdx+96], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13952]
vmovdqu64 YMMWORD PTR [rdx+128], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13984]
vmovdqu64 YMMWORD PTR [rdx+160], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14016]
vmovdqu64 YMMWORD PTR [rdx+192], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14048]
vmovdqu64 YMMWORD PTR [rdx+224], ymm29
ret
47:
vpunpcklqdq ymm28, ymm16, ymm17
vpunpckhqdq ymm29, ymm16, ymm17
vpunpcklqdq ymm30, ymm18, ymm19
vpunpckhqdq ymm31, ymm18, ymm19
vshufi64x2 ymm0, ymm28, ymm30, 0
vshufi64x2 ymm1, ymm29, ymm31, 0
vshufi64x2 ymm2, ymm28, ymm30, 3
vshufi64x2 ymm3, ymm29, ymm31, 3
vpunpcklqdq ymm28, ymm20, ymm21
vpunpckhqdq ymm29, ymm20, ymm21
vpunpcklqdq ymm30, ymm22, ymm23
vpunpckhqdq ymm31, ymm22, ymm23
vshufi64x2 ymm4, ymm28, ymm30, 0
vshufi64x2 ymm5, ymm29, ymm31, 0
vshufi64x2 ymm6, ymm28, ymm30, 3
vshufi64x2 ymm7, ymm29, ymm31, 3
ret
49:
vpunpcklqdq ymm28, ymm0, ymm1
vpunpckhqdq ymm29, ymm0, ymm1
vpunpcklqdq ymm30, ymm2, ymm3
vpunpckhqdq ymm31, ymm2, ymm3
vshufi64x2 ymm20, ymm28, ymm30, 0
vshufi64x2 ymm21, ymm29, ymm31, 0
vshufi64x2 ymm22, ymm28, ymm30, 3
vshufi64x2 ymm23, ymm29, ymm31, 3
vpunpcklqdq ymm28, ymm4, ymm5
vpunpckhqdq ymm29, ymm4, ymm5
vpunpcklqdq ymm30, ymm6, ymm7
vpunpckhqdq ymm31, ymm6, ymm7
vshufi64x2 ymm24, ymm28, ymm30, 0
vshufi64x2 ymm25, ymm29, ymm31, 0
vshufi64x2 ymm26, ymm28, ymm30, 3
vshufi64x2 ymm27, ymm29, ymm31, 3
ret
.globl vg_comb384_k51
vg_comb384_k51:
51:
call 55f
52:
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm8, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm9, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm10, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm11, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+32]
vpaddq ymm27, ymm12, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+32]
vpaddq ymm26, ymm13, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm14, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+32]
vpaddq ymm24, ymm15, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm8, YMMWORD PTR [r10+96]
vpandq ymm8, ymm31, ymm8
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+96]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm9, ymm24, ymm31
vpaddq ymm10, ymm23, ymm30
vpaddq ymm11, ymm22, ymm29
vpaddq ymm12, ymm20, ymm28
vpaddq ymm13, ymm19, ymm27
vpaddq ymm14, ymm18, ymm26
vpaddq ymm15, ymm21, ymm25
jmp 54f
53:
call 55f
54:
.att_syntax prefix
kmovd 8f+40(%rip), %k1
vmovdqu64 9f+96(%rip), %ymm16
vpxorq %ymm17, %ymm17, %ymm17
vmovdqu64 9f+192(%rip), %ymm18
vpmadd52huq %ymm10, %ymm0, %ymm18
vpmadd52huq %ymm9, %ymm1, %ymm18
vmovdqu64 9f+0(%rip), %ymm19
vmovdqu64 9f+32(%rip), %ymm20
vmovdqu64 9f+256(%rip), %ymm21
vpmadd52huq %ymm15, %ymm6, %ymm20
vpmadd52huq %ymm15, %ymm4, %ymm16
vmovdqu64 9f+288(%rip), %ymm22
vpmadd52huq %ymm14, %ymm7, %ymm20
vmovdqa64 %ymm17, %ymm23
vpmadd52luq %ymm15, %ymm4, %ymm23
vpmadd52huq %ymm15, %ymm7, %ymm19
vmovdqu64 9f+64(%rip), %ymm24
vpmadd52huq %ymm12, %ymm7, %ymm16
vpsllq $4, %ymm20, %ymm20
vpmadd52luq %ymm14, %ymm5, %ymm23
vpmadd52huq %ymm14, %ymm5, %ymm16
vpsllq $4, %ymm19, %ymm19
vpmadd52luq %ymm15, %ymm7, %ymm20
vpmadd52huq %ymm13, %ymm6, %ymm16
vpmadd52huq %ymm14, %ymm6, %ymm24
vpmadd52luq %ymm13, %ymm6, %ymm23
vpmadd52huq %ymm15, %ymm5, %ymm24
vpmadd52huq %ymm8, %ymm1, %ymm22
vpmadd52huq %ymm13, %ymm7, %ymm24
vmovdqu64 9f+128(%rip), %ymm25
vpmadd52luq %ymm12, %ymm7, %ymm23
vpsllq $4, %ymm24, %ymm24
vmovdqu64 9f+160(%rip), %ymm26
vpmadd52huq %ymm9, %ymm0, %ymm22
vpsllq $4, %ymm16, %ymm16
vpaddq %ymm15, %ymm11, %ymm27
vpsraq $20, %ymm19, %ymm28
vpaddq %ymm7, %ymm3, %ymm29
vpsllq $4, %ymm22, %ymm22
vpmadd52luq %ymm15, %ymm6, %ymm24
vpmadd52luq %ymm10, %ymm0, %ymm22
vmovdqu64 9f+224(%rip), %ymm30
vpmadd52luq %ymm13, %ymm7, %ymm16
vpmadd52luq %ymm14, %ymm7, %ymm24
vpaddq %ymm6, %ymm2, %ymm7
vpmadd52luq %ymm27, %ymm29, %ymm21
vpmadd52huq %ymm11, %ymm3, %ymm26
vpmadd52huq %ymm8, %ymm2, %ymm18
vpmadd52luq %ymm15, %ymm5, %ymm16
vpmadd52huq %ymm27, %ymm29, %ymm25
vmovdqa64 %ymm25, %ymm15
vmovdqa64 %ymm21, %ymm31
vpmadd52huq %ymm27, %ymm7, %ymm28
vpmadd52luq %ymm12, %ymm6, %ymm31
vpmadd52huq %ymm11, %ymm2, %ymm30
vpmadd52luq %ymm14, %ymm6, %ymm16
vpsllq $4, %ymm18, %ymm18
vpmadd52luq %ymm11, %ymm0, %ymm18
vpmadd52huq %ymm10, %ymm3, %ymm30
vpmadd52huq %ymm12, %ymm6, %ymm15
vpaddq %ymm14, %ymm10, %ymm6
vpmadd52huq %ymm6, %ymm29, %ymm28
vpmadd52huq %ymm14, %ymm4, %ymm15
vpmadd52luq %ymm9, %ymm2, %ymm18
vpmadd52luq %ymm14, %ymm4, %ymm31
vmovdqa64 %ymm20, %ymm14
vpmadd52luq %ymm11, %ymm3, %ymm14
vpmadd52luq %ymm13, %ymm5, %ymm31
vpsubq %ymm14, %ymm31, %ymm31
vmovdqa64 %ymm28, %ymm14
vpmadd52huq %ymm13, %ymm4, %ymm14
vpmadd52huq %ymm12, %ymm5, %ymm14
vpsubq %ymm30, %ymm14, %ymm30
vpsllq $4, %ymm30, %ymm30
vpaddq %ymm30, %ymm31, %ymm30
vpsubq %ymm19, %ymm23, %ymm23
vpaddq %ymm5, %ymm1, %ymm14
vpmadd52luq %ymm6, %ymm14, %ymm17
vpaddq %ymm12, %ymm8, %ymm31
vpmadd52luq %ymm31, %ymm7, %ymm21
vpmadd52huq %ymm31, %ymm14, %ymm28
vpmadd52huq %ymm13, %ymm5, %ymm15
vpsubq %ymm26, %ymm15, %ymm26
vpaddq %ymm4, %ymm0, %ymm15
vpmadd52luq %ymm6, %ymm15, %ymm21
vpsllq $4, %ymm26, %ymm26
vpmadd52huq %ymm6, %ymm15, %ymm25
vpmadd52luq %ymm27, %ymm15, %ymm17
vpmadd52huq %ymm31, %ymm7, %ymm25
vpaddq %ymm26, %ymm23, %ymm23
vpaddq %ymm13, %ymm9, %ymm26
vpmadd52huq %ymm26, %ymm15, %ymm28
vpmadd52luq %ymm26, %ymm14, %ymm21
vpsllq $4, %ymm28, %ymm28
vpaddq %ymm28, %ymm21, %ymm21
vpaddq %ymm16, %ymm21, %ymm21
vpmadd52luq %ymm9, %ymm1, %ymm22
vpmadd52luq %ymm8, %ymm2, %ymm22
vpaddq %ymm22, %ymm30, %ymm22
vpsubq %ymm22, %ymm21, %ymm21
vmovdqu64 %ymm22, -96(%rsp)
vmovdqu64 9f+416(%rip), %ymm22
vpmadd52huq %ymm27, %ymm15, %ymm22
vmovdqa64 %ymm20, %ymm28
vpmadd52luq %ymm26, %ymm29, %ymm28
vmovdqu64 %ymm21, -64(%rsp)
vmovdqu64 9f+448(%rip), %ymm21
vpmadd52huq %ymm10, %ymm1, %ymm21
vpmadd52luq %ymm27, %ymm14, %ymm28
vpmadd52luq %ymm31, %ymm29, %ymm17
vpmadd52huq %ymm26, %ymm14, %ymm25
vpmadd52huq %ymm8, %ymm3, %ymm21
vpmadd52luq %ymm8, %ymm3, %ymm18
vpmadd52luq %ymm26, %ymm7, %ymm17
vpmadd52luq %ymm10, %ymm1, %ymm18
vpaddq %ymm18, %ymm23, %ymm18
vmovdqu64 %ymm18, -32(%rsp)
vpmadd52huq %ymm6, %ymm14, %ymm22
vpsllq $4, %ymm25, %ymm25
vpmadd52luq %ymm6, %ymm7, %ymm28
vpaddq %ymm25, %ymm17, %ymm17
vpsraq $20, %ymm20, %ymm25
vpaddq %ymm24, %ymm17, %ymm17
vpsubq %ymm18, %ymm17, %ymm17
vpmadd52huq %ymm9, %ymm2, %ymm21
vmovdqa64 %ymm19, %ymm18
vpmadd52luq %ymm6, %ymm29, %ymm18
vpmadd52huq %ymm26, %ymm29, %ymm25
vpmadd52huq %ymm27, %ymm14, %ymm25
vpmadd52luq %ymm27, %ymm7, %ymm18
vpmadd52huq %ymm6, %ymm7, %ymm25
vmovdqa64 %ymm16, %ymm6
vpmadd52luq %ymm11, %ymm1, %ymm6
vpmadd52huq %ymm26, %ymm7, %ymm22
vpmadd52huq %ymm11, %ymm0, %ymm21
vpsraq $32, %ymm17, %ymm27
vpbroadcastq 8f+32(%rip), %ymm7
vpmadd52luq %ymm7, %ymm20, %ymm28
vpmadd52luq %ymm9, %ymm3, %ymm6
vpmadd52luq %ymm7, %ymm19, %ymm18
vmovdqa64 %ymm18, %ymm7
vpmadd52luq %ymm10, %ymm2, %ymm6
vpsubq %ymm20, %ymm16, %ymm20
vpmadd52huq %ymm31, %ymm29, %ymm22
vpmadd52luq %ymm12, %ymm5, %ymm7
vpsubq %ymm19, %ymm24, %ymm19
vpsubq %ymm21, %ymm22, %ymm21
vmovdqu64 9f+352(%rip), %ymm29
vpmadd52huq %ymm8, %ymm0, %ymm29
vmovdqa64 %ymm28, %ymm5
vpmadd52luq %ymm12, %ymm4, %ymm5
vpsllq $4, %ymm21, %ymm21
vpaddq %ymm19, %ymm27, %ymm19
vpmadd52luq %ymm13, %ymm4, %ymm7
vpsrlq $16, %ymm19, %ymm27
vpsubq %ymm6, %ymm5, %ymm5
vpaddq %ymm27, %ymm21, %ymm21
vmovdqu64 -64(%rsp), %ymm6
vpsraq $32, %ymm6, %ymm13
vpaddq %ymm20, %ymm13, %ymm13
vpmadd52luq %ymm31, %ymm14, %ymm18
vmovdqu64 9f+320(%rip), %ymm14
vpmadd52huq %ymm11, %ymm1, %ymm14
vpsllq $4, %ymm29, %ymm20
vpaddq %ymm21, %ymm5, %ymm21
vmovdqa64 %ymm24, %ymm5
vmovdqu64 8f(%rip), %ymm29
vpmadd52huq %ymm9, %ymm3, %ymm14
vpshufb %ymm29, %ymm19, %ymm17{{%k1}}
vpmadd52luq %ymm10, %ymm3, %ymm5
vpaddq %ymm27, %ymm30, %ymm19
vmovdqa64 %ymm25, %ymm3
vpmadd52luq %ymm31, %ymm15, %ymm28
vpmadd52huq %ymm12, %ymm4, %ymm3
vpmadd52luq %ymm9, %ymm0, %ymm20
vmovdqa64 %ymm21, %ymm4
vpmadd52luq %ymm8, %ymm0, %ymm4
vpmadd52huq %ymm31, %ymm15, %ymm25
vpmadd52huq %ymm10, %ymm2, %ymm14
vpsubq %ymm14, %ymm3, %ymm27
vpsllq $4, %ymm22, %ymm22
vpshrdq $16, 9f+704(%rip), %ymm13, %ymm31
vpaddq %ymm22, %ymm28, %ymm22
vpsraq $32, %ymm4, %ymm28
vpsllq $4, %ymm27, %ymm27
vpsubq %ymm16, %ymm30, %ymm0
vpmadd52luq %ymm11, %ymm2, %ymm5
vpaddq %ymm19, %ymm22, %ymm16
vpsubq %ymm24, %ymm23, %ymm19
vpsubq %ymm5, %ymm7, %ymm22
vpsubq %ymm4, %ymm16, %ymm24
vpaddq %ymm31, %ymm17, %ymm16
vpaddq %ymm27, %ymm22, %ymm17
vpaddq -32(%rsp), %ymm17, %ymm22
vpsraq $32, %ymm22, %ymm31
vpshufb %ymm29, %ymm13, %ymm6{{%k1}}
vpsraq $32, %ymm24, %ymm27
vpsubq %ymm21, %ymm28, %ymm2
vpmadd52luq %ymm26, %ymm15, %ymm18
vpaddq %ymm0, %ymm27, %ymm0
vpshufb %ymm29, %ymm0, %ymm24{{%k1}}
vpshufb %ymm29, %ymm2, %ymm4{{%k1}}
vpaddq 9f+480(%rip), %ymm4, %ymm27
vpsubq %ymm23, %ymm17, %ymm26
vpsllq $4, %ymm25, %ymm25
vpmadd52luq %ymm8, %ymm1, %ymm20
vpaddq %ymm20, %ymm17, %ymm28
vpaddq %ymm26, %ymm31, %ymm1
vpaddq -96(%rsp), %ymm21, %ymm26
vpsraq $32, %ymm26, %ymm20
vpsubq %ymm30, %ymm21, %ymm21
vpshufb %ymm29, %ymm1, %ymm22{{%k1}}
vpaddq %ymm21, %ymm20, %ymm3
vpaddq %ymm25, %ymm18, %ymm18
vpaddq 9f+384(%rip), %ymm18, %ymm18
vpaddq %ymm23, %ymm18, %ymm18
vpsubq %ymm28, %ymm18, %ymm23
vpsraq $32, %ymm23, %ymm18
vpshrdq $16, 9f+608(%rip), %ymm1, %ymm20
vpaddq %ymm20, %ymm24, %ymm20
vpsraq $32, %ymm28, %ymm21
vpsubq %ymm17, %ymm21, %ymm1
vpshufb %ymm29, %ymm3, %ymm26{{%k1}}
vpshrdq $16, 9f+576(%rip), %ymm3, %ymm17
vpshrdq $16, 9f+544(%rip), %ymm1, %ymm21
vpaddq %ymm21, %ymm26, %ymm26
vpaddq %ymm19, %ymm18, %ymm3
vpshrdq $16, 9f+672(%rip), %ymm3, %ymm18
vpshufb %ymm29, %ymm1, %ymm28{{%k1}}
vpshufb %ymm29, %ymm3, %ymm23{{%k1}}
vpshrdq $16, 9f+512(%rip), %ymm2, %ymm19
vpaddq %ymm19, %ymm28, %ymm29
vpaddq %ymm17, %ymm22, %ymm21
vpaddq %ymm18, %ymm6, %ymm18
vpshrdq $16, 9f+640(%rip), %ymm0, %ymm17
vpaddq %ymm17, %ymm23, %ymm23
vmovdqa64 %ymm27, %ymm0
vmovdqa64 %ymm29, %ymm1
vmovdqa64 %ymm26, %ymm2
vmovdqa64 %ymm21, %ymm3
vmovdqa64 %ymm20, %ymm4
vmovdqa64 %ymm23, %ymm5
vmovdqa64 %ymm18, %ymm6
vmovdqa64 %ymm16, %ymm7
ret
.p2align 5
8:
.quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
.quad 0x100000000
.long 0xf0f0f0f0
.long 0
.p2align 5
9:
.quad 0xff64fff700000000, 0xff64fff700000000, 0xff64fff700000000, 0xff64fff700000000
.quad 0xff29ffe9ffff0000, 0xff29ffe9ffff0000, 0xff29ffe9ffff0000, 0xff29ffe9ffff0000
.quad 0xff6afff700000025, 0xff6afff700000025, 0xff6afff700000025, 0xff6afff700000025
.quad 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8, 0xff34ffe9ffffffa8
.quad 0xfee9ff9cffea025e, 0xfee9ff9cffea025e, 0xfee9ff9cffea025e, 0xfee9ff9cffea025e
.quad 0x1ffaeffea023f, 0x1ffaeffea023f, 0x1ffaeffea023f, 0x1ffaeffea023f
.quad 0xffccffea00c4, 0xffccffea00c4, 0xffccffea00c4, 0xffccffea00c4
.quad 0xffe0fff801d2, 0xffe0fff801d2, 0xffe0fff801d2, 0xffe0fff801d2
.quad 0xe870050000001700, 0xe870050000001700, 0xe870050000001700, 0xe870050000001700
.quad 0xff74fff700a0, 0xff74fff700a0, 0xff74fff700a0, 0xff74fff700a0
.quad 0x38ff32ffe9ffca, 0x38ff32ffe9ffca, 0x38ff32ffe9ffca, 0x38ff32ffe9ffca
.quad 0xffc900000040, 0xffc900000040, 0xffc900000040, 0xffc900000040
.quad 0x87001601a00, 0x87001601a00, 0x87001601a00, 0x87001601a00
.quad 0xffbbfff20001024c, 0xffbbfff20001024c, 0xffbbfff20001024c, 0xffbbfff20001024c
.quad 0xfff800000175, 0xfff800000175, 0xfff800000175, 0xfff800000175
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.quad 0x0, 0x0, 0x0, 0x0
.intel_syntax noprefix
55:
vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+32]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+32]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+32]
vpaddq ymm24, ymm7, ymm24
vpsrlq ymm23, ymm24, 48
vpsllq ymm22, ymm23, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm24, ymm21
vpsubq ymm31, ymm31, ymm22
vpaddq ymm31, ymm31, ymm23
vpaddq ymm29, ymm29, ymm22
vpaddq ymm29, ymm29, ymm23
vmovdqu64 ymm0, YMMWORD PTR [r10+96]
vpandq ymm0, ymm31, ymm0
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm30, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm29, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm28, ymm22
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm27, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+96]
vpandq ymm19, ymm26, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm25, ymm18
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 48
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 48
vpsrlq ymm27, ymm27, 48
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 48
vpaddq ymm1, ymm24, ymm31
vpaddq ymm2, ymm23, ymm30
vpaddq ymm3, ymm22, ymm29
vpaddq ymm4, ymm20, ymm28
vpaddq ymm5, ymm19, ymm27
vpaddq ymm6, ymm18, ymm26
vpaddq ymm7, ymm21, ymm25
ret
98:
lea r9, [rip+91f]
movzx r11d, BYTE PTR [rsi]
test r11b, 128
jnz 89f
mov r8, rsi
add rsi, 5
test r11b, 64
jnz 87f
test r11b, 16
jnz 83f
call 85f
test r11b, 8
jnz 82f
test r11b, 1
jz 72f
call 90f
jmp 72f
82:
vmovdqa64 ymm8, ymm0
vmovdqa64 ymm9, ymm1
vmovdqa64 ymm10, ymm2
vmovdqa64 ymm11, ymm3
vmovdqa64 ymm12, ymm4
vmovdqa64 ymm13, ymm5
vmovdqa64 ymm14, ymm6
vmovdqa64 ymm15, ymm7
72:
test r11b, 32
jz 73f
call 55b
jmp 86f
73:
mov eax, r11d
and eax, 6
cmp eax, 6
jne 74f
call 51b
jmp 86f
74:
cmp eax, 4
jne 75f
call 52b
jmp 86f
75:
cmp eax, 2
jne 76f
call 53b
jmp 86f
76:
call 54b
86:
vpunpcklqdq ymm28, ymm0, ymm1
vpunpckhqdq ymm29, ymm0, ymm1
vpunpcklqdq ymm30, ymm2, ymm3
vpunpckhqdq ymm31, ymm2, ymm3
vshufi64x2 ymm20, ymm28, ymm30, 0
vshufi64x2 ymm21, ymm29, ymm31, 0
vshufi64x2 ymm22, ymm28, ymm30, 3
vshufi64x2 ymm23, ymm29, ymm31, 3
vpunpcklqdq ymm28, ymm4, ymm5
vpunpckhqdq ymm29, ymm4, ymm5
vpunpcklqdq ymm30, ymm6, ymm7
vpunpckhqdq ymm31, ymm6, ymm7
vshufi64x2 ymm24, ymm28, ymm30, 0
vshufi64x2 ymm25, ymm29, ymm31, 0
vshufi64x2 ymm26, ymm28, ymm30, 3
vshufi64x2 ymm27, ymm29, ymm31, 3
movzx eax, BYTE PTR [r8+1]
cmp eax, 255
je 77f
shl eax, 6
vmovdqu64 YMMWORD PTR [rdi+rax+8192], ymm20
vmovdqu64 YMMWORD PTR [rdi+rax+8224], ymm24
77:
movzx eax, BYTE PTR [r8+2]
cmp eax, 255
je 78f
shl eax, 6
vmovdqu64 YMMWORD PTR [rdi+rax+8192], ymm21
vmovdqu64 YMMWORD PTR [rdi+rax+8224], ymm25
78:
movzx eax, BYTE PTR [r8+3]
cmp eax, 255
je 79f
shl eax, 6
vmovdqu64 YMMWORD PTR [rdi+rax+8192], ymm22
vmovdqu64 YMMWORD PTR [rdi+rax+8224], ymm26
79:
movzx eax, BYTE PTR [r8+4]
cmp eax, 255
je 80f
shl eax, 6
vmovdqu64 YMMWORD PTR [rdi+rax+8192], ymm23
vmovdqu64 YMMWORD PTR [rdi+rax+8224], ymm27
80:
jmp 98b
83:
movzx eax, BYTE PTR [r8+1]
shl eax, 6
lea rcx, [rdi+rax+8192]
cmp eax, 255*64
jne 92f
lea rcx, [rdi+13312]
92:
call 84f
movzx eax, BYTE PTR [r8+2]
shl eax, 6
lea rcx, [rdi+rax+8192]
cmp eax, 255*64
jne 93f
lea rcx, [rdi+13312]
93:
call 84f
movzx eax, BYTE PTR [r8+3]
shl eax, 6
lea rcx, [rdi+rax+8192]
cmp eax, 255*64
jne 94f
lea rcx, [rdi+13312]
94:
call 84f
movzx eax, BYTE PTR [r8+4]
shl eax, 6
lea rcx, [rdi+rax+8192]
cmp eax, 255*64
jne 95f
lea rcx, [rdi+13312]
95:
call 84f
jmp 98b
87:
test r11b, 16
jnz 88f
movzx eax, WORD PTR [rsi]
add rsi, 2
vmovdqu64 ymm0, YMMWORD PTR [rdi+rax+0]
vmovdqu64 ymm1, YMMWORD PTR [rdi+rax+32]
vmovdqu64 ymm2, YMMWORD PTR [rdi+rax+64]
vmovdqu64 ymm3, YMMWORD PTR [rdi+rax+96]
vmovdqu64 ymm4, YMMWORD PTR [rdi+rax+128]
vmovdqu64 ymm5, YMMWORD PTR [rdi+rax+160]
vmovdqu64 ymm6, YMMWORD PTR [rdi+rax+192]
vmovdqu64 ymm7, YMMWORD PTR [rdi+rax+224]
jmp 86b
88:
call 85f
movzx eax, WORD PTR [r8+1]
vmovdqu64 YMMWORD PTR [rdi+rax+0], ymm0
vmovdqu64 YMMWORD PTR [rdi+rax+32], ymm1
vmovdqu64 YMMWORD PTR [rdi+rax+64], ymm2
vmovdqu64 YMMWORD PTR [rdi+rax+96], ymm3
vmovdqu64 YMMWORD PTR [rdi+rax+128], ymm4
vmovdqu64 YMMWORD PTR [rdi+rax+160], ymm5
vmovdqu64 YMMWORD PTR [rdi+rax+192], ymm6
vmovdqu64 YMMWORD PTR [rdi+rax+224], ymm7
jmp 98b
89:
ret
84:
call 81f
vmovdqu64 YMMWORD PTR [rcx], ymm16
vmovdqu64 YMMWORD PTR [rcx+32], ymm17
add rcx, 64
ret
81:
movzx eax, WORD PTR [rsi]
add rsi, 2
mov edx, eax
and edx, -64
test al, 47
jnz 71f
vmovdqu64 ymm16, YMMWORD PTR [rdi+rdx]
vmovdqu64 ymm17, YMMWORD PTR [rdi+rdx+32]
test al, 16
jz 72f
ret
71:
vpxorq ymm16, ymm16, ymm16
vpxorq ymm17, ymm17, ymm17
jmp 70f
72:
movzx eax, WORD PTR [rsi]
add rsi, 2
mov edx, eax
and edx, -64
70:
test al, 39
jnz 69f
test al, 8
jnz 68f
vpaddq ymm16, ymm16, YMMWORD PTR [rdi+rdx]
vpaddq ymm17, ymm17, YMMWORD PTR [rdi+rdx+32]
test al, 16
jz 72b
ret
68:
vpsubq ymm16, ymm16, YMMWORD PTR [rdi+rdx]
vpsubq ymm17, ymm17, YMMWORD PTR [rdi+rdx+32]
test al, 16
jz 72b
ret
69:
test al, 32
jnz 75f
vmovdqu64 ymm26, YMMWORD PTR [rdi+rdx]
vmovdqu64 ymm27, YMMWORD PTR [rdi+rdx+32]
test al, 7
jz 73f
mov edx, eax
and edx, 7
vmovq xmm28, rdx
vpsllq ymm26, ymm26, xmm28
vpsllq ymm27, ymm27, xmm28
73:
test al, 8
jnz 76f
vpaddq ymm16, ymm16, ymm26
vpaddq ymm17, ymm17, ymm27
test al, 16
jz 72b
ret
76:
vpsubq ymm16, ymm16, ymm26
vpsubq ymm17, ymm17, ymm27
test al, 16
jz 72b
ret
75:
vpaddq ymm16, ymm16, YMMWORD PTR [r9+rdx]
vpaddq ymm17, ymm17, YMMWORD PTR [r9+rdx+32]
test al, 16
jz 72b
ret
85:
call 81b
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm22, ymm17
call 81b
vmovdqa64 ymm19, ymm16
vmovdqa64 ymm23, ymm17
call 81b
vmovdqa64 ymm20, ymm16
vmovdqa64 ymm24, ymm17
call 81b
vmovdqa64 ymm21, ymm16
vmovdqa64 ymm25, ymm17
vpunpcklqdq ymm28, ymm18, ymm19
vpunpckhqdq ymm29, ymm18, ymm19
vpunpcklqdq ymm30, ymm20, ymm21
vpunpckhqdq ymm31, ymm20, ymm21
vshufi64x2 ymm0, ymm28, ymm30, 0
vshufi64x2 ymm1, ymm29, ymm31, 0
vshufi64x2 ymm2, ymm28, ymm30, 3
vshufi64x2 ymm3, ymm29, ymm31, 3
vpunpcklqdq ymm28, ymm22, ymm23
vpunpckhqdq ymm29, ymm22, ymm23
vpunpcklqdq ymm30, ymm24, ymm25
vpunpckhqdq ymm31, ymm24, ymm25
vshufi64x2 ymm4, ymm28, ymm30, 0
vshufi64x2 ymm5, ymm29, ymm31, 0
vshufi64x2 ymm6, ymm28, ymm30, 3
vshufi64x2 ymm7, ymm29, ymm31, 3
ret
90:
call 81b
vmovdqa64 ymm18, ymm16
vmovdqa64 ymm22, ymm17
call 81b
vmovdqa64 ymm19, ymm16
vmovdqa64 ymm23, ymm17
call 81b
vmovdqa64 ymm20, ymm16
vmovdqa64 ymm24, ymm17
call 81b
vmovdqa64 ymm21, ymm16
vmovdqa64 ymm25, ymm17
vpunpcklqdq ymm28, ymm18, ymm19
vpunpckhqdq ymm29, ymm18, ymm19
vpunpcklqdq ymm30, ymm20, ymm21
vpunpckhqdq ymm31, ymm20, ymm21
vshufi64x2 ymm8, ymm28, ymm30, 0
vshufi64x2 ymm9, ymm29, ymm31, 0
vshufi64x2 ymm10, ymm28, ymm30, 3
vshufi64x2 ymm11, ymm29, ymm31, 3
vpunpcklqdq ymm28, ymm22, ymm23
vpunpckhqdq ymm29, ymm22, ymm23
vpunpcklqdq ymm30, ymm24, ymm25
vpunpckhqdq ymm31, ymm24, ymm25
vshufi64x2 ymm12, ymm28, ymm30, 0
vshufi64x2 ymm13, ymm29, ymm31, 0
vshufi64x2 ymm14, ymm28, ymm30, 3
vshufi64x2 ymm15, ymm29, ymm31, 3
ret
.p2align 6
99:
.quad 0, 1, 8, 9, 4, 5, 12, 13
.quad 2, 3, 10, 11, 6, 7, 14, 15
91:
.quad 1125917086711804, 1125899906842620, 1125882726973432, 1125899906842620, 1125899906842620, 1125899906842620, 1125899906842620, 1125899906842620
.quad 1688875630067706, 1688849860263930, 1688824090460148, 1688849860263930, 1688849860263930, 1688849860263930, 1688849860263930, 1688849860263930
.quad 1407396358389755, 1407374883553275, 1407353408716790, 1407374883553275, 1407374883553275, 1407374883553275, 1407374883553275, 1407374883553275
.quad 1970359196712952, 2251799813685241, 2251765453946864, 2251799813685240, 2251799813685240, 2251799813685240, 2251799813685240, 2251799813685240
.quad 1688875630067706, 1688849860263930, 1970299067170804, 1688849860263929, 1688849860263930, 1688849860263930, 1688849860263930, 1688849860263930
201:
.byte 64, 92, 93, 94, 95, 192, 8
.byte 9, 94, 95, 255, 255, 81, 55, 16, 55, 208, 32, 208, 32
.byte 1, 96, 97, 98, 255, 128, 55, 145, 55, 192, 55, 193, 55, 8, 32, 9, 32, 48, 0, 144, 55, 208, 32, 16, 55, 192, 55, 193, 55, 8, 32, 9, 32, 48, 0, 144, 55, 208, 32
.byte 1, 99, 94, 255, 255, 0, 56, 72, 56, 112, 0, 192, 55, 193, 55, 8, 32, 9, 32, 48, 0, 208, 32, 208, 32, 0, 56, 72, 56, 112, 0, 0, 56, 72, 56, 112, 0, 208, 32, 208, 32
.byte 3, 92, 95, 100, 101, 208, 56, 66, 55, 83, 55, 129, 55, 152, 56, 144, 56, 0, 56, 72, 56, 112, 0, 129, 55, 136, 56, 176, 0, 129, 55, 136, 56, 176, 0, 129, 55, 136, 56, 176, 0
.byte 80, 0, 54, 0, 0, 16, 55, 208, 55, 16, 57, 80, 57
.byte 128
202:
.byte 64, 102, 103, 99, 93, 0, 58
.byte 64, 94, 98, 96, 97, 0, 59
.byte 64, 92, 95, 100, 101, 0, 60
.byte 64, 108, 109, 110, 111, 0, 61
.byte 64, 112, 113, 114, 115, 0, 62
.byte 64, 116, 117, 118, 119, 0, 63
.byte 64, 120, 121, 122, 123, 0, 64
.byte 1, 124, 125, 126, 127, 208, 56, 208, 57, 144, 57, 16, 56, 144, 57, 208, 57, 208, 57, 144, 55
.byte 1, 103, 102, 128, 129, 144, 56, 144, 55, 16, 57, 208, 55, 144, 56, 144, 56, 16, 55, 208, 55
.byte 1, 130, 131, 98, 94, 16, 55, 144, 59, 80, 59, 16, 59, 208, 55, 16, 59, 80, 59, 80, 59
.byte 1, 92, 109, 108, 95, 144, 60, 80, 60, 16, 60, 144, 61, 16, 60, 80, 60, 80, 60, 16, 61
.byte 1, 113, 112, 132, 133, 80, 61, 16, 61, 144, 62, 80, 62, 80, 61, 80, 61, 16, 62, 80, 62
.byte 1, 134, 135, 117, 116, 16, 62, 64, 55, 208, 56, 80, 55, 80, 63, 80, 62, 64, 55, 208, 56, 18, 63, 144, 63
.byte 1, 120, 125, 121, 126, 64, 56, 16, 56, 80, 56, 208, 57, 64, 57, 16, 57, 64, 56, 16, 56, 210, 63, 144, 57, 64, 57, 16, 57
.byte 1, 103, 102, 136, 137, 80, 57, 80, 64, 192, 59, 144, 59, 208, 59, 18, 64, 144, 64, 192, 59, 144, 59, 210, 64
.byte 1, 138, 139, 129, 130, 144, 56, 192, 60, 144, 60, 208, 60, 80, 59, 144, 55, 192, 60, 144, 60, 18, 55, 16, 59
.byte 1, 98, 109, 94, 108, 192, 61, 144, 61, 208, 61, 80, 60, 192, 62, 144, 62, 192, 61, 144, 61, 210, 55, 16, 60, 192, 62, 144, 62
.byte 1, 113, 112, 140, 141, 208, 62, 80, 65, 2, 63, 208, 65, 64, 55, 208, 56, 18, 65, 144, 65, 2, 63, 208, 65, 80, 61
.byte 1, 142, 143, 133, 93, 16, 61, 194, 63, 16, 62, 64, 56, 16, 56, 80, 62, 16, 61, 194, 63, 16, 62, 80, 63, 80, 62
.byte 1, 99, 134, 97, 96, 2, 64, 144, 63, 64, 57, 16, 57, 144, 57, 194, 64, 16, 66, 2, 64, 144, 63, 208, 57, 144, 57, 194, 64, 16, 66
.byte 1, 101, 100, 144, 145, 192, 59, 144, 59, 144, 66, 2, 55, 208, 66, 192, 60, 144, 60, 80, 66, 144, 66, 2, 55, 208, 66, 80, 64
.byte 1, 146, 147, 111, 110, 144, 64, 194, 55, 144, 56, 192, 61, 144, 61, 144, 55, 144, 64, 194, 55, 144, 56, 80, 59, 144, 55
.byte 3, 115, 114, 119, 118, 2, 65, 16, 59, 192, 62, 144, 62, 16, 60, 0, 67, 73, 67, 90, 67, 2, 65, 16, 59, 80, 60, 16, 60, 2, 63, 208, 65
.byte 3, 123, 122, 140, 141, 81, 61, 192, 67, 73, 65, 90, 65, 81, 63, 192, 56, 137, 65, 154, 65, 144, 67, 194, 63, 16, 62, 80, 55, 2, 64, 144, 63
.byte 3, 124, 135, 117, 143, 209, 57, 0, 56, 73, 57, 90, 57, 81, 66, 0, 68, 73, 68, 90, 68, 80, 56, 194, 64, 16, 66, 16, 57, 2, 55, 208, 66
.byte 3, 133, 125, 99, 134, 81, 64, 192, 68, 201, 59, 218, 59, 81, 59, 192, 60, 137, 60, 154, 60, 144, 68, 194, 55, 144, 56, 144, 59, 2, 65, 16, 59
.byte 1, 142, 255, 255, 255, 81, 60, 208, 32, 208, 32, 208, 32, 208, 61, 208, 32, 208, 32, 208, 32
.byte 1, 127, 120, 255, 255, 16, 60, 16, 61, 208, 32, 208, 32, 144, 55, 80, 62, 208, 32, 208, 32
.byte 1, 93, 128, 255, 255, 208, 63, 16, 62, 208, 32, 208, 32, 144, 64, 144, 57, 208, 32, 208, 32
.byte 1, 126, 103, 96, 255, 80, 55, 16, 64, 16, 64, 208, 32, 144, 66, 144, 66, 80, 55, 208, 32
.byte 1, 101, 137, 144, 145, 144, 63, 208, 57, 16, 62, 208, 57, 144, 57, 144, 64, 144, 63, 208, 63
.byte 1, 97, 131, 136, 100, 80, 57, 16, 61, 80, 66, 80, 66, 80, 62, 80, 57, 16, 60, 144, 55
.byte 9, 92, 139, 129, 147, 64, 56, 81, 56, 192, 64, 209, 64, 0, 68, 17, 68, 0, 56, 17, 56
.byte 1, 111, 109, 115, 114, 64, 68, 81, 68, 0, 66, 17, 66, 0, 57, 17, 57, 16, 57, 64, 68, 81, 68, 0, 66, 17, 66, 0, 57, 17, 57, 16, 60
.byte 1, 146, 95, 98, 110, 16, 55, 208, 66, 80, 64, 208, 68, 64, 56, 81, 56, 192, 64, 209, 64, 0, 68, 17, 68, 0, 56, 17, 56
.byte 1, 132, 108, 113, 119, 208, 59, 80, 59, 208, 60, 144, 60, 64, 68, 81, 68, 0, 66, 17, 66, 0, 57, 17, 57, 144, 60
.byte 1, 93, 128, 138, 126, 128, 61, 145, 61, 208, 62, 128, 62, 145, 62, 16, 67, 16, 55, 144, 68, 208, 66, 208, 55
.byte 1, 103, 120, 102, 130, 64, 67, 81, 67, 16, 63, 192, 65, 209, 65, 80, 61, 80, 64, 144, 56, 208, 68, 144, 59
.byte 1, 127, 101, 116, 137, 192, 67, 209, 67, 80, 65, 64, 63, 81, 63, 208, 56, 208, 59, 16, 65, 80, 59, 16, 59
.byte 1, 121, 94, 112, 255, 128, 65, 145, 65, 144, 67, 208, 61, 208, 32, 208, 60, 80, 60, 144, 60, 208, 32
.byte 1, 97, 131, 144, 96, 0, 61, 200, 63, 112, 0, 64, 57, 72, 66, 112, 0, 128, 63, 8, 62, 112, 0, 72, 66, 72, 57, 240, 0, 192, 57, 136, 66, 112, 0, 192, 57, 136, 66, 112, 0, 0, 61, 200, 63, 112, 0, 192, 57, 136, 66, 112, 0
.byte 1, 145, 136, 100, 118, 81, 56, 8, 62, 136, 63, 240, 0, 208, 64, 16, 68, 81, 56, 0, 61, 200, 63, 112, 0, 208, 64, 16, 68
.byte 1, 123, 122, 140, 92, 80, 68, 80, 68, 80, 68, 16, 56, 0, 61, 208, 63, 80, 56, 192, 57, 144, 66, 16, 56
.byte 1, 146, 139, 95, 141, 16, 66, 80, 68, 208, 64, 144, 62, 16, 66, 81, 56, 1, 57, 200, 62, 201, 62, 176, 0, 64, 66, 80, 57
.byte 1, 124, 135, 117, 129, 16, 68, 144, 62, 16, 56, 144, 62, 129, 61, 8, 67, 9, 67, 176, 0, 0, 62, 144, 63, 1, 55, 200, 62, 201, 62, 176, 0, 64, 57, 72, 66, 112, 0
.byte 1, 98, 147, 110, 143, 16, 66, 144, 62, 80, 62, 144, 55, 129, 68, 8, 67, 9, 67, 176, 0, 128, 63, 8, 62, 112, 0, 80, 68, 208, 66
.byte 1, 133, 125, 99, 111, 208, 61, 16, 60, 144, 57, 144, 64, 80, 68, 208, 66, 80, 68, 208, 66
.byte 1, 132, 109, 255, 255, 80, 55, 16, 64, 208, 32, 208, 32, 80, 68, 208, 66, 208, 32, 208, 32
.byte 16, 108, 134, 142, 115, 0, 57, 216, 62, 192, 55, 88, 67, 128, 61, 24, 67, 0, 63, 216, 65
.byte 16, 113, 114, 116, 127, 0, 55, 216, 62, 64, 61, 80, 64, 128, 68, 24, 67, 128, 56, 208, 68
.byte 16, 103, 138, 131, 97, 144, 59, 208, 67, 80, 65, 80, 63
.byte 16, 144, 96, 101, 137, 208, 56, 208, 59, 16, 65, 80, 59
.byte 1, 136, 122, 255, 255, 0, 59, 8, 68, 112, 0, 0, 61, 72, 57, 112, 0, 208, 32, 208, 32, 64, 60, 8, 68, 112, 0, 128, 67, 72, 57, 112, 0, 208, 32, 208, 32
.byte 1, 121, 94, 126, 120, 16, 66, 144, 62, 0, 59, 8, 68, 112, 0, 16, 66, 128, 67, 72, 57, 112, 0, 64, 60, 8, 68, 112, 0, 144, 62, 0, 61, 72, 57, 112, 0
.byte 1, 119, 112, 102, 130, 80, 62, 0, 56, 136, 65, 176, 0, 0, 56, 136, 60, 112, 0, 64, 66, 200, 60, 176, 0, 0, 61, 72, 57, 112, 0, 144, 55, 144, 63, 16, 62
.byte 1, 93, 128, 145, 139, 209, 61, 64, 66, 200, 63, 112, 0, 136, 65, 8, 56, 112, 0, 136, 60, 8, 56, 240, 0, 209, 61, 80, 62, 144, 55, 144, 63
.byte 1, 100, 95, 141, 118, 200, 60, 72, 66, 112, 0, 200, 63, 72, 66, 240, 0, 16, 60, 80, 55, 16, 62, 80, 62, 16, 60, 0, 59, 0, 68, 176, 0
.byte 1, 124, 135, 92, 123, 80, 55, 144, 57, 80, 55, 144, 64, 208, 61, 144, 57, 64, 60, 0, 68, 176, 0, 144, 64
.byte 1, 117, 129, 146, 140, 80, 55, 16, 64, 80, 55, 80, 68, 128, 67, 64, 57, 176, 0, 16, 64, 0, 61, 64, 57, 176, 0, 80, 68
.byte 1, 98, 147, 110, 143, 208, 66, 16, 57, 208, 55, 80, 55, 208, 66, 16, 57, 208, 55, 209, 61
.byte 1, 133, 125, 99, 111, 16, 60, 16, 63, 144, 57, 16, 63, 65, 67, 136, 61, 137, 61, 176, 0, 128, 65, 0, 56, 176, 0, 193, 65, 8, 55, 9, 55, 176, 0, 128, 60, 16, 56
.byte 1, 132, 109, 136, 122, 144, 64, 16, 63, 16, 64, 16, 63, 193, 62, 72, 61, 73, 61, 176, 0, 192, 60, 64, 66, 176, 0, 65, 64, 136, 68, 137, 68, 176, 0, 192, 63, 80, 66
.byte 1, 94, 126, 120, 121, 80, 68, 16, 63, 208, 66, 16, 63, 1, 67, 136, 61, 137, 61, 176, 0, 0, 56, 136, 65, 176, 0, 129, 56, 8, 55, 9, 55, 176, 0, 0, 56, 136, 60, 112, 0
.byte 1, 108, 113, 144, 142, 16, 57, 16, 63, 208, 55, 16, 63, 193, 68, 72, 61, 73, 61, 176, 0, 64, 66, 200, 60, 176, 0, 129, 59, 136, 68, 137, 68, 176, 0, 64, 66, 200, 63, 112, 0
.byte 1, 101, 116, 119, 112, 208, 57, 144, 66, 208, 64, 80, 56, 80, 55, 208, 67, 80, 55, 208, 67
.byte 16, 102, 130, 128, 145, 64, 67, 152, 61, 64, 65, 88, 63, 192, 65, 24, 55, 192, 56, 216, 59
.byte 16, 139, 96, 134, 114, 192, 62, 88, 61, 0, 65, 88, 59, 64, 64, 152, 68, 0, 66, 152, 62
.byte 16, 100, 124, 95, 137, 0, 67, 152, 61, 128, 55, 144, 63, 128, 56, 24, 55, 0, 62, 80, 62
.byte 16, 115, 127, 103, 138, 192, 68, 88, 61, 0, 59, 80, 60, 128, 59, 152, 68, 0, 68, 144, 67
.byte 16, 131, 97, 93, 143, 80, 57, 16, 61, 208, 61, 16, 60
.byte 1, 141, 133, 255, 255, 192, 55, 200, 57, 176, 0, 128, 57, 200, 66, 176, 0, 208, 32, 208, 32, 192, 55, 136, 65, 176, 0, 128, 57, 200, 60, 176, 0, 208, 32, 208, 32
.byte 1, 125, 135, 255, 255, 80, 67, 80, 65, 208, 32, 208, 32, 192, 55, 200, 60, 176, 0, 128, 57, 136, 65, 176, 0, 208, 32, 208, 32
.byte 1, 99, 111, 255, 255, 80, 63, 208, 65, 208, 32, 208, 32, 192, 55, 200, 66, 176, 0, 128, 57, 200, 57, 176, 0, 208, 32, 208, 32
.byte 1, 123, 132, 255, 255, 208, 56, 208, 59, 208, 32, 208, 32, 0, 64, 200, 57, 176, 0, 0, 57, 200, 66, 176, 0, 208, 32, 208, 32
.byte 1, 109, 129, 255, 255, 208, 62, 16, 65, 208, 32, 208, 32, 0, 64, 136, 65, 176, 0, 0, 57, 200, 60, 176, 0, 208, 32, 208, 32
.byte 1, 136, 122, 255, 255, 80, 59, 80, 64, 208, 32, 208, 32, 0, 64, 200, 60, 176, 0, 0, 57, 136, 65, 176, 0, 208, 32, 208, 32
.byte 1, 140, 118, 255, 255, 16, 66, 144, 62, 208, 32, 208, 32, 0, 64, 200, 66, 176, 0, 0, 57, 200, 57, 176, 0, 208, 32, 208, 32
.byte 1, 94, 126, 98, 92, 16, 67, 144, 61, 16, 66, 16, 67, 0, 57, 200, 57, 176, 0, 0, 64, 200, 66, 176, 0, 144, 61, 144, 62
.byte 1, 120, 121, 147, 117, 144, 55, 144, 63, 80, 59, 144, 55, 0, 57, 136, 65, 176, 0, 0, 64, 200, 60, 176, 0, 144, 63, 80, 64
.byte 1, 108, 113, 110, 146, 16, 62, 80, 62, 208, 62, 16, 62, 0, 57, 200, 60, 176, 0, 0, 64, 136, 65, 176, 0, 80, 62, 16, 65
.byte 1, 144, 142, 101, 116, 16, 59, 80, 60, 208, 56, 16, 59, 0, 57, 200, 66, 176, 0, 0, 64, 200, 57, 176, 0, 80, 60, 208, 59
.byte 1, 119, 112, 140, 118, 16, 68, 144, 67, 80, 63, 16, 68, 128, 57, 200, 57, 176, 0, 192, 55, 200, 66, 176, 0, 144, 67, 208, 65
.byte 1, 136, 122, 94, 126, 208, 61, 16, 60, 80, 67, 208, 61, 128, 57, 136, 65, 176, 0, 192, 55, 200, 60, 176, 0, 16, 60, 80, 65
.byte 1, 109, 129, 120, 121, 16, 66, 144, 62, 192, 55, 200, 57, 176, 0, 16, 66, 128, 57, 200, 60, 176, 0, 192, 55, 136, 65, 176, 0, 144, 62, 128, 57, 200, 66, 176, 0
.byte 1, 123, 132, 108, 113, 80, 59, 128, 66, 72, 66, 176, 0, 128, 60, 72, 66, 112, 0, 192, 63, 72, 66, 176, 0, 128, 57, 200, 66, 176, 0, 80, 64, 16, 62, 144, 55
.byte 1, 99, 111, 144, 142, 209, 62, 0, 56, 72, 66, 112, 0, 128, 66, 72, 68, 48, 0, 128, 60, 72, 68, 176, 0, 209, 62, 16, 67, 80, 57, 144, 59
.byte 1, 125, 135, 119, 112, 192, 63, 72, 68, 48, 0, 0, 56, 72, 68, 176, 0, 128, 66, 8, 63, 176, 0, 128, 60, 8, 63, 112, 0, 208, 68, 144, 56, 16, 55, 80, 61
.byte 1, 141, 133, 136, 122, 192, 63, 8, 63, 176, 0, 0, 56, 8, 63, 112, 0, 128, 66, 136, 64, 48, 0, 128, 60, 136, 64, 176, 0, 144, 68, 16, 61, 144, 61, 144, 63
.byte 1, 148, 149, 150, 151, 192, 63, 136, 64, 48, 0, 0, 56, 136, 64, 176, 0, 72, 66, 136, 66, 240, 0, 72, 66, 136, 60, 112, 0, 80, 62, 80, 59, 80, 64, 16, 62
.byte 1, 129, 120, 152, 153, 72, 66, 200, 63, 240, 0, 72, 66, 8, 56, 112, 0, 72, 68, 136, 66, 112, 0, 72, 68, 136, 60, 176, 0, 144, 55, 16, 67, 80, 57, 144, 59
.byte 1, 154, 155, 94, 140, 72, 68, 200, 63, 112, 0, 72, 68, 8, 56, 176, 0, 8, 63, 136, 66, 240, 0, 8, 63, 136, 60, 112, 0, 208, 68, 144, 56, 16, 55, 80, 61
.byte 1, 101, 110, 147, 98, 8, 63, 200, 63, 240, 0, 8, 63, 8, 56, 112, 0, 136, 64, 136, 66, 112, 0, 136, 64, 136, 60, 176, 0, 144, 68, 16, 61, 144, 61, 144, 63
.byte 1, 92, 117, 146, 116, 136, 64, 200, 63, 112, 0, 136, 64, 8, 56, 176, 0, 16, 65, 208, 56, 80, 62, 80, 59, 16, 65, 192, 55, 192, 57, 176, 0
.byte 1, 118, 126, 121, 109, 208, 56, 16, 59, 208, 56, 80, 60, 208, 62, 16, 59, 192, 55, 128, 65, 176, 0, 80, 60
.byte 1, 156, 157, 158, 159, 208, 56, 208, 59, 208, 56, 16, 68, 192, 55, 192, 60, 176, 0, 208, 59, 192, 55, 192, 66, 176, 0, 16, 68
.byte 1, 95, 160, 161, 162, 208, 56, 144, 67, 208, 56, 80, 63, 0, 64, 192, 57, 176, 0, 144, 67, 0, 64, 128, 65, 176, 0, 80, 63
.byte 1, 163, 164, 165, 166, 208, 56, 208, 65, 208, 56, 208, 61, 0, 64, 192, 60, 176, 0, 208, 65, 0, 64, 192, 66, 176, 0, 208, 61
.byte 1, 167, 128, 168, 169, 208, 56, 16, 60, 208, 56, 80, 67, 0, 57, 192, 57, 176, 0, 16, 60, 0, 57, 128, 65, 176, 0, 80, 67
.byte 1, 170, 171, 172, 173, 208, 56, 80, 65, 208, 56, 16, 66, 0, 57, 192, 60, 176, 0, 80, 65, 0, 57, 192, 66, 176, 0, 16, 66
.byte 1, 174, 175, 100, 176, 208, 56, 144, 62, 208, 56, 16, 69, 128, 57, 192, 57, 176, 0, 144, 62, 128, 57, 128, 65, 176, 0, 16, 69
.byte 1, 177, 178, 179, 103, 208, 56, 80, 69, 208, 56, 144, 69, 128, 57, 192, 60, 176, 0, 80, 69, 128, 57, 192, 66, 176, 0, 144, 69
.byte 9, 134, 102, 115, 139, 208, 69, 80, 64, 16, 62, 16, 70
.byte 9, 180, 181, 182, 183, 80, 70, 144, 70, 208, 70, 144, 55
.byte 9, 184, 185, 186, 187, 16, 67, 80, 57, 144, 59, 208, 68
.byte 1, 188, 189, 190, 191, 144, 56, 16, 55, 80, 61, 208, 56, 144, 56, 16, 55, 80, 61, 209, 62
.byte 1, 123, 192, 193, 194, 16, 65, 144, 61, 16, 59, 144, 61, 129, 68, 8, 61, 9, 61, 176, 0, 64, 66, 144, 66, 129, 63, 72, 62, 73, 62, 176, 0, 64, 66, 128, 60, 48, 0
.byte 1, 195, 132, 108, 196, 80, 60, 144, 61, 208, 59, 144, 61, 65, 59, 8, 71, 9, 71, 176, 0, 64, 66, 208, 63, 65, 71, 136, 71, 137, 71, 176, 0, 64, 66, 0, 56, 48, 0
.byte 1, 197, 198, 199, 113, 16, 68, 144, 61, 144, 67, 144, 61, 193, 71, 200, 55, 201, 55, 176, 0, 64, 68, 128, 66, 48, 0, 1, 72, 72, 72, 73, 72, 176, 0, 64, 68, 128, 60, 176, 0
.byte 1, 111, 144, 142, 200, 80, 63, 144, 61, 208, 65, 144, 61, 129, 72, 200, 72, 201, 72, 176, 0, 64, 68, 192, 63, 48, 0, 1, 73, 72, 73, 73, 73, 176, 0, 64, 68, 0, 56, 176, 0
.byte 1, 201, 202, 203, 125, 208, 61, 144, 61, 16, 60, 144, 61, 129, 73, 200, 73, 201, 73, 176, 0, 0, 63, 144, 66, 1, 64, 8, 74, 9, 74, 176, 0, 0, 63, 128, 60, 48, 0
.byte 1, 135, 119, 112, 204, 80, 67, 144, 61, 80, 65, 144, 61, 65, 74, 136, 74, 137, 74, 176, 0, 0, 63, 208, 63, 193, 74, 8, 75, 9, 75, 176, 0, 0, 63, 0, 56, 48, 0
.byte 1, 205, 206, 207, 141, 16, 66, 144, 61, 144, 62, 144, 61, 65, 75, 136, 75, 137, 75, 176, 0, 128, 64, 128, 66, 48, 0, 193, 75, 8, 57, 9, 57, 176, 0, 128, 64, 128, 60, 176, 0
.byte 1, 133, 136, 122, 208, 16, 69, 144, 61, 80, 69, 144, 61, 1, 76, 72, 76, 73, 76, 176, 0, 128, 64, 192, 63, 48, 0, 129, 76, 200, 76, 201, 76, 176, 0, 128, 64, 0, 56, 176, 0
.byte 1, 209, 210, 211, 148, 144, 69, 144, 61, 208, 69, 144, 61, 193, 57, 8, 61, 9, 61, 176, 0, 128, 66, 72, 66, 176, 0, 129, 65, 72, 62, 73, 62, 176, 0, 128, 60, 72, 66, 112, 0
.byte 1, 149, 150, 151, 212, 80, 64, 144, 61, 16, 62, 144, 61, 129, 57, 8, 71, 9, 71, 176, 0, 192, 63, 72, 66, 176, 0, 193, 60, 136, 71, 137, 71, 176, 0, 0, 56, 72, 66, 112, 0
.byte 1, 213, 214, 215, 129, 16, 70, 144, 61, 80, 70, 144, 61, 193, 66, 200, 55, 201, 55, 176, 0, 128, 66, 72, 68, 48, 0, 1, 77, 72, 72, 73, 72, 176, 0, 128, 60, 72, 68, 176, 0
.byte 1, 120, 137, 152, 153, 144, 70, 144, 61, 208, 70, 144, 61, 65, 77, 200, 72, 201, 72, 176, 0, 192, 63, 72, 68, 48, 0, 129, 77, 72, 73, 73, 73, 176, 0, 0, 56, 72, 68, 176, 0
.byte 1, 154, 155, 145, 216, 144, 55, 144, 61, 16, 67, 144, 61, 193, 77, 200, 73, 201, 73, 176, 0, 128, 66, 8, 63, 176, 0, 1, 78, 8, 74, 9, 74, 176, 0, 128, 60, 8, 63, 112, 0
.byte 1, 217, 218, 219, 94, 80, 57, 144, 61, 144, 59, 144, 61, 65, 78, 136, 74, 137, 74, 176, 0, 192, 63, 8, 63, 176, 0, 129, 78, 8, 75, 9, 75, 176, 0, 0, 56, 8, 63, 112, 0
.byte 1, 140, 101, 110, 124, 208, 68, 144, 61, 144, 56, 144, 61, 193, 78, 136, 75, 137, 75, 176, 0, 128, 66, 136, 64, 48, 0, 1, 79, 8, 57, 9, 57, 176, 0, 128, 60, 136, 64, 176, 0
.byte 1, 147, 98, 138, 114, 16, 55, 144, 61, 80, 61, 144, 61, 65, 79, 72, 76, 73, 76, 176, 0, 192, 63, 136, 64, 48, 0, 129, 79, 200, 76, 201, 76, 176, 0, 0, 56, 136, 64, 176, 0
.byte 1, 92, 118, 117, 127, 208, 64, 80, 56, 80, 55, 208, 67, 208, 56, 208, 79, 208, 56, 208, 79
.byte 16, 130, 96, 131, 97, 128, 68, 24, 61, 192, 62, 24, 80, 128, 63, 88, 62, 64, 80, 152, 80
.byte 16, 93, 143, 99, 191, 64, 59, 24, 71, 192, 80, 24, 65, 64, 71, 152, 71, 0, 59, 24, 81
.byte 16, 146, 123, 192, 126, 192, 71, 216, 55, 64, 81, 152, 81, 0, 72, 88, 72, 192, 81, 88, 60
.byte 16, 193, 194, 109, 195, 128, 72, 216, 72, 192, 59, 24, 68, 0, 73, 88, 73, 128, 67, 24, 82
.byte 16, 132, 157, 108, 196, 128, 73, 216, 73, 64, 82, 152, 82, 0, 64, 24, 74, 192, 82, 88, 63
.byte 16, 159, 197, 198, 160, 64, 74, 152, 74, 192, 65, 216, 61, 192, 74, 24, 75, 0, 60, 24, 83
.byte 16, 199, 113, 162, 111, 64, 75, 152, 75, 64, 83, 152, 83, 192, 75, 24, 57, 192, 83, 88, 67
.byte 16, 144, 164, 142, 200, 0, 76, 88, 76, 64, 65, 24, 66, 128, 76, 216, 76, 128, 62, 24, 84
.byte 16, 166, 201, 202, 128, 192, 57, 24, 61, 64, 84, 144, 84, 128, 65, 88, 62, 192, 84, 16, 69
.byte 16, 203, 125, 169, 135, 128, 57, 24, 71, 64, 69, 144, 69, 192, 60, 152, 71, 192, 69, 16, 85
.byte 16, 119, 171, 112, 204, 192, 66, 216, 55, 64, 85, 144, 85, 0, 77, 88, 72, 192, 85, 80, 64
.byte 16, 173, 205, 206, 175, 64, 77, 216, 72, 0, 62, 80, 66, 128, 77, 88, 73, 0, 70, 80, 70
.byte 16, 207, 141, 176, 133, 192, 77, 216, 73, 128, 70, 208, 70, 0, 78, 24, 74, 64, 68, 16, 86
.byte 16, 136, 178, 122, 208, 64, 78, 152, 74, 64, 86, 144, 86, 128, 78, 24, 75, 192, 86, 144, 55
.byte 16, 103, 116, 209, 210, 192, 78, 152, 75, 0, 67, 80, 57, 0, 79, 24, 57, 128, 59, 16, 63
.byte 16, 134, 121, 211, 148, 64, 79, 88, 76, 192, 68, 144, 56, 128, 79, 216, 76, 128, 66, 144, 60
.byte 16, 102, 156, 149, 150, 16, 55, 144, 61, 80, 61, 208, 63
.byte 32, 16, 17, 18, 19, 80, 74, 208, 65, 208, 82, 80, 63
.byte 32, 20, 21, 22, 23, 144, 82, 16, 64, 144, 73, 80, 82
.byte 32, 24, 25, 26, 27, 144, 64, 16, 56, 208, 64, 80, 56
.byte 32, 28, 29, 30, 31, 80, 55, 208, 67, 208, 56, 208, 79
.byte 32, 32, 33, 34, 35, 144, 83, 208, 75, 80, 75, 80, 83
.byte 32, 36, 37, 38, 39, 16, 60, 16, 83, 208, 61, 208, 74
.byte 32, 40, 41, 42, 43, 144, 68, 208, 62, 16, 80, 144, 63
.byte 32, 44, 45, 46, 47, 80, 80, 144, 80, 80, 59, 208, 80
.byte 32, 48, 49, 50, 51, 144, 62, 16, 84, 16, 66, 144, 76
.byte 32, 52, 53, 54, 55, 16, 76, 80, 65, 208, 83, 80, 67
.byte 32, 56, 57, 58, 59, 16, 65, 80, 71, 16, 59, 16, 81
.byte 32, 60, 61, 62, 63, 208, 71, 80, 81, 144, 81, 16, 72
.byte 32, 64, 65, 66, 67, 208, 84, 16, 69, 144, 65, 80, 62
.byte 32, 68, 69, 70, 71, 80, 84, 144, 84, 208, 57, 16, 61
.byte 32, 72, 73, 74, 75, 208, 81, 80, 60, 144, 72, 208, 59
.byte 32, 76, 77, 78, 79, 16, 68, 16, 73, 144, 67, 16, 82
.byte 1, 115, 158, 255, 255, 144, 57, 16, 71, 208, 32, 208, 32, 80, 34, 16, 32, 208, 32, 208, 32
.byte 16, 13, 14, 104, 105, 208, 60, 144, 71, 80, 69, 144, 69
.byte 128
203:
.byte 1, 151, 212, 139, 255, 80, 93, 0, 34, 48, 1, 144, 58, 208, 32, 16, 58, 144, 58, 80, 58, 208, 32
.byte 1, 95, 213, 255, 255, 0, 93, 144, 93, 192, 58, 8, 85, 112, 0, 208, 32, 208, 32, 208, 69, 208, 66, 208, 32, 208, 32
.byte 80, 192, 9, 0, 0, 208, 69, 208, 32, 208, 32, 208, 55
.byte 80, 192, 10, 0, 0, 208, 32, 80, 85, 208, 32, 208, 32
.byte 128
97:
.quad 1, 0, 0, 0, 0, 0, 0, 0
.quad 2147483648, 140737488355328, 281472829227007, 281474976710655, 281474976710655, 281474976710655, 281474976710655, 140737488355327
.quad 0, 0, 0, 0, 0, 0, 0, 0
.quad 4294967294, 0, 281470681743359, 281474976710655, 281474976710655, 281474976710655, 281474976710655, 281474976710655
.p2align 5
39:
.quad 0, 1688875630067706, 0, 844437815033853
.quad 0, 1688849860263930, 0, 844424930131965
.quad 0, 1688824090460148, 0, 844412045230074
.quad 0, 1688849860263930, 0, 844424930131965
.quad 0, 1688849860263930, 0, 844424930131965
.quad 0, 1688849860263930, 0, 844424930131965
.quad 0, 1688849860263930, 0, 844424930131965
.quad 0, 1688849860263930, 0, 844424930131965
96:
.quad 1688875630067706, 1688849860263930, 1688824090460148, 1688849860263930, 1688849860263930, 1688849860263930, 1688849860263930, 1688849860263930
.quad 1970359196712952, 2251799813685241, 2251765453946864, 2251799813685240, 2251799813685240, 2251799813685240, 2251799813685240, 2251799813685240
.quad 1407396358389755, 1407374883553275, 1688828385427446, 1407374883553274, 1407374883553275, 1407374883553275, 1407374883553275, 1407374883553275
.quad 1688875630067706, 1688849860263930, 1970299067170804, 1688849860263929, 1688849860263930, 1688849860263930, 1688849860263930, 1688849860263930"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_comb384_full() {
    core::arch::naked_asm!(
        r#"mov rax, QWORD PTR [rdi+1552]
and eax, 1
mov BYTE PTR [rdi+2224], al
movabs rax, -1374695839762142861
mov QWORD PTR [rdi+3472], rax
movabs rax, 6348401684107011962
mov QWORD PTR [rdi+3480], rax
movabs rax, -4079331616924160545
mov QWORD PTR [rdi+3488], rax
mov rax, -1
mov QWORD PTR [rdi+3496], rax
mov QWORD PTR [rdi+3504], rax
mov QWORD PTR [rdi+3512], rax
mov r8, QWORD PTR [rdi+3472]
sub r8, QWORD PTR [rdi+1552]
mov QWORD PTR [rdi+3472], r8
mov r8, QWORD PTR [rdi+3480]
sbb r8, QWORD PTR [rdi+1560]
mov QWORD PTR [rdi+3480], r8
mov r8, QWORD PTR [rdi+3488]
sbb r8, QWORD PTR [rdi+1568]
mov QWORD PTR [rdi+3488], r8
mov r8, QWORD PTR [rdi+3496]
sbb r8, QWORD PTR [rdi+1576]
mov QWORD PTR [rdi+3496], r8
mov r8, QWORD PTR [rdi+3504]
sbb r8, QWORD PTR [rdi+1584]
mov QWORD PTR [rdi+3504], r8
mov r8, QWORD PTR [rdi+3512]
sbb r8, QWORD PTR [rdi+1592]
mov QWORD PTR [rdi+3512], r8
mov rcx, QWORD PTR [rdi+1552]
and rcx, 1
sub rcx, 1
mov rax, QWORD PTR [rdi+1552]
mov rdx, QWORD PTR [rdi+3472]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1552], rax
mov rax, QWORD PTR [rdi+1560]
mov rdx, QWORD PTR [rdi+3480]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1560], rax
mov rax, QWORD PTR [rdi+1568]
mov rdx, QWORD PTR [rdi+3488]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1568], rax
mov rax, QWORD PTR [rdi+1576]
mov rdx, QWORD PTR [rdi+3496]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1576], rax
mov rax, QWORD PTR [rdi+1584]
mov rdx, QWORD PTR [rdi+3504]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1584], rax
mov rax, QWORD PTR [rdi+1592]
mov rdx, QWORD PTR [rdi+3512]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1592], rax
mov eax, 1
mov QWORD PTR [rdi+928], rax
xor eax, eax
mov QWORD PTR [rdi+936], rax
mov QWORD PTR [rdi+944], rax
mov QWORD PTR [rdi+952], rax
mov QWORD PTR [rdi+960], rax
mov QWORD PTR [rdi+968], rax
mov r12, rsi
mov esi, 736
mov edx, 1888
mov ecx, 928
call {vg_p384_mul_mod_p_adx}
mov rsi, r12
mov r12, rsi
mov esi, 784
mov edx, 2128
mov ecx, 928
call {vg_p384_mul_mod_p_adx}
mov rsi, r12
call {vg_p384_consts_ifma}
mov r10, rdi
add r10, 3296
vpxorq ymm0, ymm0, ymm0
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqu64 YMMWORD PTR [rdi+2272], ymm0
vmovdqu64 YMMWORD PTR [rdi+2304], ymm0
vmovdqu64 YMMWORD PTR [rdi+2336], ymm0
vmovdqu64 YMMWORD PTR [rdi+2368], ymm0
vmovdqu64 YMMWORD PTR [rdi+2400], ymm0
vmovdqu64 YMMWORD PTR [rdi+2432], ymm0
vmovdqu64 YMMWORD PTR [rdi+2464], ymm0
mov r9, -1
shr r9, 16
mov rax, QWORD PTR [rdi+736]
mov rcx, QWORD PTR [rdi+744]
mov rdx, QWORD PTR [rdi+752]
mov r8, rax
and r8, r9
mov QWORD PTR [rdi+2240], r8
shr rax, 48
mov r8, rcx
shl r8, 16
or rax, r8
and rax, r9
mov QWORD PTR [rdi+2272], rax
shr rcx, 32
mov r8, rdx
shl r8, 32
or rcx, r8
and rcx, r9
mov QWORD PTR [rdi+2304], rcx
shr rdx, 16
mov QWORD PTR [rdi+2336], rdx
mov rax, QWORD PTR [rdi+760]
mov rcx, QWORD PTR [rdi+768]
mov rdx, QWORD PTR [rdi+776]
mov r8, rax
and r8, r9
mov QWORD PTR [rdi+2368], r8
shr rax, 48
mov r8, rcx
shl r8, 16
or rax, r8
and rax, r9
mov QWORD PTR [rdi+2400], rax
shr rcx, 32
mov r8, rdx
shl r8, 32
or rcx, r8
and rcx, r9
mov QWORD PTR [rdi+2432], rcx
shr rdx, 16
mov QWORD PTR [rdi+2464], rdx
mov rax, QWORD PTR [rdi+784]
mov rcx, QWORD PTR [rdi+792]
mov rdx, QWORD PTR [rdi+800]
mov r8, rax
and r8, r9
mov QWORD PTR [rdi+2248], r8
shr rax, 48
mov r8, rcx
shl r8, 16
or rax, r8
and rax, r9
mov QWORD PTR [rdi+2280], rax
shr rcx, 32
mov r8, rdx
shl r8, 32
or rcx, r8
and rcx, r9
mov QWORD PTR [rdi+2312], rcx
shr rdx, 16
mov QWORD PTR [rdi+2344], rdx
mov rax, QWORD PTR [rdi+808]
mov rcx, QWORD PTR [rdi+816]
mov rdx, QWORD PTR [rdi+824]
mov r8, rax
and r8, r9
mov QWORD PTR [rdi+2376], r8
shr rax, 48
mov r8, rcx
shl r8, 16
or rax, r8
and rax, r9
mov QWORD PTR [rdi+2408], rax
shr rcx, 32
mov r8, rdx
shl r8, 32
or rcx, r8
and rcx, r9
mov QWORD PTR [rdi+2440], rcx
shr rdx, 16
mov QWORD PTR [rdi+2472], rdx
mov eax, 1
mov QWORD PTR [rdi+2264], rax
call {vg_comb384}
call {vg_p384_result_ifma}
ret"#,
        vg_comb384 = sym super::vg_comb384::vg_comb384,
        vg_p384_result_ifma = sym super::vg_p384_result_ifma::vg_p384_result_ifma,
        vg_p384_consts_ifma = sym super::vg_p384_consts_ifma::vg_p384_consts_ifma,
        vg_p384_mul_mod_p_adx = sym crate::ec_p384::vg_p384_mul_mod_p_adx::vg_p384_mul_mod_p_adx,
    )
}
