//! bench/ only: a prototype of [k]P on P-384 by the slope-plane shared comb, unverified.
#![allow(dead_code)]
#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_comb384() {
    core::arch::naked_asm!(
        r#"movabs rax, 1
mov QWORD PTR [rdi+8192], rax
xor eax, eax
mov QWORD PTR [rdi+8200], rax
xor eax, eax
mov QWORD PTR [rdi+8208], rax
xor eax, eax
mov QWORD PTR [rdi+8216], rax
xor eax, eax
mov QWORD PTR [rdi+8224], rax
xor eax, eax
mov QWORD PTR [rdi+8232], rax
xor eax, eax
mov QWORD PTR [rdi+8240], rax
xor eax, eax
mov QWORD PTR [rdi+8248], rax
movabs rax, 2147483648
mov QWORD PTR [rdi+8256], rax
movabs rax, 140737488355328
mov QWORD PTR [rdi+8264], rax
movabs rax, 281472829227007
mov QWORD PTR [rdi+8272], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+8280], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+8288], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+8296], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+8304], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+8312], rax
xor eax, eax
mov QWORD PTR [rdi+8384], rax
xor eax, eax
mov QWORD PTR [rdi+8392], rax
xor eax, eax
mov QWORD PTR [rdi+8400], rax
xor eax, eax
mov QWORD PTR [rdi+8408], rax
xor eax, eax
mov QWORD PTR [rdi+8416], rax
xor eax, eax
mov QWORD PTR [rdi+8424], rax
xor eax, eax
mov QWORD PTR [rdi+8432], rax
xor eax, eax
mov QWORD PTR [rdi+8440], rax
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
vmovdqu64 ymm29, YMMWORD PTR [rdi+13824]
vmovdqu64 YMMWORD PTR [rdi+14848], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13856]
vmovdqu64 YMMWORD PTR [rdi+14880], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13888]
vmovdqu64 YMMWORD PTR [rdi+14912], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13920]
vmovdqu64 YMMWORD PTR [rdi+14944], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13952]
vmovdqu64 YMMWORD PTR [rdi+14976], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13984]
vmovdqu64 YMMWORD PTR [rdi+15008], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14016]
vmovdqu64 YMMWORD PTR [rdi+15040], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14048]
vmovdqu64 YMMWORD PTR [rdi+15072], ymm29
call 61f
vmovdqu64 ymm29, YMMWORD PTR [rdi+13824]
vmovdqu64 YMMWORD PTR [rdi+16384], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13856]
vmovdqu64 YMMWORD PTR [rdi+16416], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13888]
vmovdqu64 YMMWORD PTR [rdi+16448], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13920]
vmovdqu64 YMMWORD PTR [rdi+16480], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13952]
vmovdqu64 YMMWORD PTR [rdi+16512], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13984]
vmovdqu64 YMMWORD PTR [rdi+16544], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14016]
vmovdqu64 YMMWORD PTR [rdi+16576], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14048]
vmovdqu64 YMMWORD PTR [rdi+16608], ymm29
mov ebx, 63
62:
call 61f
sub ebx, 1
jne 62b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13824]
vmovdqu64 YMMWORD PTR [rdi+15104], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13856]
vmovdqu64 YMMWORD PTR [rdi+15136], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13888]
vmovdqu64 YMMWORD PTR [rdi+15168], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13920]
vmovdqu64 YMMWORD PTR [rdi+15200], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13952]
vmovdqu64 YMMWORD PTR [rdi+15232], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13984]
vmovdqu64 YMMWORD PTR [rdi+15264], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14016]
vmovdqu64 YMMWORD PTR [rdi+15296], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14048]
vmovdqu64 YMMWORD PTR [rdi+15328], ymm29
mov ebx, 64
63:
call 61f
sub ebx, 1
jne 63b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13824]
vmovdqu64 YMMWORD PTR [rdi+15360], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13856]
vmovdqu64 YMMWORD PTR [rdi+15392], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13888]
vmovdqu64 YMMWORD PTR [rdi+15424], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13920]
vmovdqu64 YMMWORD PTR [rdi+15456], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13952]
vmovdqu64 YMMWORD PTR [rdi+15488], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13984]
vmovdqu64 YMMWORD PTR [rdi+15520], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14016]
vmovdqu64 YMMWORD PTR [rdi+15552], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14048]
vmovdqu64 YMMWORD PTR [rdi+15584], ymm29
mov ebx, 64
64:
call 61f
sub ebx, 1
jne 64b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13824]
vmovdqu64 YMMWORD PTR [rdi+15616], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13856]
vmovdqu64 YMMWORD PTR [rdi+15648], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13888]
vmovdqu64 YMMWORD PTR [rdi+15680], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13920]
vmovdqu64 YMMWORD PTR [rdi+15712], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13952]
vmovdqu64 YMMWORD PTR [rdi+15744], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13984]
vmovdqu64 YMMWORD PTR [rdi+15776], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14016]
vmovdqu64 YMMWORD PTR [rdi+15808], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14048]
vmovdqu64 YMMWORD PTR [rdi+15840], ymm29
mov ebx, 64
65:
call 61f
sub ebx, 1
jne 65b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13824]
vmovdqu64 YMMWORD PTR [rdi+15872], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13856]
vmovdqu64 YMMWORD PTR [rdi+15904], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13888]
vmovdqu64 YMMWORD PTR [rdi+15936], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13920]
vmovdqu64 YMMWORD PTR [rdi+15968], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13952]
vmovdqu64 YMMWORD PTR [rdi+16000], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13984]
vmovdqu64 YMMWORD PTR [rdi+16032], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14016]
vmovdqu64 YMMWORD PTR [rdi+16064], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14048]
vmovdqu64 YMMWORD PTR [rdi+16096], ymm29
mov ebx, 64
66:
call 61f
sub ebx, 1
jne 66b
vmovdqu64 ymm29, YMMWORD PTR [rdi+13824]
vmovdqu64 YMMWORD PTR [rdi+16128], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13856]
vmovdqu64 YMMWORD PTR [rdi+16160], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13888]
vmovdqu64 YMMWORD PTR [rdi+16192], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13920]
vmovdqu64 YMMWORD PTR [rdi+16224], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13952]
vmovdqu64 YMMWORD PTR [rdi+16256], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+13984]
vmovdqu64 YMMWORD PTR [rdi+16288], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14016]
vmovdqu64 YMMWORD PTR [rdi+16320], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+14048]
vmovdqu64 YMMWORD PTR [rdi+16352], ymm29
jmp 67f
61:
vpermq ymm0, YMMWORD PTR [rdi+13824], 248
mov eax, 12
kmovw k1, eax
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13824], 4
vpsubq ymm0, ymm0, ymm30
mov eax, 8
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13824], 164
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rip+96f+0]
vpermq ymm1, YMMWORD PTR [rdi+13856], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13856], 4
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13856], 164
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rip+96f+32]
vpermq ymm2, YMMWORD PTR [rdi+13888], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13888], 4
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13888], 164
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rip+96f+64]
vpermq ymm3, YMMWORD PTR [rdi+13920], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13920], 4
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13920], 164
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rip+96f+96]
vpermq ymm4, YMMWORD PTR [rdi+13952], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13952], 4
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13952], 164
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rip+96f+128]
vpermq ymm5, YMMWORD PTR [rdi+13984], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+13984], 4
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13984], 164
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rip+96f+160]
vpermq ymm6, YMMWORD PTR [rdi+14016], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+14016], 4
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14016], 164
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rip+96f+192]
vpermq ymm7, YMMWORD PTR [rdi+14048], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+14048], 4
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14048], 164
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rip+96f+224]
vpermq ymm8, ymm0, 231
vpermq ymm9, ymm1, 231
vpermq ymm10, ymm2, 231
vpermq ymm11, ymm3, 231
vpermq ymm12, ymm4, 231
vpermq ymm13, ymm5, 231
vpermq ymm14, ymm6, 231
vpermq ymm15, ymm7, 231
call 54f
vmovdqu64 YMMWORD PTR [rdi+16640], ymm0
vmovdqu64 YMMWORD PTR [rdi+16672], ymm1
vmovdqu64 YMMWORD PTR [rdi+16704], ymm2
vmovdqu64 YMMWORD PTR [rdi+16736], ymm3
vmovdqu64 YMMWORD PTR [rdi+16768], ymm4
vmovdqu64 YMMWORD PTR [rdi+16800], ymm5
vmovdqu64 YMMWORD PTR [rdi+16832], ymm6
vmovdqu64 YMMWORD PTR [rdi+16864], ymm7
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+16640], 71
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13824], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16640], 228
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rip+96f+256]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+16672], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13856], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16672], 228
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rip+96f+288]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+16704], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13888], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16704], 228
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rip+96f+320]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+16736], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13920], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16736], 228
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rip+96f+352]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+16768], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13952], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16768], 228
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rip+96f+384]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+16800], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+13984], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16800], 228
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rip+96f+416]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+16832], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14016], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16832], 228
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rip+96f+448]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+16864], 71
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+14048], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+16864], 228
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rip+96f+480]
vpermq ymm8, YMMWORD PTR [rdi+16640], 0
mov eax, 14
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16640], 168
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rip+96f+512]
vpermq ymm9, YMMWORD PTR [rdi+16672], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16672], 168
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rip+96f+544]
vpermq ymm10, YMMWORD PTR [rdi+16704], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16704], 168
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rip+96f+576]
vpermq ymm11, YMMWORD PTR [rdi+16736], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16736], 168
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rip+96f+608]
vpermq ymm12, YMMWORD PTR [rdi+16768], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16768], 168
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rip+96f+640]
vpermq ymm13, YMMWORD PTR [rdi+16800], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16800], 168
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rip+96f+672]
vpermq ymm14, YMMWORD PTR [rdi+16832], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16832], 168
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rip+96f+704]
vpermq ymm15, YMMWORD PTR [rdi+16864], 0
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+16864], 168
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rip+96f+736]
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
push rsi
lea rsi, [rip+202f]
call 98f
pop rsi
mov ecx, 63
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
vpbroadcastq zmm0, rdx
vpbroadcastq zmm9, rax
vpxorq zmm1, zmm1, zmm1
mov eax, 1
vpbroadcastq zmm2, rax
lea r9, [rdi+9216]
mov r11d, 16
68:
vpcmpeqq k1, zmm0, zmm1
vmovdqu64 zmm4{{k1}}, ZMMWORD PTR [r9+0]
vmovdqu64 zmm6{{k1}}, ZMMWORD PTR [r9+64]
vpaddq zmm1, zmm1, zmm2
vpcmpeqq k1, zmm0, zmm1
vmovdqu64 zmm4{{k1}}, ZMMWORD PTR [r9+128]
vmovdqu64 zmm6{{k1}}, ZMMWORD PTR [r9+192]
vpaddq zmm1, zmm1, zmm2
add r9, 256
sub r11d, 1
jne 68b
vpxorq zmm6, zmm6, zmm9
vpsubq zmm6, zmm6, zmm9
vmovdqu64 ZMMWORD PTR [rdi+8576], zmm4
vmovdqu64 ZMMWORD PTR [rdi+8640], zmm6
vmovdqu64 ymm29, YMMWORD PTR [rdi+8576]
vmovdqu64 YMMWORD PTR [rdi+8448], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8608]
vmovdqu64 YMMWORD PTR [rdi+8480], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8640]
vmovdqu64 YMMWORD PTR [rdi+8512], ymm29
vmovdqu64 ymm29, YMMWORD PTR [rdi+8672]
vmovdqu64 YMMWORD PTR [rdi+8544], ymm29
mov eax, 14
kmovw k1, eax
vpbroadcastq ymm29{{k1}}{{z}}, QWORD PTR [rdi+8192]
vmovdqu64 YMMWORD PTR [rdi+23040], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+23072], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+23104], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+23136], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+23168], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+23200], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+23232], ymm29
vpxorq ymm29, ymm29, ymm29
vmovdqu64 YMMWORD PTR [rdi+23264], ymm29
mov eax, 1
kmovw k2, eax
vpbroadcastq ymm29{{k2}}{{z}}, QWORD PTR [rdi+14848]
mov eax, 2
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8192]
vpaddq ymm29, ymm29, ymm30
mov eax, 4
kmovw k4, eax
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+14912]
vpaddq ymm29, ymm29, ymm30
mov eax, 8
kmovw k5, eax
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8448]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+23296], ymm29
vpbroadcastq ymm29{{k2}}{{z}}, QWORD PTR [rdi+14856]
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+14920]
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8456]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+23328], ymm29
vpbroadcastq ymm29{{k2}}{{z}}, QWORD PTR [rdi+14864]
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+14928]
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8464]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+23360], ymm29
vpbroadcastq ymm29{{k2}}{{z}}, QWORD PTR [rdi+14872]
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+14936]
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8472]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+23392], ymm29
vpbroadcastq ymm29{{k2}}{{z}}, QWORD PTR [rdi+14880]
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+14944]
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8480]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+23424], ymm29
vpbroadcastq ymm29{{k2}}{{z}}, QWORD PTR [rdi+14888]
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+14952]
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8488]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+23456], ymm29
vpbroadcastq ymm29{{k2}}{{z}}, QWORD PTR [rdi+14896]
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+14960]
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8496]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+23488], ymm29
vpbroadcastq ymm29{{k2}}{{z}}, QWORD PTR [rdi+14904]
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+14968]
vpaddq ymm29, ymm29, ymm30
vpbroadcastq ymm30{{k5}}{{z}}, QWORD PTR [rdi+8504]
vpaddq ymm29, ymm29, ymm30
vmovdqu64 YMMWORD PTR [rdi+23520], ymm29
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
mov ebx, 63
69:
lea ecx, [rbx-1]
and ecx, 63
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
vpbroadcastq zmm0, rdx
vpbroadcastq zmm9, rax
vpxorq zmm1, zmm1, zmm1
mov eax, 1
vpbroadcastq zmm2, rax
lea r9, [rdi+9216]
mov r11d, 16
70:
vpcmpeqq k1, zmm0, zmm1
vmovdqu64 zmm4{{k1}}, ZMMWORD PTR [r9+0]
vmovdqu64 zmm6{{k1}}, ZMMWORD PTR [r9+64]
vpaddq zmm1, zmm1, zmm2
vpcmpeqq k1, zmm0, zmm1
vmovdqu64 zmm4{{k1}}, ZMMWORD PTR [r9+128]
vmovdqu64 zmm6{{k1}}, ZMMWORD PTR [r9+192]
vpaddq zmm1, zmm1, zmm2
add r9, 256
sub r11d, 1
jne 70b
vpxorq zmm6, zmm6, zmm9
vpsubq zmm6, zmm6, zmm9
vmovdqu64 ZMMWORD PTR [rdi+8576], zmm4
vmovdqu64 ZMMWORD PTR [rdi+8640], zmm6
mov eax, 9
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 231
mov eax, 10
kmovw k2, eax
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8512]
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8704]
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 230
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23040], 228
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rip+96f+768]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8520]
vpaddq ymm1, ymm1, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8712]
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 230
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23072], 228
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rip+96f+800]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8528]
vpaddq ymm2, ymm2, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8720]
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 230
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23104], 228
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rip+96f+832]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8536]
vpaddq ymm3, ymm3, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8728]
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 230
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23136], 228
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rip+96f+864]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8544]
vpaddq ymm4, ymm4, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8736]
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 230
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23168], 228
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rip+96f+896]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8552]
vpaddq ymm5, ymm5, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8744]
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 230
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23200], 228
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rip+96f+928]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8560]
vpaddq ymm6, ymm6, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8752]
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 230
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23232], 228
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rip+96f+960]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 231
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+8568]
vpaddq ymm7, ymm7, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8760]
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 230
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23264], 228
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rip+96f+992]
vpermq ymm8, YMMWORD PTR [rdi+23296], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 230
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23040], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rip+96f+1024]
vpermq ymm9, YMMWORD PTR [rdi+23328], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 230
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23072], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rip+96f+1056]
vpermq ymm10, YMMWORD PTR [rdi+23360], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 230
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23104], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rip+96f+1088]
vpermq ymm11, YMMWORD PTR [rdi+23392], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 230
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23136], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rip+96f+1120]
vpermq ymm12, YMMWORD PTR [rdi+23424], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 230
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23168], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rip+96f+1152]
vpermq ymm13, YMMWORD PTR [rdi+23456], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 230
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23200], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rip+96f+1184]
vpermq ymm14, YMMWORD PTR [rdi+23488], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 230
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23232], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rip+96f+1216]
vpermq ymm15, YMMWORD PTR [rdi+23520], 215
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 230
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23264], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rip+96f+1248]
call 54f
vmovdqu64 YMMWORD PTR [rdi+22272], ymm0
vmovdqu64 YMMWORD PTR [rdi+22304], ymm1
vmovdqu64 YMMWORD PTR [rdi+22336], ymm2
vmovdqu64 YMMWORD PTR [rdi+22368], ymm3
vmovdqu64 YMMWORD PTR [rdi+22400], ymm4
vmovdqu64 YMMWORD PTR [rdi+22432], ymm5
vmovdqu64 YMMWORD PTR [rdi+22464], ymm6
vmovdqu64 YMMWORD PTR [rdi+22496], ymm7
mov eax, 11
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+22272], 225
mov eax, 9
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22272], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23296], 244
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23296], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23296], 228
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23040], 196
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rip+96f+1280]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+22304], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22304], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23328], 244
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23328], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23328], 228
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23072], 196
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rip+96f+1312]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+22336], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22336], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23360], 244
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23360], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23360], 228
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23104], 196
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rip+96f+1344]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+22368], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22368], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23392], 244
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23392], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23392], 228
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23136], 196
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rip+96f+1376]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+22400], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22400], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23424], 244
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23424], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23424], 228
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23168], 196
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rip+96f+1408]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+22432], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22432], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23456], 244
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23456], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23456], 228
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23200], 196
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rip+96f+1440]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+22464], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22464], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23488], 244
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23488], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23488], 228
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23232], 196
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rip+96f+1472]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+22496], 225
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22496], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23520], 244
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23520], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23520], 228
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23264], 196
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rip+96f+1504]
mov eax, 14
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+23296], 200
vpsllq ymm8, ymm8, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22272], 229
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22272], 230
vpaddq ymm8, ymm8, ymm30
mov eax, 10
kmovw k5, eax
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23296], 236
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23040], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23296], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22272], 228
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rip+96f+1536]
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+23328], 200
vpsllq ymm9, ymm9, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22304], 229
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22304], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23328], 236
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23072], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23328], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22304], 228
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rip+96f+1568]
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+23360], 200
vpsllq ymm10, ymm10, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22336], 229
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22336], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23360], 236
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23104], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23360], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22336], 228
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rip+96f+1600]
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+23392], 200
vpsllq ymm11, ymm11, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22368], 229
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22368], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23392], 236
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23136], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23392], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22368], 228
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rip+96f+1632]
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+23424], 200
vpsllq ymm12, ymm12, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22400], 229
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22400], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23424], 236
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23168], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23424], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22400], 228
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rip+96f+1664]
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+23456], 200
vpsllq ymm13, ymm13, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22432], 229
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22432], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23456], 236
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23200], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23456], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22432], 228
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rip+96f+1696]
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+23488], 200
vpsllq ymm14, ymm14, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22464], 229
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22464], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23488], 236
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23232], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23488], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22464], 228
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rip+96f+1728]
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+23520], 200
vpsllq ymm15, ymm15, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22496], 229
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22496], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23520], 236
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k5}}{{z}}, YMMWORD PTR [rdi+23264], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23520], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22496], 228
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rip+96f+1760]
call 54f
vmovdqu64 YMMWORD PTR [rdi+22528], ymm0
vmovdqu64 YMMWORD PTR [rdi+22560], ymm1
vmovdqu64 YMMWORD PTR [rdi+22592], ymm2
vmovdqu64 YMMWORD PTR [rdi+22624], ymm3
vmovdqu64 YMMWORD PTR [rdi+22656], ymm4
vmovdqu64 YMMWORD PTR [rdi+22688], ymm5
vmovdqu64 YMMWORD PTR [rdi+22720], ymm6
vmovdqu64 YMMWORD PTR [rdi+22752], ymm7
mov eax, 9
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+22272], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22272], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22528], 224
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22528], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22528], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rip+96f+1792]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+22304], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22304], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22560], 224
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22560], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22560], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rip+96f+1824]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+22336], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22336], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22592], 224
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22592], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22592], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rip+96f+1856]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+22368], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22368], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22624], 224
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22624], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22624], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rip+96f+1888]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+22400], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22400], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22656], 224
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22656], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22656], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rip+96f+1920]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+22432], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22432], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22688], 224
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22688], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22688], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rip+96f+1952]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+22464], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22464], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22720], 224
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22720], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22720], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rip+96f+1984]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+22496], 229
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22496], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22752], 224
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22752], 228
vpsllq ymm30, ymm30, 2
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 228
vpsllq ymm30, ymm30, 1
vpsubq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22752], 228
vpsllq ymm30, ymm30, 2
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rip+96f+2016]
mov eax, 11
kmovw k4, eax
vpermq ymm8{{k4}}{{z}}, YMMWORD PTR [rdi+22528], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22272], 196
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22528], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rip+96f+2048]
vpermq ymm9{{k4}}{{z}}, YMMWORD PTR [rdi+22560], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22304], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22560], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rip+96f+2080]
vpermq ymm10{{k4}}{{z}}, YMMWORD PTR [rdi+22592], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22336], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22592], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rip+96f+2112]
vpermq ymm11{{k4}}{{z}}, YMMWORD PTR [rdi+22624], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22368], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22624], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rip+96f+2144]
vpermq ymm12{{k4}}{{z}}, YMMWORD PTR [rdi+22656], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22400], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22656], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rip+96f+2176]
vpermq ymm13{{k4}}{{z}}, YMMWORD PTR [rdi+22688], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22432], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22688], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rip+96f+2208]
vpermq ymm14{{k4}}{{z}}, YMMWORD PTR [rdi+22720], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22464], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22720], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rip+96f+2240]
vpermq ymm15{{k4}}{{z}}, YMMWORD PTR [rdi+22752], 224
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22496], 196
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+22752], 229
vpsllq ymm30, ymm30, 2
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rip+96f+2272]
call 54f
vmovdqu64 YMMWORD PTR [rdi+22784], ymm0
vmovdqu64 YMMWORD PTR [rdi+22816], ymm1
vmovdqu64 YMMWORD PTR [rdi+22848], ymm2
vmovdqu64 YMMWORD PTR [rdi+22880], ymm3
vmovdqu64 YMMWORD PTR [rdi+22912], ymm4
vmovdqu64 YMMWORD PTR [rdi+22944], ymm5
vmovdqu64 YMMWORD PTR [rdi+22976], ymm6
vmovdqu64 YMMWORD PTR [rdi+23008], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+22528], 230
vpsllq ymm0, ymm0, 2
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23296], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22784], 212
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23040], 228
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22272], 232
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rip+96f+2304]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+22560], 230
vpsllq ymm1, ymm1, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23328], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22816], 212
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23072], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22304], 232
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rip+96f+2336]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+22592], 230
vpsllq ymm2, ymm2, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23360], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22848], 212
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23104], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22336], 232
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rip+96f+2368]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+22624], 230
vpsllq ymm3, ymm3, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23392], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22880], 212
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23136], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22368], 232
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rip+96f+2400]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+22656], 230
vpsllq ymm4, ymm4, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23424], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22912], 212
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23168], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22400], 232
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rip+96f+2432]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+22688], 230
vpsllq ymm5, ymm5, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23456], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22944], 212
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23200], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22432], 232
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rip+96f+2464]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+22720], 230
vpsllq ymm6, ymm6, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23488], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22976], 212
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23232], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22464], 232
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rip+96f+2496]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+22752], 230
vpsllq ymm7, ymm7, 2
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23520], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23008], 212
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k4}}{{z}}, YMMWORD PTR [rdi+23264], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22496], 232
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rip+96f+2528]
mov eax, 11
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+22784], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22784], 230
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22784], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22528], 196
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22528], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm8, ymm8, ymm30
vpaddq ymm8, ymm8, YMMWORD PTR [rip+96f+256]
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+22816], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22816], 230
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22816], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22560], 196
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22560], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm9, ymm9, ymm30
vpaddq ymm9, ymm9, YMMWORD PTR [rip+96f+288]
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+22848], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22848], 230
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22848], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22592], 196
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22592], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm10, ymm10, ymm30
vpaddq ymm10, ymm10, YMMWORD PTR [rip+96f+320]
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+22880], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22880], 230
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22880], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22624], 196
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22624], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm11, ymm11, ymm30
vpaddq ymm11, ymm11, YMMWORD PTR [rip+96f+352]
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+22912], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22912], 230
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22912], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22656], 196
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22656], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm12, ymm12, ymm30
vpaddq ymm12, ymm12, YMMWORD PTR [rip+96f+384]
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+22944], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22944], 230
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22944], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22688], 196
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22688], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm13, ymm13, ymm30
vpaddq ymm13, ymm13, YMMWORD PTR [rip+96f+416]
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+22976], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22976], 230
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+22976], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22720], 196
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22720], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm14, ymm14, ymm30
vpaddq ymm14, ymm14, YMMWORD PTR [rip+96f+448]
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+23008], 96
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23008], 230
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23008], 232
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22752], 196
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+22752], 212
vpsllq ymm30, ymm30, 2
vpsubq ymm15, ymm15, ymm30
vpaddq ymm15, ymm15, YMMWORD PTR [rip+96f+480]
call 54f
vmovdqu64 YMMWORD PTR [rdi+23040], ymm0
vmovdqu64 YMMWORD PTR [rdi+23072], ymm1
vmovdqu64 YMMWORD PTR [rdi+23104], ymm2
vmovdqu64 YMMWORD PTR [rdi+23136], ymm3
vmovdqu64 YMMWORD PTR [rdi+23168], ymm4
vmovdqu64 YMMWORD PTR [rdi+23200], ymm5
vmovdqu64 YMMWORD PTR [rdi+23232], ymm6
vmovdqu64 YMMWORD PTR [rdi+23264], ymm7
mov eax, 1
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+22784], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22784], 230
vpaddq ymm0, ymm0, ymm30
mov eax, 2
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23296], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 4
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8448]
vpaddq ymm0, ymm0, ymm30
mov eax, 8
kmovw k4, eax
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8576]
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+22816], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22816], 230
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23328], 228
vpaddq ymm1, ymm1, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8456]
vpaddq ymm1, ymm1, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8584]
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+22848], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22848], 230
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23360], 228
vpaddq ymm2, ymm2, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8464]
vpaddq ymm2, ymm2, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8592]
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+22880], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22880], 230
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23392], 228
vpaddq ymm3, ymm3, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8472]
vpaddq ymm3, ymm3, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8600]
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+22912], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22912], 230
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23424], 228
vpaddq ymm4, ymm4, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8480]
vpaddq ymm4, ymm4, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8608]
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+22944], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22944], 230
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23456], 228
vpaddq ymm5, ymm5, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8488]
vpaddq ymm5, ymm5, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8616]
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+22976], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22976], 230
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23488], 228
vpaddq ymm6, ymm6, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8496]
vpaddq ymm6, ymm6, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8624]
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23008], 228
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23008], 230
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23520], 228
vpaddq ymm7, ymm7, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8504]
vpaddq ymm7, ymm7, ymm30
vpbroadcastq ymm30{{k4}}{{z}}, QWORD PTR [rdi+8632]
vpaddq ymm7, ymm7, ymm30
mov eax, 14
kmovw k5, eax
vpermq ymm8{{k5}}{{z}}, YMMWORD PTR [rdi+23040], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23040], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22784], 229
vpaddq ymm8, ymm8, ymm30
vpermq ymm9{{k5}}{{z}}, YMMWORD PTR [rdi+23072], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23072], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22816], 229
vpaddq ymm9, ymm9, ymm30
vpermq ymm10{{k5}}{{z}}, YMMWORD PTR [rdi+23104], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23104], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22848], 229
vpaddq ymm10, ymm10, ymm30
vpermq ymm11{{k5}}{{z}}, YMMWORD PTR [rdi+23136], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23136], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22880], 229
vpaddq ymm11, ymm11, ymm30
vpermq ymm12{{k5}}{{z}}, YMMWORD PTR [rdi+23168], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23168], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22912], 229
vpaddq ymm12, ymm12, ymm30
vpermq ymm13{{k5}}{{z}}, YMMWORD PTR [rdi+23200], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23200], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22944], 229
vpaddq ymm13, ymm13, ymm30
vpermq ymm14{{k5}}{{z}}, YMMWORD PTR [rdi+23232], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23232], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+22976], 229
vpaddq ymm14, ymm14, ymm30
vpermq ymm15{{k5}}{{z}}, YMMWORD PTR [rdi+23264], 248
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23264], 229
vpsllq ymm30, ymm30, 1
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23008], 229
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+23296], ymm0
vmovdqu64 YMMWORD PTR [rdi+23328], ymm1
vmovdqu64 YMMWORD PTR [rdi+23360], ymm2
vmovdqu64 YMMWORD PTR [rdi+23392], ymm3
vmovdqu64 YMMWORD PTR [rdi+23424], ymm4
vmovdqu64 YMMWORD PTR [rdi+23456], ymm5
vmovdqu64 YMMWORD PTR [rdi+23488], ymm6
vmovdqu64 YMMWORD PTR [rdi+23520], ymm7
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
jns 69b
mov eax, 9
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+23040], 231
mov eax, 10
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23296], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 12
kmovw k3, eax
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8704]
vpaddq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rip+96f+2560]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+23072], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23328], 228
vpaddq ymm1, ymm1, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8712]
vpaddq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rip+96f+2592]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+23104], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23360], 228
vpaddq ymm2, ymm2, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8720]
vpaddq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rip+96f+2624]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+23136], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23392], 228
vpaddq ymm3, ymm3, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8728]
vpaddq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rip+96f+2656]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+23168], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23424], 228
vpaddq ymm4, ymm4, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8736]
vpaddq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rip+96f+2688]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+23200], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23456], 228
vpaddq ymm5, ymm5, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8744]
vpaddq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rip+96f+2720]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+23232], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23488], 228
vpaddq ymm6, ymm6, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8752]
vpaddq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rip+96f+2752]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23264], 231
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23520], 228
vpaddq ymm7, ymm7, ymm30
vpbroadcastq ymm30{{k3}}{{z}}, QWORD PTR [rdi+8760]
vpaddq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rip+96f+2784]
vpbroadcastq ymm8{{k1}}{{z}}, QWORD PTR [rdi+14976]
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+15040]
vpaddq ymm8, ymm8, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23296], 212
vpaddq ymm8, ymm8, ymm30
vpbroadcastq ymm9{{k1}}{{z}}, QWORD PTR [rdi+14984]
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+15048]
vpaddq ymm9, ymm9, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23328], 212
vpaddq ymm9, ymm9, ymm30
vpbroadcastq ymm10{{k1}}{{z}}, QWORD PTR [rdi+14992]
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+15056]
vpaddq ymm10, ymm10, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23360], 212
vpaddq ymm10, ymm10, ymm30
vpbroadcastq ymm11{{k1}}{{z}}, QWORD PTR [rdi+15000]
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+15064]
vpaddq ymm11, ymm11, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23392], 212
vpaddq ymm11, ymm11, ymm30
vpbroadcastq ymm12{{k1}}{{z}}, QWORD PTR [rdi+15008]
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+15072]
vpaddq ymm12, ymm12, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23424], 212
vpaddq ymm12, ymm12, ymm30
vpbroadcastq ymm13{{k1}}{{z}}, QWORD PTR [rdi+15016]
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+15080]
vpaddq ymm13, ymm13, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23456], 212
vpaddq ymm13, ymm13, ymm30
vpbroadcastq ymm14{{k1}}{{z}}, QWORD PTR [rdi+15024]
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+15088]
vpaddq ymm14, ymm14, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23488], 212
vpaddq ymm14, ymm14, ymm30
vpbroadcastq ymm15{{k1}}{{z}}, QWORD PTR [rdi+15032]
vpbroadcastq ymm30{{k2}}{{z}}, QWORD PTR [rdi+15096]
vpaddq ymm15, ymm15, ymm30
vpermq ymm30{{k3}}{{z}}, YMMWORD PTR [rdi+23520], 212
vpaddq ymm15, ymm15, ymm30
call 54f
vmovdqu64 YMMWORD PTR [rdi+23552], ymm0
vmovdqu64 YMMWORD PTR [rdi+23584], ymm1
vmovdqu64 YMMWORD PTR [rdi+23616], ymm2
vmovdqu64 YMMWORD PTR [rdi+23648], ymm3
vmovdqu64 YMMWORD PTR [rdi+23680], ymm4
vmovdqu64 YMMWORD PTR [rdi+23712], ymm5
vmovdqu64 YMMWORD PTR [rdi+23744], ymm6
vmovdqu64 YMMWORD PTR [rdi+23776], ymm7
mov eax, 13
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+23296], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23040], 228
vpaddq ymm0, ymm0, ymm30
mov eax, 14
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23296], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm0, ymm0, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23552], 232
vpsubq ymm0, ymm0, ymm30
vpaddq ymm0, ymm0, YMMWORD PTR [rip+96f+2304]
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+23328], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23072], 228
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23328], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm1, ymm1, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23584], 232
vpsubq ymm1, ymm1, ymm30
vpaddq ymm1, ymm1, YMMWORD PTR [rip+96f+2336]
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+23360], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23104], 228
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23360], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm2, ymm2, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23616], 232
vpsubq ymm2, ymm2, ymm30
vpaddq ymm2, ymm2, YMMWORD PTR [rip+96f+2368]
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+23392], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23136], 228
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23392], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm3, ymm3, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23648], 232
vpsubq ymm3, ymm3, ymm30
vpaddq ymm3, ymm3, YMMWORD PTR [rip+96f+2400]
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+23424], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23168], 228
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23424], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm4, ymm4, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23680], 232
vpsubq ymm4, ymm4, ymm30
vpaddq ymm4, ymm4, YMMWORD PTR [rip+96f+2432]
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+23456], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23200], 228
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23456], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm5, ymm5, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23712], 232
vpsubq ymm5, ymm5, ymm30
vpaddq ymm5, ymm5, YMMWORD PTR [rip+96f+2464]
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+23488], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23232], 228
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23488], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm6, ymm6, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23744], 232
vpsubq ymm6, ymm6, ymm30
vpaddq ymm6, ymm6, YMMWORD PTR [rip+96f+2496]
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+23520], 230
vpermq ymm30{{k1}}{{z}}, YMMWORD PTR [rdi+23264], 228
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23520], 224
vpsllq ymm30, ymm30, 1
vpaddq ymm7, ymm7, ymm30
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23776], 232
vpsubq ymm7, ymm7, ymm30
vpaddq ymm7, ymm7, YMMWORD PTR [rip+96f+2528]
vmovdqu64 ymm8, YMMWORD PTR [rdi+23552]
vmovdqu64 ymm9, YMMWORD PTR [rdi+23584]
vmovdqu64 ymm10, YMMWORD PTR [rdi+23616]
vmovdqu64 ymm11, YMMWORD PTR [rdi+23648]
vmovdqu64 ymm12, YMMWORD PTR [rdi+23680]
vmovdqu64 ymm13, YMMWORD PTR [rdi+23712]
vmovdqu64 ymm14, YMMWORD PTR [rdi+23744]
vmovdqu64 ymm15, YMMWORD PTR [rdi+23776]
call 54f
vmovdqu64 YMMWORD PTR [rdi+23808], ymm0
vmovdqu64 YMMWORD PTR [rdi+23840], ymm1
vmovdqu64 YMMWORD PTR [rdi+23872], ymm2
vmovdqu64 YMMWORD PTR [rdi+23904], ymm3
vmovdqu64 YMMWORD PTR [rdi+23936], ymm4
vmovdqu64 YMMWORD PTR [rdi+23968], ymm5
vmovdqu64 YMMWORD PTR [rdi+24000], ymm6
vmovdqu64 YMMWORD PTR [rdi+24032], ymm7
mov eax, 3
kmovw k1, eax
vpermq ymm0{{k1}}{{z}}, YMMWORD PTR [rdi+23808], 228
vpsllq ymm0, ymm0, 1
mov eax, 4
kmovw k2, eax
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23552], 196
vpaddq ymm0, ymm0, ymm30
vpermq ymm1{{k1}}{{z}}, YMMWORD PTR [rdi+23840], 228
vpsllq ymm1, ymm1, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23584], 196
vpaddq ymm1, ymm1, ymm30
vpermq ymm2{{k1}}{{z}}, YMMWORD PTR [rdi+23872], 228
vpsllq ymm2, ymm2, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23616], 196
vpaddq ymm2, ymm2, ymm30
vpermq ymm3{{k1}}{{z}}, YMMWORD PTR [rdi+23904], 228
vpsllq ymm3, ymm3, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23648], 196
vpaddq ymm3, ymm3, ymm30
vpermq ymm4{{k1}}{{z}}, YMMWORD PTR [rdi+23936], 228
vpsllq ymm4, ymm4, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23680], 196
vpaddq ymm4, ymm4, ymm30
vpermq ymm5{{k1}}{{z}}, YMMWORD PTR [rdi+23968], 228
vpsllq ymm5, ymm5, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23712], 196
vpaddq ymm5, ymm5, ymm30
vpermq ymm6{{k1}}{{z}}, YMMWORD PTR [rdi+24000], 228
vpsllq ymm6, ymm6, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23744], 196
vpaddq ymm6, ymm6, ymm30
vpermq ymm7{{k1}}{{z}}, YMMWORD PTR [rdi+24032], 228
vpsllq ymm7, ymm7, 1
vpermq ymm30{{k2}}{{z}}, YMMWORD PTR [rdi+23776], 196
vpaddq ymm7, ymm7, ymm30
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
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vzeroupper
movq xmm10, rsi
mov rax, QWORD PTR [rdi+3040]
mov rcx, QWORD PTR [rdi+3104]
mov rdx, QWORD PTR [rdi+3168]
mov r14, QWORD PTR [rdi+3232]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], rax
mov QWORD PTR [rdi+752], r9
mov QWORD PTR [rdi+760], r10
mov QWORD PTR [rdi+768], rdx
mov QWORD PTR [rdi+776], r11
mov r8, QWORD PTR [rdi+3008]
mov r9, QWORD PTR [rdi+3072]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3136]
mov r12, QWORD PTR [rdi+3200]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+736]
adc r9, QWORD PTR [rdi+744]
adc r10, QWORD PTR [rdi+752]
adc r11, QWORD PTR [rdi+760]
adc r12, QWORD PTR [rdi+768]
adc r13, QWORD PTR [rdi+776]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov rax, QWORD PTR [rdi+3048]
mov rcx, QWORD PTR [rdi+3112]
mov rdx, QWORD PTR [rdi+3176]
mov r14, QWORD PTR [rdi+3240]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], rax
mov QWORD PTR [rdi+800], r9
mov QWORD PTR [rdi+808], r10
mov QWORD PTR [rdi+816], rdx
mov QWORD PTR [rdi+824], r11
mov r8, QWORD PTR [rdi+3016]
mov r9, QWORD PTR [rdi+3080]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3144]
mov r12, QWORD PTR [rdi+3208]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+784]
adc r9, QWORD PTR [rdi+792]
adc r10, QWORD PTR [rdi+800]
adc r11, QWORD PTR [rdi+808]
adc r12, QWORD PTR [rdi+816]
adc r13, QWORD PTR [rdi+824]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov rax, QWORD PTR [rdi+3056]
mov rcx, QWORD PTR [rdi+3120]
mov rdx, QWORD PTR [rdi+3184]
mov r14, QWORD PTR [rdi+3248]
mov r8, rax
shl r8, 48
shr rax, 16
mov r9, rcx
shl r9, 16
shr rcx, 48
mov r10, rdx
shl r10, 48
or r10, rcx
shr rdx, 16
mov r11, r14
shl r11, 16
shr r14, 48
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], rax
mov QWORD PTR [rdi+848], r9
mov QWORD PTR [rdi+856], r10
mov QWORD PTR [rdi+864], rdx
mov QWORD PTR [rdi+872], r11
mov r8, QWORD PTR [rdi+3024]
mov r9, QWORD PTR [rdi+3088]
mov r10, r9
shl r9, 32
shr r10, 32
mov r11, QWORD PTR [rdi+3152]
mov r12, QWORD PTR [rdi+3216]
mov r13, r12
shl r12, 32
shr r13, 32
add r8, QWORD PTR [rdi+832]
adc r9, QWORD PTR [rdi+840]
adc r10, QWORD PTR [rdi+848]
adc r11, QWORD PTR [rdi+856]
adc r12, QWORD PTR [rdi+864]
adc r13, QWORD PTR [rdi+872]
adc r14, 0
sub r8, QWORD PTR [rdi+64]
sbb r9, QWORD PTR [rdi+72]
sbb r10, QWORD PTR [rdi+80]
sbb r11, QWORD PTR [rdi+88]
sbb r12, QWORD PTR [rdi+96]
sbb r13, QWORD PTR [rdi+104]
sbb r14, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov r14, rax
shl r14, 1
add r8, rcx
adc r9, rdx
adc r10, r14
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], r9
mov QWORD PTR [rdi+848], r10
mov QWORD PTR [rdi+856], r11
mov QWORD PTR [rdi+864], r12
mov QWORD PTR [rdi+872], r13
movabs rax, -17179869182
mov QWORD PTR [rdi+928], rax
movabs rax, 17179869185
mov QWORD PTR [rdi+936], rax
movabs rax, -17179869184
mov QWORD PTR [rdi+944], rax
movabs rax, 17179869185
mov QWORD PTR [rdi+952], rax
mov eax, 2
mov QWORD PTR [rdi+960], rax
xor eax, eax
mov QWORD PTR [rdi+968], rax
ret
51:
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
add rsi, 9
test r11b, 64
jnz 87f
test r11b, 16
jnz 83f
lea rcx, [rdi+13312]
call 84f
call 84f
call 84f
call 84f
test r11b, 1
jz 82f
test r11b, 8
jnz 82f
call 84f
call 84f
call 84f
call 84f
vmovdqu64 zmm20, ZMMWORD PTR [rdi+13312+256]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+13312+320]
vmovdqu64 zmm22, ZMMWORD PTR [rdi+13312+384]
vmovdqu64 zmm23, ZMMWORD PTR [rdi+13312+448]
call 85f
vmovdqa64 ymm8, ymm0
vmovdqa64 ymm9, ymm1
vmovdqa64 ymm10, ymm2
vmovdqa64 ymm11, ymm3
vmovdqa64 ymm12, ymm4
vmovdqa64 ymm13, ymm5
vmovdqa64 ymm14, ymm6
vmovdqa64 ymm15, ymm7
82:
vmovdqu64 zmm20, ZMMWORD PTR [rdi+13312]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+13312+64]
vmovdqu64 zmm22, ZMMWORD PTR [rdi+13312+128]
vmovdqu64 zmm23, ZMMWORD PTR [rdi+13312+192]
call 85f
test r11b, 8
jz 72f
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
vinserti64x4 zmm24, zmm0, ymm4, 1
vinserti64x4 zmm25, zmm1, ymm5, 1
vinserti64x4 zmm26, zmm2, ymm6, 1
vinserti64x4 zmm27, zmm3, ymm7, 1
vpunpcklqdq zmm28, zmm24, zmm25
vpunpckhqdq zmm29, zmm24, zmm25
vpunpcklqdq zmm30, zmm26, zmm27
vpunpckhqdq zmm31, zmm26, zmm27
vmovdqu64 zmm20, ZMMWORD PTR [rip+99f]
vpermi2q zmm20, zmm28, zmm30
vmovdqu64 zmm22, ZMMWORD PTR [rip+99f+64]
vpermi2q zmm22, zmm28, zmm30
vmovdqu64 zmm21, ZMMWORD PTR [rip+99f]
vpermi2q zmm21, zmm29, zmm31
vmovdqu64 zmm23, ZMMWORD PTR [rip+99f+64]
vpermi2q zmm23, zmm29, zmm31
movzx eax, WORD PTR [r8+1]
cmp eax, 65535
je 77f
vmovdqu64 ZMMWORD PTR [rdi+rax], zmm20
77:
movzx eax, WORD PTR [r8+3]
cmp eax, 65535
je 78f
vmovdqu64 ZMMWORD PTR [rdi+rax], zmm21
78:
movzx eax, WORD PTR [r8+5]
cmp eax, 65535
je 79f
vmovdqu64 ZMMWORD PTR [rdi+rax], zmm22
79:
movzx eax, WORD PTR [r8+7]
cmp eax, 65535
je 80f
vmovdqu64 ZMMWORD PTR [rdi+rax], zmm23
80:
jmp 98b
83:
movzx eax, WORD PTR [r8+1]
lea rcx, [rdi+rax]
cmp eax, 65535
jne 92f
lea rcx, [rdi+13312]
92:
call 84f
movzx eax, WORD PTR [r8+3]
lea rcx, [rdi+rax]
cmp eax, 65535
jne 93f
lea rcx, [rdi+13312]
93:
call 84f
movzx eax, WORD PTR [r8+5]
lea rcx, [rdi+rax]
cmp eax, 65535
jne 94f
lea rcx, [rdi+13312]
94:
call 84f
movzx eax, WORD PTR [r8+7]
lea rcx, [rdi+rax]
cmp eax, 65535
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
lea rcx, [rdi+13312]
call 84f
call 84f
call 84f
call 84f
vmovdqu64 zmm20, ZMMWORD PTR [rdi+13312]
vmovdqu64 zmm21, ZMMWORD PTR [rdi+13312+64]
vmovdqu64 zmm22, ZMMWORD PTR [rdi+13312+128]
vmovdqu64 zmm23, ZMMWORD PTR [rdi+13312+192]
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
vpxorq zmm16, zmm16, zmm16
72:
movzx eax, WORD PTR [rsi]
add rsi, 2
mov edx, eax
and edx, -64
test al, 32
jnz 75f
vmovdqu64 zmm17, ZMMWORD PTR [rdi+rdx]
test al, 7
jz 73f
mov edx, eax
and edx, 7
vmovq xmm18, rdx
vpsllq zmm17, zmm17, xmm18
73:
test al, 8
jnz 76f
vpaddq zmm16, zmm16, zmm17
test al, 16
jz 72b
jmp 77f
76:
vpsubq zmm16, zmm16, zmm17
test al, 16
jz 72b
jmp 77f
75:
vpaddq zmm16, zmm16, ZMMWORD PTR [r9+rdx]
test al, 16
jz 72b
77:
vmovdqu64 ZMMWORD PTR [rcx], zmm16
add rcx, 64
ret
85:
vpunpcklqdq zmm24, zmm20, zmm21
vpunpckhqdq zmm25, zmm20, zmm21
vpunpcklqdq zmm26, zmm22, zmm23
vpunpckhqdq zmm27, zmm22, zmm23
vmovdqu64 zmm0, ZMMWORD PTR [rip+99f]
vpermi2q zmm0, zmm24, zmm26
vmovdqu64 zmm2, ZMMWORD PTR [rip+99f+64]
vpermi2q zmm2, zmm24, zmm26
vmovdqu64 zmm1, ZMMWORD PTR [rip+99f]
vpermi2q zmm1, zmm25, zmm27
vmovdqu64 zmm3, ZMMWORD PTR [rip+99f+64]
vpermi2q zmm3, zmm25, zmm27
vextracti64x4 ymm4, zmm0, 1
vextracti64x4 ymm5, zmm1, 1
vextracti64x4 ymm6, zmm2, 1
vextracti64x4 ymm7, zmm3, 1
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
201:
.byte 64, 0, 55, 64, 55, 128, 55, 192, 55, 192, 8
.byte 9, 128, 55, 192, 55, 255, 255, 255, 255, 81, 55, 16, 55, 208, 32, 208, 32
.byte 1, 0, 56, 64, 56, 128, 56, 255, 255, 128, 55, 145, 55, 192, 55, 193, 55, 8, 32, 9, 32, 48, 0, 144, 55, 208, 32, 16, 55, 192, 55, 193, 55, 8, 32, 9, 32, 48, 0, 144, 55, 208, 32
.byte 1, 192, 56, 128, 55, 255, 255, 255, 255, 0, 56, 72, 56, 112, 0, 192, 55, 193, 55, 8, 32, 9, 32, 48, 0, 208, 32, 208, 32, 0, 56, 72, 56, 112, 0, 0, 56, 72, 56, 112, 0, 208, 32, 208, 32
.byte 3, 0, 55, 192, 55, 0, 57, 64, 57, 208, 56, 66, 55, 83, 55, 129, 55, 152, 56, 144, 56, 0, 56, 72, 56, 112, 0, 129, 55, 136, 56, 176, 0, 129, 55, 136, 56, 176, 0, 129, 55, 136, 56, 176, 0
.byte 80, 0, 54, 255, 255, 255, 255, 255, 255, 16, 55, 208, 55, 16, 57, 80, 57
.byte 128
202:
.byte 64, 128, 57, 192, 57, 192, 56, 64, 55, 0, 58
.byte 64, 128, 55, 128, 56, 0, 56, 64, 56, 0, 59
.byte 64, 0, 55, 192, 55, 0, 57, 64, 57, 0, 60
.byte 64, 0, 59, 64, 59, 128, 59, 192, 59, 0, 61
.byte 64, 0, 60, 64, 60, 128, 60, 192, 60, 0, 62
.byte 64, 0, 61, 64, 61, 128, 61, 192, 61, 0, 63
.byte 64, 0, 62, 64, 62, 128, 62, 192, 62, 0, 64
.byte 1, 0, 63, 64, 63, 128, 63, 192, 63, 208, 56, 208, 57, 144, 57, 16, 56, 144, 57, 208, 57, 208, 57, 144, 55
.byte 1, 192, 57, 128, 57, 0, 64, 64, 64, 144, 56, 144, 55, 16, 57, 208, 55, 144, 56, 144, 56, 16, 55, 208, 55
.byte 1, 128, 64, 192, 64, 128, 56, 128, 55, 16, 55, 144, 59, 80, 59, 16, 59, 208, 55, 16, 59, 80, 59, 80, 59
.byte 1, 0, 55, 64, 59, 0, 59, 192, 55, 144, 60, 80, 60, 16, 60, 144, 61, 16, 60, 80, 60, 80, 60, 16, 61
.byte 1, 64, 60, 0, 60, 0, 65, 64, 65, 80, 61, 16, 61, 144, 62, 80, 62, 80, 61, 80, 61, 16, 62, 80, 62
.byte 1, 128, 65, 192, 65, 64, 61, 0, 61, 16, 62, 64, 55, 208, 56, 80, 55, 80, 63, 80, 62, 64, 55, 208, 56, 18, 63, 144, 63
.byte 1, 0, 62, 64, 63, 64, 62, 128, 63, 64, 56, 16, 56, 80, 56, 208, 57, 64, 57, 16, 57, 64, 56, 16, 56, 210, 63, 144, 57, 64, 57, 16, 57
.byte 1, 192, 57, 128, 57, 0, 66, 64, 66, 80, 57, 80, 64, 192, 59, 144, 59, 208, 59, 18, 64, 144, 64, 192, 59, 144, 59, 210, 64
.byte 1, 128, 66, 192, 66, 64, 64, 128, 64, 144, 56, 192, 60, 144, 60, 208, 60, 80, 59, 144, 55, 192, 60, 144, 60, 18, 55, 16, 59
.byte 1, 128, 56, 64, 59, 128, 55, 0, 59, 192, 61, 144, 61, 208, 61, 80, 60, 192, 62, 144, 62, 192, 61, 144, 61, 210, 55, 16, 60, 192, 62, 144, 62
.byte 1, 64, 60, 0, 60, 0, 67, 64, 67, 208, 62, 80, 65, 2, 63, 208, 65, 64, 55, 208, 56, 18, 65, 144, 65, 2, 63, 208, 65, 80, 61
.byte 1, 128, 67, 192, 67, 64, 65, 64, 55, 16, 61, 194, 63, 16, 62, 64, 56, 16, 56, 80, 62, 16, 61, 194, 63, 16, 62, 80, 63, 80, 62
.byte 1, 192, 56, 128, 65, 64, 56, 0, 56, 2, 64, 144, 63, 64, 57, 16, 57, 144, 57, 194, 64, 16, 66, 2, 64, 144, 63, 208, 57, 144, 57, 194, 64, 16, 66
.byte 1, 64, 57, 0, 57, 0, 68, 64, 68, 192, 59, 144, 59, 144, 66, 2, 55, 208, 66, 192, 60, 144, 60, 80, 66, 144, 66, 2, 55, 208, 66, 80, 64
.byte 1, 128, 68, 192, 68, 192, 59, 128, 59, 144, 64, 194, 55, 144, 56, 192, 61, 144, 61, 144, 55, 144, 64, 194, 55, 144, 56, 80, 59, 144, 55
.byte 3, 192, 60, 128, 60, 192, 61, 128, 61, 2, 65, 16, 59, 192, 62, 144, 62, 16, 60, 0, 67, 73, 67, 90, 67, 2, 65, 16, 59, 80, 60, 16, 60, 2, 63, 208, 65
.byte 3, 192, 62, 128, 62, 0, 67, 64, 67, 81, 61, 192, 67, 73, 65, 90, 65, 81, 63, 192, 56, 137, 65, 154, 65, 144, 67, 194, 63, 16, 62, 80, 55, 2, 64, 144, 63
.byte 3, 0, 63, 192, 65, 64, 61, 192, 67, 209, 57, 0, 56, 73, 57, 90, 57, 81, 66, 0, 68, 73, 68, 90, 68, 80, 56, 194, 64, 16, 66, 16, 57, 2, 55, 208, 66
.byte 3, 64, 65, 64, 63, 192, 56, 128, 65, 81, 64, 192, 68, 201, 59, 218, 59, 81, 59, 192, 60, 137, 60, 154, 60, 144, 68, 194, 55, 144, 56, 144, 59, 2, 65, 16, 59
.byte 1, 128, 67, 255, 255, 255, 255, 255, 255, 81, 60, 208, 32, 208, 32, 208, 32, 208, 61, 208, 32, 208, 32, 208, 32
.byte 1, 192, 63, 0, 62, 255, 255, 255, 255, 16, 60, 16, 61, 208, 32, 208, 32, 144, 55, 80, 62, 208, 32, 208, 32
.byte 1, 64, 55, 0, 64, 255, 255, 255, 255, 208, 63, 16, 62, 208, 32, 208, 32, 144, 64, 144, 57, 208, 32, 208, 32
.byte 1, 128, 63, 192, 57, 0, 56, 255, 255, 80, 55, 16, 64, 16, 64, 208, 32, 144, 66, 144, 66, 80, 55, 208, 32
.byte 1, 64, 57, 64, 66, 0, 68, 64, 68, 144, 63, 208, 57, 16, 62, 208, 57, 144, 57, 144, 64, 144, 63, 208, 63
.byte 1, 64, 56, 192, 64, 0, 66, 0, 57, 80, 57, 16, 61, 80, 66, 80, 66, 80, 62, 80, 57, 16, 60, 144, 55
.byte 9, 0, 55, 192, 66, 64, 64, 192, 68, 64, 56, 81, 56, 192, 64, 209, 64, 0, 68, 17, 68, 0, 56, 17, 56
.byte 1, 192, 59, 64, 59, 192, 60, 128, 60, 64, 68, 81, 68, 0, 66, 17, 66, 0, 57, 17, 57, 16, 57, 64, 68, 81, 68, 0, 66, 17, 66, 0, 57, 17, 57, 16, 60
.byte 1, 128, 68, 192, 55, 128, 56, 128, 59, 16, 55, 208, 66, 80, 64, 208, 68, 64, 56, 81, 56, 192, 64, 209, 64, 0, 68, 17, 68, 0, 56, 17, 56
.byte 1, 0, 65, 0, 59, 64, 60, 192, 61, 208, 59, 80, 59, 208, 60, 144, 60, 64, 68, 81, 68, 0, 66, 17, 66, 0, 57, 17, 57, 144, 60
.byte 1, 64, 55, 0, 64, 128, 66, 128, 63, 128, 61, 145, 61, 208, 62, 128, 62, 145, 62, 16, 67, 16, 55, 144, 68, 208, 66, 208, 55
.byte 1, 192, 57, 0, 62, 128, 57, 128, 64, 64, 67, 81, 67, 16, 63, 192, 65, 209, 65, 80, 61, 80, 64, 144, 56, 208, 68, 144, 59
.byte 1, 192, 63, 64, 57, 0, 61, 64, 66, 192, 67, 209, 67, 80, 65, 64, 63, 81, 63, 208, 56, 208, 59, 16, 65, 80, 59, 16, 59
.byte 1, 64, 62, 128, 55, 0, 60, 255, 255, 128, 65, 145, 65, 144, 67, 208, 61, 208, 32, 208, 60, 80, 60, 144, 60, 208, 32
.byte 1, 64, 56, 192, 64, 0, 68, 0, 56, 0, 61, 200, 63, 112, 0, 64, 57, 72, 66, 112, 0, 128, 63, 8, 62, 112, 0, 72, 66, 72, 57, 240, 0, 192, 57, 136, 66, 112, 0, 192, 57, 136, 66, 112, 0, 0, 61, 200, 63, 112, 0, 192, 57, 136, 66, 112, 0
.byte 1, 64, 68, 0, 66, 0, 57, 128, 61, 81, 56, 8, 62, 136, 63, 240, 0, 208, 64, 16, 68, 81, 56, 0, 61, 200, 63, 112, 0, 208, 64, 16, 68
.byte 1, 192, 62, 128, 62, 0, 67, 0, 55, 80, 68, 80, 68, 80, 68, 16, 56, 0, 61, 208, 63, 80, 56, 192, 57, 144, 66, 16, 56
.byte 1, 128, 68, 192, 66, 192, 55, 64, 67, 16, 66, 80, 68, 208, 64, 144, 62, 16, 66, 81, 56, 1, 57, 200, 62, 201, 62, 176, 0, 64, 66, 80, 57
.byte 1, 0, 63, 192, 65, 64, 61, 64, 64, 16, 68, 144, 62, 16, 56, 144, 62, 129, 61, 8, 67, 9, 67, 176, 0, 0, 62, 144, 63, 1, 55, 200, 62, 201, 62, 176, 0, 64, 57, 72, 66, 112, 0
.byte 1, 128, 56, 192, 68, 128, 59, 192, 67, 16, 66, 144, 62, 80, 62, 144, 55, 129, 68, 8, 67, 9, 67, 176, 0, 128, 63, 8, 62, 112, 0, 80, 68, 208, 66
.byte 1, 64, 65, 64, 63, 192, 56, 192, 59, 208, 61, 16, 60, 144, 57, 144, 64, 80, 68, 208, 66, 80, 68, 208, 66
.byte 1, 0, 65, 64, 59, 255, 255, 255, 255, 80, 55, 16, 64, 208, 32, 208, 32, 80, 68, 208, 66, 208, 32, 208, 32
.byte 16, 0, 59, 128, 65, 128, 67, 192, 60, 0, 57, 216, 62, 192, 55, 88, 67, 128, 61, 24, 67, 0, 63, 216, 65
.byte 16, 64, 60, 128, 60, 0, 61, 192, 63, 0, 55, 216, 62, 64, 61, 80, 64, 128, 68, 24, 67, 128, 56, 208, 68
.byte 16, 192, 57, 128, 66, 192, 64, 64, 56, 144, 59, 208, 67, 80, 65, 80, 63
.byte 16, 0, 68, 0, 56, 64, 57, 64, 66, 208, 56, 208, 59, 16, 65, 80, 59
.byte 1, 0, 66, 128, 62, 255, 255, 255, 255, 0, 59, 8, 68, 112, 0, 0, 61, 72, 57, 112, 0, 208, 32, 208, 32, 64, 60, 8, 68, 112, 0, 128, 67, 72, 57, 112, 0, 208, 32, 208, 32
.byte 1, 64, 62, 128, 55, 128, 63, 0, 62, 16, 66, 144, 62, 0, 59, 8, 68, 112, 0, 16, 66, 128, 67, 72, 57, 112, 0, 64, 60, 8, 68, 112, 0, 144, 62, 0, 61, 72, 57, 112, 0
.byte 1, 192, 61, 0, 60, 128, 57, 128, 64, 80, 62, 0, 56, 136, 65, 176, 0, 0, 56, 136, 60, 112, 0, 64, 66, 200, 60, 176, 0, 0, 61, 72, 57, 112, 0, 144, 55, 144, 63, 16, 62
.byte 1, 64, 55, 0, 64, 64, 68, 192, 66, 209, 61, 64, 66, 200, 63, 112, 0, 136, 65, 8, 56, 112, 0, 136, 60, 8, 56, 240, 0, 209, 61, 80, 62, 144, 55, 144, 63
.byte 1, 0, 57, 192, 55, 64, 67, 128, 61, 200, 60, 72, 66, 112, 0, 200, 63, 72, 66, 240, 0, 16, 60, 80, 55, 16, 62, 80, 62, 16, 60, 0, 59, 0, 68, 176, 0
.byte 1, 0, 63, 192, 65, 0, 55, 192, 62, 80, 55, 144, 57, 80, 55, 144, 64, 208, 61, 144, 57, 64, 60, 0, 68, 176, 0, 144, 64
.byte 1, 64, 61, 64, 64, 128, 68, 0, 67, 80, 55, 16, 64, 80, 55, 80, 68, 128, 67, 64, 57, 176, 0, 16, 64, 0, 61, 64, 57, 176, 0, 80, 68
.byte 1, 128, 56, 192, 68, 128, 59, 192, 67, 208, 66, 16, 57, 208, 55, 80, 55, 208, 66, 16, 57, 208, 55, 209, 61
.byte 1, 64, 65, 64, 63, 192, 56, 192, 59, 16, 60, 16, 63, 144, 57, 16, 63, 65, 67, 136, 61, 137, 61, 176, 0, 128, 65, 0, 56, 176, 0, 193, 65, 8, 55, 9, 55, 176, 0, 128, 60, 16, 56
.byte 1, 0, 65, 64, 59, 0, 66, 128, 62, 144, 64, 16, 63, 16, 64, 16, 63, 193, 62, 72, 61, 73, 61, 176, 0, 192, 60, 64, 66, 176, 0, 65, 64, 136, 68, 137, 68, 176, 0, 192, 63, 80, 66
.byte 1, 128, 55, 128, 63, 0, 62, 64, 62, 80, 68, 16, 63, 208, 66, 16, 63, 1, 67, 136, 61, 137, 61, 176, 0, 0, 56, 136, 65, 176, 0, 129, 56, 8, 55, 9, 55, 176, 0, 0, 56, 136, 60, 112, 0
.byte 1, 0, 59, 64, 60, 0, 68, 128, 67, 16, 57, 16, 63, 208, 55, 16, 63, 193, 68, 72, 61, 73, 61, 176, 0, 64, 66, 200, 60, 176, 0, 129, 59, 136, 68, 137, 68, 176, 0, 64, 66, 200, 63, 112, 0
.byte 1, 64, 57, 0, 61, 192, 61, 0, 60, 208, 57, 144, 66, 208, 64, 80, 56, 80, 55, 208, 67, 80, 55, 208, 67
.byte 16, 128, 57, 128, 64, 0, 64, 64, 68, 64, 67, 152, 61, 64, 65, 88, 63, 192, 65, 24, 55, 192, 56, 216, 59
.byte 16, 192, 66, 0, 56, 128, 65, 128, 60, 192, 62, 88, 61, 0, 65, 88, 59, 64, 64, 152, 68, 0, 66, 152, 62
.byte 16, 0, 57, 0, 63, 192, 55, 64, 66, 0, 67, 152, 61, 128, 55, 144, 63, 128, 56, 24, 55, 0, 62, 80, 62
.byte 16, 192, 60, 192, 63, 192, 57, 128, 66, 192, 68, 88, 61, 0, 59, 80, 60, 128, 59, 152, 68, 0, 68, 144, 67
.byte 16, 192, 64, 64, 56, 64, 55, 192, 67, 80, 57, 16, 61, 208, 61, 16, 60
.byte 1, 64, 67, 64, 65, 255, 255, 255, 255, 192, 55, 200, 57, 176, 0, 128, 57, 200, 66, 176, 0, 208, 32, 208, 32, 192, 55, 136, 65, 176, 0, 128, 57, 200, 60, 176, 0, 208, 32, 208, 32
.byte 1, 64, 63, 192, 65, 255, 255, 255, 255, 80, 67, 80, 65, 208, 32, 208, 32, 192, 55, 200, 60, 176, 0, 128, 57, 136, 65, 176, 0, 208, 32, 208, 32
.byte 1, 192, 56, 192, 59, 255, 255, 255, 255, 80, 63, 208, 65, 208, 32, 208, 32, 192, 55, 200, 66, 176, 0, 128, 57, 200, 57, 176, 0, 208, 32, 208, 32
.byte 1, 192, 62, 0, 65, 255, 255, 255, 255, 208, 56, 208, 59, 208, 32, 208, 32, 0, 64, 200, 57, 176, 0, 0, 57, 200, 66, 176, 0, 208, 32, 208, 32
.byte 1, 64, 59, 64, 64, 255, 255, 255, 255, 208, 62, 16, 65, 208, 32, 208, 32, 0, 64, 136, 65, 176, 0, 0, 57, 200, 60, 176, 0, 208, 32, 208, 32
.byte 1, 0, 66, 128, 62, 255, 255, 255, 255, 80, 59, 80, 64, 208, 32, 208, 32, 0, 64, 200, 60, 176, 0, 0, 57, 136, 65, 176, 0, 208, 32, 208, 32
.byte 1, 0, 67, 128, 61, 255, 255, 255, 255, 16, 66, 144, 62, 208, 32, 208, 32, 0, 64, 200, 66, 176, 0, 0, 57, 200, 57, 176, 0, 208, 32, 208, 32
.byte 1, 128, 55, 128, 63, 128, 56, 0, 55, 16, 67, 144, 61, 16, 66, 16, 67, 0, 57, 200, 57, 176, 0, 0, 64, 200, 66, 176, 0, 144, 61, 144, 62
.byte 1, 0, 62, 64, 62, 192, 68, 64, 61, 144, 55, 144, 63, 80, 59, 144, 55, 0, 57, 136, 65, 176, 0, 0, 64, 200, 60, 176, 0, 144, 63, 80, 64
.byte 1, 0, 59, 64, 60, 128, 59, 128, 68, 16, 62, 80, 62, 208, 62, 16, 62, 0, 57, 200, 60, 176, 0, 0, 64, 136, 65, 176, 0, 80, 62, 16, 65
.byte 1, 0, 68, 128, 67, 64, 57, 0, 61, 16, 59, 80, 60, 208, 56, 16, 59, 0, 57, 200, 66, 176, 0, 0, 64, 200, 57, 176, 0, 80, 60, 208, 59
.byte 1, 192, 61, 0, 60, 0, 67, 128, 61, 16, 68, 144, 67, 80, 63, 16, 68, 128, 57, 200, 57, 176, 0, 192, 55, 200, 66, 176, 0, 144, 67, 208, 65
.byte 1, 0, 66, 128, 62, 128, 55, 128, 63, 208, 61, 16, 60, 80, 67, 208, 61, 128, 57, 136, 65, 176, 0, 192, 55, 200, 60, 176, 0, 16, 60, 80, 65
.byte 1, 64, 59, 64, 64, 0, 62, 64, 62, 16, 66, 144, 62, 192, 55, 200, 57, 176, 0, 16, 66, 128, 57, 200, 60, 176, 0, 192, 55, 136, 65, 176, 0, 144, 62, 128, 57, 200, 66, 176, 0
.byte 1, 192, 62, 0, 65, 0, 59, 64, 60, 80, 59, 128, 66, 72, 66, 176, 0, 128, 60, 72, 66, 112, 0, 192, 63, 72, 66, 176, 0, 128, 57, 200, 66, 176, 0, 80, 64, 16, 62, 144, 55
.byte 1, 192, 56, 192, 59, 0, 68, 128, 67, 209, 62, 0, 56, 72, 66, 112, 0, 128, 66, 72, 68, 48, 0, 128, 60, 72, 68, 176, 0, 209, 62, 16, 67, 80, 57, 144, 59
.byte 1, 64, 63, 192, 65, 192, 61, 0, 60, 192, 63, 72, 68, 48, 0, 0, 56, 72, 68, 176, 0, 128, 66, 8, 63, 176, 0, 128, 60, 8, 63, 112, 0, 208, 68, 144, 56, 16, 55, 80, 61
.byte 1, 64, 67, 64, 65, 0, 66, 128, 62, 192, 63, 8, 63, 176, 0, 0, 56, 8, 63, 112, 0, 128, 66, 136, 64, 48, 0, 128, 60, 136, 64, 176, 0, 144, 68, 16, 61, 144, 61, 144, 63
.byte 1, 0, 69, 64, 69, 128, 69, 192, 69, 192, 63, 136, 64, 48, 0, 0, 56, 136, 64, 176, 0, 72, 66, 136, 66, 240, 0, 72, 66, 136, 60, 112, 0, 80, 62, 80, 59, 80, 64, 16, 62
.byte 1, 64, 64, 0, 62, 0, 70, 64, 70, 72, 66, 200, 63, 240, 0, 72, 66, 8, 56, 112, 0, 72, 68, 136, 66, 112, 0, 72, 68, 136, 60, 176, 0, 144, 55, 16, 67, 80, 57, 144, 59
.byte 1, 128, 70, 192, 70, 128, 55, 0, 67, 72, 68, 200, 63, 112, 0, 72, 68, 8, 56, 176, 0, 8, 63, 136, 66, 240, 0, 8, 63, 136, 60, 112, 0, 208, 68, 144, 56, 16, 55, 80, 61
.byte 1, 64, 57, 128, 59, 192, 68, 128, 56, 8, 63, 200, 63, 240, 0, 8, 63, 8, 56, 112, 0, 136, 64, 136, 66, 112, 0, 136, 64, 136, 60, 176, 0, 144, 68, 16, 61, 144, 61, 144, 63
.byte 1, 0, 55, 64, 61, 128, 68, 0, 61, 136, 64, 200, 63, 112, 0, 136, 64, 8, 56, 176, 0, 16, 65, 208, 56, 80, 62, 80, 59, 16, 65, 192, 55, 192, 57, 176, 0
.byte 1, 128, 61, 128, 63, 64, 62, 64, 59, 208, 56, 16, 59, 208, 56, 80, 60, 208, 62, 16, 59, 192, 55, 128, 65, 176, 0, 80, 60
.byte 1, 0, 71, 64, 71, 128, 71, 192, 71, 208, 56, 208, 59, 208, 56, 16, 68, 192, 55, 192, 60, 176, 0, 208, 59, 192, 55, 192, 66, 176, 0, 16, 68
.byte 1, 192, 55, 0, 72, 64, 72, 128, 72, 208, 56, 144, 67, 208, 56, 80, 63, 0, 64, 192, 57, 176, 0, 144, 67, 0, 64, 128, 65, 176, 0, 80, 63
.byte 1, 192, 72, 0, 73, 64, 73, 128, 73, 208, 56, 208, 65, 208, 56, 208, 61, 0, 64, 192, 60, 176, 0, 208, 65, 0, 64, 192, 66, 176, 0, 208, 61
.byte 1, 192, 73, 0, 64, 0, 74, 64, 74, 208, 56, 16, 60, 208, 56, 80, 67, 0, 57, 192, 57, 176, 0, 16, 60, 0, 57, 128, 65, 176, 0, 80, 67
.byte 1, 128, 74, 192, 74, 0, 75, 64, 75, 208, 56, 80, 65, 208, 56, 16, 66, 0, 57, 192, 60, 176, 0, 80, 65, 0, 57, 192, 66, 176, 0, 16, 66
.byte 1, 128, 75, 192, 75, 0, 57, 0, 76, 208, 56, 144, 62, 208, 56, 16, 69, 128, 57, 192, 57, 176, 0, 144, 62, 128, 57, 128, 65, 176, 0, 16, 69
.byte 1, 64, 76, 128, 76, 192, 76, 192, 57, 208, 56, 80, 69, 208, 56, 144, 69, 128, 57, 192, 60, 176, 0, 80, 69, 128, 57, 192, 66, 176, 0, 144, 69
.byte 9, 128, 65, 128, 57, 192, 60, 192, 66, 208, 69, 80, 64, 16, 62, 16, 70
.byte 9, 0, 77, 64, 77, 128, 77, 192, 77, 80, 70, 144, 70, 208, 70, 144, 55
.byte 9, 0, 78, 64, 78, 128, 78, 192, 78, 16, 67, 80, 57, 144, 59, 208, 68
.byte 1, 0, 79, 64, 79, 128, 79, 192, 79, 144, 56, 16, 55, 80, 61, 208, 56, 144, 56, 16, 55, 80, 61, 209, 62
.byte 1, 192, 62, 0, 80, 64, 80, 128, 80, 16, 65, 144, 61, 16, 59, 144, 61, 129, 68, 8, 61, 9, 61, 176, 0, 64, 66, 144, 66, 129, 63, 72, 62, 73, 62, 176, 0, 64, 66, 128, 60, 48, 0
.byte 1, 192, 80, 0, 65, 0, 59, 0, 81, 80, 60, 144, 61, 208, 59, 144, 61, 65, 59, 8, 71, 9, 71, 176, 0, 64, 66, 208, 63, 65, 71, 136, 71, 137, 71, 176, 0, 64, 66, 0, 56, 48, 0
.byte 1, 64, 81, 128, 81, 192, 81, 64, 60, 16, 68, 144, 61, 144, 67, 144, 61, 193, 71, 200, 55, 201, 55, 176, 0, 64, 68, 128, 66, 48, 0, 1, 72, 72, 72, 73, 72, 176, 0, 64, 68, 128, 60, 176, 0
.byte 1, 192, 59, 0, 68, 128, 67, 0, 82, 80, 63, 144, 61, 208, 65, 144, 61, 129, 72, 200, 72, 201, 72, 176, 0, 64, 68, 192, 63, 48, 0, 1, 73, 72, 73, 73, 73, 176, 0, 64, 68, 0, 56, 176, 0
.byte 1, 64, 82, 128, 82, 192, 82, 64, 63, 208, 61, 144, 61, 16, 60, 144, 61, 129, 73, 200, 73, 201, 73, 176, 0, 0, 63, 144, 66, 1, 64, 8, 74, 9, 74, 176, 0, 0, 63, 128, 60, 48, 0
.byte 1, 192, 65, 192, 61, 0, 60, 0, 83, 80, 67, 144, 61, 80, 65, 144, 61, 65, 74, 136, 74, 137, 74, 176, 0, 0, 63, 208, 63, 193, 74, 8, 75, 9, 75, 176, 0, 0, 63, 0, 56, 48, 0
.byte 1, 64, 83, 128, 83, 192, 83, 64, 67, 16, 66, 144, 61, 144, 62, 144, 61, 65, 75, 136, 75, 137, 75, 176, 0, 128, 64, 128, 66, 48, 0, 193, 75, 8, 57, 9, 57, 176, 0, 128, 64, 128, 60, 176, 0
.byte 1, 64, 65, 0, 66, 128, 62, 0, 84, 16, 69, 144, 61, 80, 69, 144, 61, 1, 76, 72, 76, 73, 76, 176, 0, 128, 64, 192, 63, 48, 0, 129, 76, 200, 76, 201, 76, 176, 0, 128, 64, 0, 56, 176, 0
.byte 1, 64, 84, 128, 84, 192, 84, 0, 69, 144, 69, 144, 61, 208, 69, 144, 61, 193, 57, 8, 61, 9, 61, 176, 0, 128, 66, 72, 66, 176, 0, 129, 65, 72, 62, 73, 62, 176, 0, 128, 60, 72, 66, 112, 0
.byte 1, 64, 69, 128, 69, 192, 69, 0, 85, 80, 64, 144, 61, 16, 62, 144, 61, 129, 57, 8, 71, 9, 71, 176, 0, 192, 63, 72, 66, 176, 0, 193, 60, 136, 71, 137, 71, 176, 0, 0, 56, 72, 66, 112, 0
.byte 1, 64, 85, 128, 85, 192, 85, 64, 64, 16, 70, 144, 61, 80, 70, 144, 61, 193, 66, 200, 55, 201, 55, 176, 0, 128, 66, 72, 68, 48, 0, 1, 77, 72, 72, 73, 72, 176, 0, 128, 60, 72, 68, 176, 0
.byte 1, 0, 62, 64, 66, 0, 70, 64, 70, 144, 70, 144, 61, 208, 70, 144, 61, 65, 77, 200, 72, 201, 72, 176, 0, 192, 63, 72, 68, 48, 0, 129, 77, 72, 73, 73, 73, 176, 0, 0, 56, 72, 68, 176, 0
.byte 1, 128, 70, 192, 70, 64, 68, 0, 86, 144, 55, 144, 61, 16, 67, 144, 61, 193, 77, 200, 73, 201, 73, 176, 0, 128, 66, 8, 63, 176, 0, 1, 78, 8, 74, 9, 74, 176, 0, 128, 60, 8, 63, 112, 0
.byte 1, 64, 86, 128, 86, 192, 86, 128, 55, 80, 57, 144, 61, 144, 59, 144, 61, 65, 78, 136, 74, 137, 74, 176, 0, 192, 63, 8, 63, 176, 0, 129, 78, 8, 75, 9, 75, 176, 0, 0, 56, 8, 63, 112, 0
.byte 1, 0, 67, 64, 57, 128, 59, 0, 63, 208, 68, 144, 61, 144, 56, 144, 61, 193, 78, 136, 75, 137, 75, 176, 0, 128, 66, 136, 64, 48, 0, 1, 79, 8, 57, 9, 57, 176, 0, 128, 60, 136, 64, 176, 0
.byte 1, 192, 68, 128, 56, 128, 66, 128, 60, 16, 55, 144, 61, 80, 61, 144, 61, 65, 79, 72, 76, 73, 76, 176, 0, 192, 63, 136, 64, 48, 0, 129, 79, 200, 76, 201, 76, 176, 0, 0, 56, 136, 64, 176, 0
.byte 1, 0, 55, 128, 61, 64, 61, 192, 63, 208, 64, 80, 56, 80, 55, 208, 67, 208, 56, 208, 79, 208, 56, 208, 79
.byte 16, 128, 64, 0, 56, 192, 64, 64, 56, 128, 68, 24, 61, 192, 62, 24, 80, 128, 63, 88, 62, 64, 80, 152, 80
.byte 16, 64, 55, 192, 67, 192, 56, 192, 79, 64, 59, 24, 71, 192, 80, 24, 65, 64, 71, 152, 71, 0, 59, 24, 81
.byte 16, 128, 68, 192, 62, 0, 80, 128, 63, 192, 71, 216, 55, 64, 81, 152, 81, 0, 72, 88, 72, 192, 81, 88, 60
.byte 16, 64, 80, 128, 80, 64, 59, 192, 80, 128, 72, 216, 72, 192, 59, 24, 68, 0, 73, 88, 73, 128, 67, 24, 82
.byte 16, 0, 65, 64, 71, 0, 59, 0, 81, 128, 73, 216, 73, 64, 82, 152, 82, 0, 64, 24, 74, 192, 82, 88, 63
.byte 16, 192, 71, 64, 81, 128, 81, 0, 72, 64, 74, 152, 74, 192, 65, 216, 61, 192, 74, 24, 75, 0, 60, 24, 83
.byte 16, 192, 81, 64, 60, 128, 72, 192, 59, 64, 75, 152, 75, 64, 83, 152, 83, 192, 75, 24, 57, 192, 83, 88, 67
.byte 16, 0, 68, 0, 73, 128, 67, 0, 82, 0, 76, 88, 76, 64, 65, 24, 66, 128, 76, 216, 76, 128, 62, 24, 84
.byte 16, 128, 73, 64, 82, 128, 82, 0, 64, 192, 57, 24, 61, 64, 84, 144, 84, 128, 65, 88, 62, 192, 84, 16, 69
.byte 16, 192, 82, 64, 63, 64, 74, 192, 65, 128, 57, 24, 71, 64, 69, 144, 69, 192, 60, 152, 71, 192, 69, 16, 85
.byte 16, 192, 61, 192, 74, 0, 60, 0, 83, 192, 66, 216, 55, 64, 85, 144, 85, 0, 77, 88, 72, 192, 85, 80, 64
.byte 16, 64, 75, 64, 83, 128, 83, 192, 75, 64, 77, 216, 72, 0, 62, 80, 66, 128, 77, 88, 73, 0, 70, 80, 70
.byte 16, 192, 83, 64, 67, 0, 76, 64, 65, 192, 77, 216, 73, 128, 70, 208, 70, 0, 78, 24, 74, 64, 68, 16, 86
.byte 16, 0, 66, 128, 76, 128, 62, 0, 84, 64, 78, 152, 74, 64, 86, 144, 86, 128, 78, 24, 75, 192, 86, 144, 55
.byte 16, 192, 57, 0, 61, 64, 84, 128, 84, 192, 78, 152, 75, 0, 67, 80, 57, 0, 79, 24, 57, 128, 59, 16, 63
.byte 16, 128, 65, 64, 62, 192, 84, 0, 69, 64, 79, 88, 76, 192, 68, 144, 56, 128, 79, 216, 76, 128, 66, 144, 60
.byte 16, 128, 57, 0, 71, 64, 69, 128, 69, 16, 55, 144, 61, 80, 61, 208, 63
.byte 32, 0, 36, 64, 36, 128, 36, 192, 36, 80, 74, 208, 65, 208, 82, 80, 63
.byte 32, 0, 37, 64, 37, 128, 37, 192, 37, 144, 82, 16, 64, 144, 73, 80, 82
.byte 32, 0, 38, 64, 38, 128, 38, 192, 38, 144, 64, 16, 56, 208, 64, 80, 56
.byte 32, 0, 39, 64, 39, 128, 39, 192, 39, 80, 55, 208, 67, 208, 56, 208, 79
.byte 32, 0, 40, 64, 40, 128, 40, 192, 40, 144, 83, 208, 75, 80, 75, 80, 83
.byte 32, 0, 41, 64, 41, 128, 41, 192, 41, 16, 60, 16, 83, 208, 61, 208, 74
.byte 32, 0, 42, 64, 42, 128, 42, 192, 42, 144, 68, 208, 62, 16, 80, 144, 63
.byte 32, 0, 43, 64, 43, 128, 43, 192, 43, 80, 80, 144, 80, 80, 59, 208, 80
.byte 32, 0, 44, 64, 44, 128, 44, 192, 44, 144, 62, 16, 84, 16, 66, 144, 76
.byte 32, 0, 45, 64, 45, 128, 45, 192, 45, 16, 76, 80, 65, 208, 83, 80, 67
.byte 32, 0, 46, 64, 46, 128, 46, 192, 46, 16, 65, 80, 71, 16, 59, 16, 81
.byte 32, 0, 47, 64, 47, 128, 47, 192, 47, 208, 71, 80, 81, 144, 81, 16, 72
.byte 32, 0, 48, 64, 48, 128, 48, 192, 48, 208, 84, 16, 69, 144, 65, 80, 62
.byte 32, 0, 49, 64, 49, 128, 49, 192, 49, 80, 84, 144, 84, 208, 57, 16, 61
.byte 32, 0, 50, 64, 50, 128, 50, 192, 50, 208, 81, 80, 60, 144, 72, 208, 59
.byte 32, 0, 51, 64, 51, 128, 51, 192, 51, 16, 68, 16, 73, 144, 67, 16, 82
.byte 1, 192, 60, 255, 255, 255, 255, 255, 255, 16, 71, 208, 32, 208, 32, 208, 32, 80, 32, 208, 32, 208, 32, 208, 32
.byte 16, 0, 58, 64, 58, 128, 58, 192, 58, 208, 60, 144, 57, 80, 69, 144, 69
.byte 128
.p2align 5
96:
.quad 0, 0, 1688875630067706, 1688875630067706
.quad 0, 0, 1688849860263930, 1688849860263930
.quad 0, 0, 1688824090460148, 1688824090460148
.quad 0, 0, 1688849860263930, 1688849860263930
.quad 0, 0, 1688849860263930, 1688849860263930
.quad 0, 0, 1688849860263930, 1688849860263930
.quad 0, 0, 1688849860263930, 1688849860263930
.quad 0, 0, 1688849860263930, 1688849860263930
.quad 0, 0, 1688875630067706, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1688824090460148, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 1688875630067706, 1688875630067706, 1688875630067706
.quad 0, 1688849860263930, 1688849860263930, 1688849860263930
.quad 0, 1688824090460148, 1688824090460148, 1688824090460148
.quad 0, 1688849860263930, 1688849860263930, 1688849860263930
.quad 0, 1688849860263930, 1688849860263930, 1688849860263930
.quad 0, 1688849860263930, 1688849860263930, 1688849860263930
.quad 0, 1688849860263930, 1688849860263930, 1688849860263930
.quad 0, 1688849860263930, 1688849860263930, 1688849860263930
.quad 1688875630067706, 1688875630067706, 1688875630067706, 0
.quad 1688849860263930, 1688849860263930, 1688849860263930, 0
.quad 1688824090460148, 1970299067170804, 1970299067170804, 0
.quad 1688849860263930, 1688849860263929, 1688849860263929, 0
.quad 1688849860263930, 1688849860263930, 1688849860263930, 0
.quad 1688849860263930, 1688849860263930, 1688849860263930, 0
.quad 1688849860263930, 1688849860263930, 1688849860263930, 0
.quad 1688849860263930, 1688849860263930, 1688849860263930, 0
.quad 1688875630067706, 0, 0, 0
.quad 1688849860263930, 0, 0, 0
.quad 1688824090460148, 0, 0, 0
.quad 1688849860263930, 0, 0, 0
.quad 1688849860263930, 0, 0, 0
.quad 1688849860263930, 0, 0, 0
.quad 1688849860263930, 0, 0, 0
.quad 1688849860263930, 0, 0, 0
.quad 1407396358389755, 0, 1688875630067706, 0
.quad 1407374883553275, 0, 1688849860263930, 0
.quad 1407353408716790, 0, 1688824090460148, 0
.quad 1407374883553275, 0, 1688849860263930, 0
.quad 1407374883553275, 0, 1688849860263930, 0
.quad 1407374883553275, 0, 1688849860263930, 0
.quad 1407374883553275, 0, 1688849860263930, 0
.quad 1407374883553275, 0, 1688849860263930, 0
.quad 1407396358389755, 0, 1407396358389755, 0
.quad 1407374883553275, 0, 1407374883553275, 0
.quad 1407353408716790, 0, 1407353408716790, 0
.quad 1407374883553275, 0, 1407374883553275, 0
.quad 1407374883553275, 0, 1407374883553275, 0
.quad 1407374883553275, 0, 1407374883553275, 0
.quad 1407374883553275, 0, 1407374883553275, 0
.quad 1407374883553275, 0, 1407374883553275, 0
.quad 1407396358389755, 1688875630067706, 0, 0
.quad 1407374883553275, 1688849860263930, 0, 0
.quad 1407353408716790, 1688824090460148, 0, 0
.quad 1407374883553275, 1688849860263930, 0, 0
.quad 1407374883553275, 1688849860263930, 0, 0
.quad 1407374883553275, 1688849860263930, 0, 0
.quad 1407374883553275, 1688849860263930, 0, 0
.quad 1407374883553275, 1688849860263930, 0, 0
.quad 1688875630067706, 1688875630067706, 0, 0
.quad 1688849860263930, 1688849860263930, 0, 0
.quad 1688824090460148, 1688824090460148, 0, 0
.quad 1688849860263930, 1688849860263930, 0, 0
.quad 1688849860263930, 1688849860263930, 0, 0
.quad 1688849860263930, 1688849860263930, 0, 0
.quad 1688849860263930, 1688849860263930, 0, 0
.quad 1688849860263930, 1688849860263930, 0, 0
.quad 0, 1407396358389755, 0, 0
.quad 0, 1407374883553275, 0, 0
.quad 0, 1407353408716790, 0, 0
.quad 0, 1407374883553275, 0, 0
.quad 0, 1407374883553275, 0, 0
.quad 0, 1407374883553275, 0, 0
.quad 0, 1407374883553275, 0, 0
.quad 0, 1407374883553275, 0, 0
.quad 0, 0, 1688875630067706, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1970299067170804, 0
.quad 0, 0, 1688849860263929, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1688849860263930, 0
.quad 0, 0, 1688849860263930, 0"#,
    )
}
