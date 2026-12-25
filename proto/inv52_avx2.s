.intel_syntax noprefix
.text
.globl inv52
inv52:
mov rax, rsp
and rsp, -64
sub rsp, 1728
mov QWORD PTR [rsp+0], rax
mov QWORD PTR [rsp+56], rdi
mov QWORD PTR [rsp+8], rbx
mov QWORD PTR [rsp+16], rbp
mov QWORD PTR [rsp+24], r12
mov QWORD PTR [rsp+32], r13
mov QWORD PTR [rsp+40], r14
mov QWORD PTR [rsp+48], r15
vmovdqu YMMWORD PTR [rsp+1344], ymm6
vmovdqu YMMWORD PTR [rsp+1376], ymm7
vmovdqu YMMWORD PTR [rsp+1408], ymm8
vmovdqu YMMWORD PTR [rsp+1440], ymm9
vmovdqu YMMWORD PTR [rsp+1472], ymm10
vmovdqu YMMWORD PTR [rsp+1504], ymm11
vmovdqu YMMWORD PTR [rsp+1536], ymm12
vmovdqu YMMWORD PTR [rsp+1568], ymm13
vmovdqu YMMWORD PTR [rsp+1600], ymm14
vmovdqu YMMWORD PTR [rsp+1632], ymm15
mov rax, QWORD PTR [rdi+4048]
mov QWORD PTR [rsp+64], rax
mov QWORD PTR [rsp+72], 18
mov rax, 0x1ffffffff
mov QWORD PTR [rsp+312], rax
mov rax, 0x4000000000000000
vmovq xmm0, rax
vpbroadcastq ymm0, xmm0
vmovdqa YMMWORD PTR [rsp+320], ymm0
mov rax, 0x3fffffff00000000
vmovq xmm0, rax
vpbroadcastq ymm0, xmm0
vmovdqa YMMWORD PTR [rsp+352], ymm0
mov edx, 0x3fffffff
vmovq xmm0, rdx
vpbroadcastq ymm0, xmm0
vmovdqa YMMWORD PTR [rsp+384], ymm0
vmovq xmm0, rdx
vpbroadcastq ymm0, xmm0
vpxor xmm1, xmm1, xmm1
vinserti128 ymm0, ymm1, xmm0, 1
vmovdqa YMMWORD PTR [rsp+416], ymm0
mov rax, QWORD PTR [rdi+4048]
and rax, rdx
vmovq xmm0, rax
vpbroadcastq ymm0, xmm0
vpxor xmm1, xmm1, xmm1
vinserti128 ymm0, ymm1, xmm0, 1
vmovdqa YMMWORD PTR [rsp+448], ymm0
vmovdqa ymm12, YMMWORD PTR [rsp+384]
vmovq xmm0, QWORD PTR [rdi+880]
vpinsrq xmm0, xmm0, QWORD PTR [rdi+928], 1
vmovq xmm1, QWORD PTR [rdi+1504]
vpslldq xmm1, xmm1, 8
vinserti128 ymm6, ymm0, xmm1, 1
vmovq xmm0, QWORD PTR [rdi+888]
vpinsrq xmm0, xmm0, QWORD PTR [rdi+936], 1
vmovq xmm1, QWORD PTR [rdi+1512]
vpslldq xmm1, xmm1, 8
vinserti128 ymm7, ymm0, xmm1, 1
vmovq xmm0, QWORD PTR [rdi+896]
vpinsrq xmm0, xmm0, QWORD PTR [rdi+944], 1
vmovq xmm1, QWORD PTR [rdi+1520]
vpslldq xmm1, xmm1, 8
vinserti128 ymm8, ymm0, xmm1, 1
vmovq xmm0, QWORD PTR [rdi+904]
vpinsrq xmm0, xmm0, QWORD PTR [rdi+952], 1
vmovq xmm1, QWORD PTR [rdi+1528]
vpslldq xmm1, xmm1, 8
vinserti128 ymm9, ymm0, xmm1, 1
vmovq xmm0, QWORD PTR [rdi+912]
vpinsrq xmm0, xmm0, QWORD PTR [rdi+960], 1
vmovq xmm1, QWORD PTR [rdi+1536]
vpslldq xmm1, xmm1, 8
vinserti128 ymm10, ymm0, xmm1, 1
vmovq xmm0, QWORD PTR [rdi+920]
vpinsrq xmm0, xmm0, QWORD PTR [rdi+968], 1
vmovq xmm1, QWORD PTR [rdi+1544]
vpslldq xmm1, xmm1, 8
vinserti128 ymm11, ymm0, xmm1, 1
vpand ymm0, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+512], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+928], ymm1
vpsrlq ymm0, ymm6, 30
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+544], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+960], ymm1
vpsrlq ymm0, ymm6, 60
vpsllq ymm1, ymm7, 4
vpor ymm0, ymm0, ymm1
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+576], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+992], ymm1
vpsrlq ymm0, ymm7, 26
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+608], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1024], ymm1
vpsrlq ymm0, ymm7, 56
vpsllq ymm1, ymm8, 8
vpor ymm0, ymm0, ymm1
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+640], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1056], ymm1
vpsrlq ymm0, ymm8, 22
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+672], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1088], ymm1
vpsrlq ymm0, ymm8, 52
vpsllq ymm1, ymm9, 12
vpor ymm0, ymm0, ymm1
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+704], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1120], ymm1
vpsrlq ymm0, ymm9, 18
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+736], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1152], ymm1
vpsrlq ymm0, ymm9, 48
vpsllq ymm1, ymm10, 16
vpor ymm0, ymm0, ymm1
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+768], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1184], ymm1
vpsrlq ymm0, ymm10, 14
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+800], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1216], ymm1
vpsrlq ymm0, ymm10, 44
vpsllq ymm1, ymm11, 20
vpor ymm0, ymm0, ymm1
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+832], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1248], ymm1
vpsrlq ymm0, ymm11, 10
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+864], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1280], ymm1
vpsrlq ymm0, ymm11, 40
vpand ymm0, ymm0, ymm12
vmovdqa YMMWORD PTR [rsp+896], ymm0
vpermq ymm1, ymm0, 0
vmovdqa YMMWORD PTR [rsp+1312], ymm1
vmovdqa ymm12, YMMWORD PTR [rsp+384]
vpxor ymm0, ymm0, ymm0
vpxor ymm1, ymm1, ymm1
vpxor ymm3, ymm3, ymm3
mov eax, 0x40000000
vmovq xmm2, rax
vpbroadcastq ymm2, xmm2
mov rax, QWORD PTR [rdi+880]
mov rdx, QWORD PTR [rdi+928]
mov r12, rax
and r12d, 0x3ffffff
lea r13, [r12+r12*2]
xor r13, 2
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov QWORD PTR [rsp+120], r13
mov r14, r12
shl r14, 6
mov QWORD PTR [rsp+192], r14
mov r14, rdx
and r14d, 0x3ffffff
mov QWORD PTR [rsp+96], r14
shl r14, 7
bts r14, 60
mov QWORD PTR [rsp+200], r14
mov r14, rax
mov rcx, QWORD PTR [rdi+888]
shrd r14, rcx, 26
mov QWORD PTR [rsp+104], r14
mov r14, rdx
mov rcx, QWORD PTR [rdi+936]
shrd r14, rcx, 26
mov QWORD PTR [rsp+112], r14
mov r15, rax
and r15d, 0x1ffffff
mov r9, r15
shl r9, 6
mov r14, rdx
and r14d, 0x1ffffff
mov QWORD PTR [rsp+144], r14
shl r14, 7
bts r14, 60
mov r11, r14
xor esi, esi
xor r13d, r13d
mov r14d, 0x4000000
xor r10d, r10d
vpxor ymm4, ymm4, ymm4
vpxor ymm5, ymm5, ymm5
vmovdqa ymm10, YMMWORD PTR [rsp+704]
vpsllq ymm10, ymm10, 30
vpaddq ymm10, ymm10, YMMWORD PTR [rsp+672]
vpaddq ymm6, ymm10, YMMWORD PTR [rsp+320]
vmovdqa ymm10, YMMWORD PTR [rsp+736]
vpsllq ymm10, ymm10, 30
vpaddq ymm7, ymm10, YMMWORD PTR [rsp+352]
jmp 21f
.p2align 5
20:
mov rcx, r9
test rbx, 128
cmovz rcx, r10
mov r11, rbx
sar r11, 1
mov rsi, rbp
sar rsi, 63
lea r8, [rbp+1]
mov rdi, rbp
neg rdi
cmp rsi, rcx
cmovc r9, r11
cmovc r8, rdi
xor rcx, rsi
sub r11, rcx
lea r13, [r12+r12*2]
xor r13, 2
mov rbx, r9
test r11, 128
cmovz rbx, r10
mov rbp, r11
sar rbp, 1
mov rcx, r8
sar rcx, 63
lea rsi, [r8+1]
mov rdi, r8
neg rdi
cmp rcx, rbx
cmovc r9, rbp
cmovc rsi, rdi
xor rbx, rcx
sub rbp, rbx
vmovdqa ymm8, YMMWORD PTR [rsp+512]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpaddq ymm6, ymm10, YMMWORD PTR [rsp+320]
vpmuludq ymm4, ymm6, YMMWORD PTR [rsp+448]
vpand ymm4, ymm4, YMMWORD PTR [rsp+416]
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+928]
vpaddq ymm6, ymm6, ymm13
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov r11, r9
test rbp, 128
cmovz r11, r10
mov r8, rbp
sar r8, 1
mov rbx, rsi
sar rbx, 63
lea rcx, [rsi+1]
mov rdi, rsi
neg rdi
cmp rbx, r11
cmovc r9, r8
cmovc rcx, rdi
xor r11, rbx
sub r8, r11
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov rbp, r9
test r8, 128
cmovz rbp, r10
mov rsi, r8
sar rsi, 1
mov r11, rcx
sar r11, 63
lea rbx, [rcx+1]
mov rdi, rcx
neg rdi
cmp r11, rbp
cmovc r9, rsi
cmovc rbx, rdi
xor rbp, r11
sub rsi, rbp
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov r8, r9
test rsi, 128
cmovz r8, r10
mov rcx, rsi
sar rcx, 1
mov rbp, rbx
sar rbp, 63
lea r11, [rbx+1]
mov rdi, rbx
neg rdi
cmp rbp, r8
cmovc r9, rcx
cmovc r11, rdi
xor r8, rbp
sub rcx, r8
vmovdqa ymm8, YMMWORD PTR [rsp+544]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+960]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpmuludq ymm5, ymm6, YMMWORD PTR [rsp+448]
vpand ymm5, ymm5, YMMWORD PTR [rsp+416]
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+928]
vpaddq ymm6, ymm6, ymm13
mov QWORD PTR [rsp+120], r13
mov rsi, r9
test rcx, 128
cmovz rsi, r10
mov rbx, rcx
sar rbx, 1
mov r8, r11
sar r8, 63
lea rbp, [r11+1]
mov rdi, r11
neg rdi
cmp r8, rsi
cmovc r9, rbx
cmovc rbp, rdi
xor rsi, r8
sub rbx, rsi
mov rcx, r9
test rbx, 128
cmovz rcx, r10
mov r11, rbx
sar r11, 1
mov rsi, rbp
sar rsi, 63
lea r8, [rbp+1]
mov rdi, rbp
neg rdi
cmp rsi, rcx
cmovc r9, r11
cmovc r8, rdi
xor rcx, rsi
sub r11, rcx
mov rbx, r9
test r11, 128
cmovz rbx, r10
mov rbp, r11
sar rbp, 1
mov rcx, r8
sar rcx, 63
lea rsi, [r8+1]
mov rdi, r8
neg rdi
cmp rcx, rbx
cmovc r9, rbp
cmovc rsi, rdi
xor rbx, rcx
sub rbp, rbx
vmovdqa ymm8, YMMWORD PTR [rsp+576]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+992]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+960]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+512], ymm11
mov r11, r9
test rbp, 128
cmovz r11, r10
mov r8, rbp
sar r8, 1
mov rbx, rsi
sar rbx, 63
lea rcx, [rsi+1]
mov rdi, rsi
neg rdi
cmp rbx, r11
cmovc r9, r8
cmovc rcx, rdi
xor r11, rbx
sub r8, r11
mov rbp, r9
test r8, 128
cmovz rbp, r10
mov rsi, r8
sar rsi, 1
mov r11, rcx
sar r11, 63
lea rbx, [rcx+1]
mov rdi, rcx
neg rdi
cmp r11, rbp
cmovc r9, rsi
cmovc rbx, rdi
xor rbp, r11
sub rsi, rbp
mov r8, r9
test rsi, 128
cmovz r8, r10
mov rcx, rsi
sar rcx, 1
mov rbp, rbx
sar rbp, 63
lea r11, [rbx+1]
mov rdi, rbx
neg rdi
cmp rbp, r8
cmovc r9, rcx
cmovc r11, rdi
xor r8, rbp
sub rcx, r8
vmovdqa ymm8, YMMWORD PTR [rsp+608]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1024]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+992]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+544], ymm11
mov rsi, r9
test rcx, 128
cmovz rsi, r10
mov rbx, rcx
sar rbx, 1
mov r8, r11
sar r8, 63
lea rbp, [r11+1]
mov rdi, r11
neg rdi
cmp r8, rsi
cmovc r9, rbx
cmovc rbp, rdi
xor rsi, r8
sub rbx, rsi
mov rcx, r9
test rbx, 128
cmovz rcx, r10
mov r11, rbx
sar r11, 1
mov rsi, rbp
sar rsi, 63
lea r8, [rbp+1]
mov rdi, rbp
neg rdi
cmp rsi, rcx
cmovc r9, r11
cmovc r8, rdi
xor rcx, rsi
sub r11, rcx
mov rbx, r9
test r11, 128
cmovz rbx, r10
mov rbp, r11
sar rbp, 1
mov rcx, r8
sar rcx, 63
lea rsi, [r8+1]
mov rdi, r8
neg rdi
cmp rcx, rbx
cmovc r9, rbp
cmovc rsi, rdi
xor rbx, rcx
sub rbp, rbx
vmovdqa ymm8, YMMWORD PTR [rsp+640]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1056]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1024]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+576], ymm11
mov r11, r9
test rbp, 128
cmovz r11, r10
mov r8, rbp
sar r8, 1
mov rbx, rsi
sar rbx, 63
lea rcx, [rsi+1]
mov rdi, rsi
neg rdi
cmp rbx, r11
cmovc r9, r8
cmovc rcx, rdi
xor r11, rbx
sub r8, r11
mov rbp, r9
test r8, 128
cmovz rbp, r10
mov rsi, r8
sar rsi, 1
mov r11, rcx
sar r11, 63
lea rbx, [rcx+1]
mov rdi, rcx
neg rdi
cmp r11, rbp
cmovc r9, rsi
cmovc rbx, rdi
xor rbp, r11
sub rsi, rbp
mov r8, r9
test rsi, 128
cmovz r8, r10
mov rcx, rsi
sar rcx, 1
mov rbp, rbx
sar rbp, 63
lea r11, [rbx+1]
mov rdi, rbx
neg rdi
cmp rbp, r8
cmovc r9, rcx
cmovc r11, rdi
xor r8, rbp
sub rcx, r8
vmovdqa ymm8, YMMWORD PTR [rsp+672]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1088]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1056]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+608], ymm11
mov rsi, r9
test rcx, 128
cmovz rsi, r10
mov rbx, rcx
sar rbx, 1
mov r8, r11
sar r8, 63
lea rbp, [r11+1]
mov rdi, r11
neg rdi
cmp r8, rsi
cmovc r9, rbx
cmovc rbp, rdi
xor rsi, r8
sub rbx, rsi
mov r14, QWORD PTR [rsp+544]
shl r14, 30
or r14, QWORD PTR [rsp+512]
mov rax, QWORD PTR [rsp+576]
mov rdx, rax
shl rdx, 60
or r14, rdx
mov rcx, r9
test rbx, 128
cmovz rcx, r10
mov r11, rbx
sar r11, 1
mov rsi, rbp
sar rsi, 63
lea r8, [rbp+1]
mov rdi, rbp
neg rdi
cmp rsi, rcx
cmovc r9, r11
cmovc r8, rdi
xor rcx, rsi
sub r11, rcx
shr rax, 4
mov rdx, QWORD PTR [rsp+608]
shl rdx, 26
or rax, rdx
shrd r14, rax, 26
mov QWORD PTR [rsp+104], r14
vmovdqa ymm8, YMMWORD PTR [rsp+704]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1120]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1088]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+640], ymm11
mov rbx, r9
test r11, 128
cmovz rbx, r10
mov rbp, r11
sar rbp, 1
mov rcx, r8
sar rcx, 63
lea rsi, [r8+1]
mov rdi, r8
neg rdi
cmp rcx, rbx
cmovc r9, rbp
cmovc rsi, rdi
xor rbx, rcx
sub rbp, rbx
mov r14, QWORD PTR [rsp+552]
shl r14, 30
or r14, QWORD PTR [rsp+520]
mov rax, QWORD PTR [rsp+584]
mov rdx, rax
shl rdx, 60
or r14, rdx
mov r11, r9
test rbp, 128
cmovz r11, r10
mov r8, rbp
sar r8, 1
mov rbx, rsi
sar rbx, 63
lea rcx, [rsi+1]
mov rdi, rsi
neg rdi
cmp rbx, r11
cmovc r9, r8
cmovc rcx, rdi
xor r11, rbx
sub r8, r11
shr rax, 4
mov rdx, QWORD PTR [rsp+616]
shl rdx, 26
or rax, rdx
shrd r14, rax, 26
mov QWORD PTR [rsp+112], r14
mov rbp, r9
test r8, 128
cmovz rbp, r10
mov rsi, r8
sar rsi, 1
mov r11, rcx
sar r11, 63
lea rbx, [rcx+1]
mov rdi, rcx
neg rdi
cmp r11, rbp
cmovc r9, rsi
cmovc rbx, rdi
xor rbp, r11
sub rsi, rbp
mov r14, QWORD PTR [rsp+96]
imul r14, r13
imul r14, QWORD PTR [rsp+104]
mov r8, r9
test rsi, 128
cmovz r8, r10
mov rcx, rsi
sar rcx, 1
mov rbp, rbx
sar rbp, 63
lea r11, [rbx+1]
mov rdi, rbx
neg rdi
cmp rbp, r8
cmovc r9, rcx
cmovc r11, rdi
xor r8, rbp
sub rcx, r8
mov r12, QWORD PTR [rsp+112]
sub r12, r14
and r12d, 0x1ffffff
vmovdqa ymm8, YMMWORD PTR [rsp+736]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1152]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1120]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+672], ymm11
mov rsi, r9
test rcx, 128
cmovz rsi, r10
mov rbx, rcx
sar rbx, 1
mov r8, r11
sar r8, 63
lea rbp, [r11+1]
mov rdi, r11
neg rdi
cmp r8, rsi
cmovc r9, rbx
cmovc rbp, rdi
xor rsi, r8
sub rbx, rsi
shl r12, 6
mov QWORD PTR [rsp+128], r12
add r12, r12
mov QWORD PTR [rsp+136], r12
mov rcx, r9
test rbx, 128
cmovz rcx, r10
mov r11, rbx
sar r11, 1
mov rsi, rbp
sar rsi, 63
lea r8, [rbp+1]
mov rdi, rbp
neg rdi
cmp rsi, rcx
cmovc r9, r11
cmovc r8, rdi
xor rcx, rsi
sub r11, rcx
mov rbx, r9
test r11, 128
cmovz rbx, r10
mov rbp, r11
sar rbp, 1
mov rcx, r8
sar rcx, 63
lea rsi, [r8+1]
mov rdi, r8
neg rdi
cmp rcx, rbx
cmovc r9, rbp
cmovc rsi, rdi
xor rbx, rcx
sub rbp, rbx
mov r12, 0x100000000
lea r13, [r9+r12]
sar r13, 33
lea r14, [rbp+r12*2]
sar r14, 34
mov QWORD PTR [rsp+192], r9
mov QWORD PTR [rsp+200], rbp
mov r15, r13
imul r15, QWORD PTR [rsp+128]
add r15, r9
and r15d, 0x7fffffc0
mov r12, r14
imul r12, QWORD PTR [rsp+136]
add r12, rbp
and r12d, 0xffffff80
mov r9, r15
mov r11, r12
bts r11, 60
shr r15, 6
shr r12, 7
mov QWORD PTR [rsp+144], r12
21:
mov r8, r9
test r11, 128
cmovz r8, r10
mov rbx, r11
sar rbx, 1
mov rcx, rsi
sar rcx, 63
lea rdi, [rsi+1]
mov rbp, rsi
neg rbp
cmp rcx, r8
cmovc r9, rbx
cmovc rdi, rbp
xor r8, rcx
sub rbx, r8
vmovdqa ymm8, YMMWORD PTR [rsp+768]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1184]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1152]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+704], ymm11
mov QWORD PTR [rsp+176], r13
mov r11, r9
test rbx, 128
cmovz r11, r10
mov rsi, rbx
sar rsi, 1
mov r8, rdi
sar r8, 63
lea rcx, [rdi+1]
mov rbp, rdi
neg rbp
cmp r8, r11
cmovc r9, rsi
cmovc rcx, rbp
xor r11, r8
sub rsi, r11
mov QWORD PTR [rsp+184], r14
mov rbx, r9
test rsi, 128
cmovz rbx, r10
mov rdi, rsi
sar rdi, 1
mov r11, rcx
sar r11, 63
lea r8, [rcx+1]
mov rbp, rcx
neg rbp
cmp r11, rbx
cmovc r9, rdi
cmovc r8, rbp
xor rbx, r11
sub rdi, rbx
imul r13, QWORD PTR [rsp+96]
mov r12, QWORD PTR [rsp+192]
and r12, -64
shl r12, 20
sub r12, r13
mov rsi, r9
test rdi, 128
cmovz rsi, r10
mov rcx, rdi
sar rcx, 1
mov rbx, r8
sar rbx, 63
lea r11, [r8+1]
mov rbp, r8
neg rbp
cmp rbx, rsi
cmovc r9, rcx
cmovc r11, rbp
xor rsi, rbx
sub rcx, rsi
imul r12, QWORD PTR [rsp+120]
movsxd r12, r12d
mov QWORD PTR [rsp+160], r12
mov rdi, r9
test rcx, 128
cmovz rdi, r10
mov r8, rcx
sar r8, 1
mov rsi, r11
sar rsi, 63
lea rbx, [r11+1]
mov rbp, r11
neg rbp
cmp rsi, rdi
cmovc r9, r8
cmovc rbx, rbp
xor rdi, rsi
sub r8, rdi
vmovdqa ymm8, YMMWORD PTR [rsp+800]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1216]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1184]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+736], ymm11
imul r14, QWORD PTR [rsp+96]
mov r12, QWORD PTR [rsp+200]
and r12, -128
shl r12, 19
sub r12, r14
mov rcx, r9
test r8, 128
cmovz rcx, r10
mov r11, r8
sar r11, 1
mov rdi, rbx
sar rdi, 63
lea rsi, [rbx+1]
mov rbp, rbx
neg rbp
cmp rdi, rcx
cmovc r9, r11
cmovc rsi, rbp
xor rcx, rdi
sub r11, rcx
imul r12, QWORD PTR [rsp+120]
movsxd r12, r12d
mov QWORD PTR [rsp+168], r12
mov r8, r9
test r11, 128
cmovz r8, r10
mov rbx, r11
sar rbx, 1
mov rcx, rsi
sar rcx, 63
lea rdi, [rsi+1]
mov rbp, rsi
neg rbp
cmp rcx, r8
cmovc r9, rbx
cmovc rdi, rbp
xor r8, rcx
sub rbx, r8
vmovq xmm14, QWORD PTR [rsp+160]
vpinsrq xmm14, xmm14, QWORD PTR [rsp+176], 1
vmovdqa XMMWORD PTR [rsp+1664], xmm14
vpshufd xmm14, xmm14, 0x4e
vmovdqa XMMWORD PTR [rsp+1696], xmm14
mov r11, r9
test rbx, 128
cmovz r11, r10
mov rsi, rbx
sar rsi, 1
mov r8, rdi
sar r8, 63
lea rcx, [rdi+1]
mov rbp, rdi
neg rbp
cmp r8, r11
cmovc r9, rsi
cmovc rcx, rbp
xor r11, r8
sub rsi, r11
vmovq xmm15, QWORD PTR [rsp+168]
vpinsrq xmm15, xmm15, QWORD PTR [rsp+184], 1
vmovdqa XMMWORD PTR [rsp+1680], xmm15
vpshufd xmm15, xmm15, 0x4e
vmovdqa XMMWORD PTR [rsp+1712], xmm15
mov rbx, r9
test rsi, 128
cmovz rbx, r10
mov rdi, rsi
sar rdi, 1
mov r11, rcx
sar r11, 63
lea r8, [rcx+1]
mov rbp, rcx
neg rbp
cmp r11, rbx
cmovc r9, rdi
cmovc r8, rbp
xor rbx, r11
sub rdi, rbx
vmovdqa ymm8, YMMWORD PTR [rsp+832]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1248]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1216]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+768], ymm11
lea r13, [r15+r15*2]
xor r13, 2
mov rsi, r9
test rdi, 128
cmovz rsi, r10
mov rcx, rdi
sar rcx, 1
mov rbx, r8
sar rbx, 63
lea r11, [r8+1]
mov rbp, r8
neg rbp
cmp rbx, rsi
cmovc r9, rcx
cmovc r11, rbp
xor rsi, rbx
sub rcx, rsi
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov rdi, r9
test rcx, 128
cmovz rdi, r10
mov r8, rcx
sar r8, 1
mov rsi, r11
sar rsi, 63
lea rbx, [r11+1]
mov rbp, r11
neg rbp
cmp rsi, rdi
cmovc r9, r8
cmovc rbx, rbp
xor rdi, rsi
sub r8, rdi
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov rcx, r9
test r8, 128
cmovz rcx, r10
mov r11, r8
sar r11, 1
mov rdi, rbx
sar rdi, 63
lea rsi, [rbx+1]
mov rbp, rbx
neg rbp
cmp rdi, rcx
cmovc r9, r11
cmovc rsi, rbp
xor rcx, rdi
sub r11, rcx
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov r8, r9
test r11, 128
cmovz r8, r10
mov rbx, r11
sar rbx, 1
mov rcx, rsi
sar rcx, 63
lea rdi, [rsi+1]
mov rbp, rsi
neg rbp
cmp rcx, r8
cmovc r9, rbx
cmovc rdi, rbp
xor r8, rcx
sub rbx, r8
vmovdqa ymm8, YMMWORD PTR [rsp+864]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1280]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1248]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+800], ymm11
mov QWORD PTR [rsp+152], r13
mov r11, r9
test rbx, 128
cmovz r11, r10
mov rsi, rbx
sar rsi, 1
mov r8, rdi
sar r8, 63
lea rcx, [rdi+1]
mov rbp, rdi
neg rbp
cmp r8, r11
cmovc r9, rsi
cmovc rcx, rbp
xor r11, r8
sub rsi, r11
mov r12, QWORD PTR [rsp+192]
sar r12, 6
mov r14, QWORD PTR [rsp+176]
shl r14, 27
sub r12, r14
mov rbx, r9
test rsi, 128
cmovz rbx, r10
mov rdi, rsi
sar rdi, 1
mov r11, rcx
sar r11, 63
lea r8, [rcx+1]
mov rbp, rcx
neg rbp
cmp r11, rbx
cmovc r9, rdi
cmovc r8, rbp
xor rbx, r11
sub rdi, rbx
mov r14, QWORD PTR [rsp+160]
imul r14, QWORD PTR [rsp+104]
add r12, r14
mov r14, QWORD PTR [rsp+176]
imul r14, QWORD PTR [rsp+112]
add r12, r14
sar r12, 25
mov rsi, r9
test rdi, 128
cmovz rsi, r10
mov rcx, rdi
sar rcx, 1
mov rbx, r8
sar rbx, 63
lea r11, [r8+1]
mov rbp, r8
neg rbp
cmp rbx, rsi
cmovc r9, rcx
cmovc r11, rbp
xor rsi, rbx
sub rcx, rsi
imul r12, r13
mov r14, r12
shl r14, 25
inc r14
mov QWORD PTR [rsp+288], r14
mov r14, QWORD PTR [rsp+144]
imul r14, r12
mov rdi, r9
test rcx, 128
cmovz rdi, r10
mov r8, rcx
sar r8, 1
mov rsi, r11
sar rsi, 63
lea rbx, [r11+1]
mov rbp, r11
neg rbp
cmp rsi, rdi
cmovc r9, r8
cmovc rbx, rbp
xor rdi, rsi
sub r8, rdi
vmovdqa ymm8, YMMWORD PTR [rsp+896]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1312]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1280]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+832], ymm11
mov r15, QWORD PTR [rsp+200]
sar r15, 7
mov rax, QWORD PTR [rsp+184]
shl rax, 27
sub r15, rax
mov rcx, r9
test r8, 128
cmovz rcx, r10
mov r11, r8
sar r11, 1
mov rdi, rbx
sar rdi, 63
lea rsi, [rbx+1]
mov rbp, rbx
neg rbp
cmp rdi, rcx
cmovc r9, r11
cmovc rsi, rbp
xor rcx, rdi
sub r11, rcx
mov rax, QWORD PTR [rsp+168]
imul rax, QWORD PTR [rsp+104]
add r15, rax
mov rax, QWORD PTR [rsp+184]
imul rax, QWORD PTR [rsp+112]
add r15, rax
sar r15, 25
mov r8, r9
test r11, 128
cmovz r8, r10
mov rbx, r11
sar rbx, 1
mov rcx, rsi
sar rcx, 63
lea rdi, [rsi+1]
mov rbp, rsi
neg rbp
cmp rcx, r8
cmovc r9, rbx
cmovc rdi, rbp
xor r8, rcx
sub rbx, r8
sub r15, r14
shl r15, 6
mov QWORD PTR [rsp+296], r15
add r15, r15
mov QWORD PTR [rsp+304], r15
mov r11, r9
test rbx, 128
cmovz r11, r10
mov rsi, rbx
sar rsi, 1
mov r8, rdi
sar r8, 63
lea rcx, [rdi+1]
mov rbp, rdi
neg rbp
cmp r8, r11
cmovc r9, rsi
cmovc rcx, rbp
xor r11, r8
sub rsi, r11
mov rbx, r9
test rsi, 128
cmovz rbx, r10
mov rdi, rsi
sar rdi, 1
mov r11, rcx
sar r11, 63
lea r8, [rcx+1]
mov rbp, rcx
neg rbp
cmp r11, rbx
cmovc r9, rdi
cmovc r8, rbp
xor rbx, r11
sub rdi, rbx
vpxor ymm10, ymm10, ymm10
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1312]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+864], ymm11
vpsrlq ymm11, ymm6, 30
vmovdqa YMMWORD PTR [rsp+896], ymm11
mov rsi, r9
test rdi, 128
cmovz rsi, r10
mov rcx, rdi
sar rcx, 1
mov rbx, r8
sar rbx, 63
lea r11, [r8+1]
mov rbp, r8
neg rbp
cmp rbx, rsi
cmovc r9, rcx
cmovc r11, rbp
xor rsi, rbx
sub rcx, rsi
mov rdi, r9
test rcx, 128
cmovz rdi, r10
mov r8, rcx
sar r8, 1
mov rsi, r11
sar rsi, 63
lea rbx, [r11+1]
mov rbp, r11
neg rbp
cmp rsi, rdi
cmovc r9, r8
cmovc rbx, rbp
xor rdi, rsi
sub r8, rdi
mov rcx, r9
test r8, 128
cmovz rcx, r10
mov r11, r8
sar r11, 1
mov rdi, rbx
sar rdi, 63
lea rsi, [rbx+1]
mov rbp, rbx
neg rbp
cmp rdi, rcx
cmovc r9, r11
cmovc rsi, rbp
xor rcx, rdi
sub r11, rcx
mov r8, r9
test r11, 128
cmovz r8, r10
mov rbx, r11
sar rbx, 1
mov rcx, rsi
sar rcx, 63
lea rdi, [rsi+1]
mov rbp, rsi
neg rbp
cmp rcx, r8
cmovc r9, rbx
cmovc rdi, rbp
xor r8, rcx
sub rbx, r8
mov rbp, rdi
mov r12, 0x200000000
lea r13, [r9+r12]
sar r13, 34
lea r14, [rbx+r12*2]
sar r14, 35
mov r15, r9
mov rax, rbx
and r9, -64
imul r9, QWORD PTR [rsp+288]
mov rdx, r13
imul rdx, QWORD PTR [rsp+296]
add r9, rdx
mov r9d, r9d
mov rbx, rax
and rbx, -128
imul rbx, QWORD PTR [rsp+288]
mov rdx, r14
imul rdx, QWORD PTR [rsp+304]
add rbx, rdx
and rbx, QWORD PTR [rsp+312]
bts rbx, 60
mov r12, r9
shr r12, 6
mov rdx, rbx
shr rdx, 7
and edx, 0x3ffffff
mov QWORD PTR [rsp+96], rdx
mov rcx, r13
imul rcx, QWORD PTR [rsp+144]
and r15, -64
shl r15, 19
sub r15, rcx
imul r15, QWORD PTR [rsp+152]
movsxd r15, r15d
mov rcx, r14
imul rcx, QWORD PTR [rsp+144]
and rax, -128
shl rax, 18
sub rax, rcx
imul rax, QWORD PTR [rsp+152]
movsxd rax, eax
vmovq xmm14, r15
vpinsrq xmm14, xmm14, rax, 1
vmovq xmm15, r13
vpinsrq xmm15, xmm15, r14, 1
vpmuldq xmm10, xmm14, XMMWORD PTR [rsp+1664]
vpmuldq xmm11, xmm15, XMMWORD PTR [rsp+1680]
vpaddq xmm10, xmm10, xmm11
vpmuldq xmm13, xmm14, XMMWORD PTR [rsp+1696]
vpmuldq xmm11, xmm15, XMMWORD PTR [rsp+1712]
vpaddq xmm13, xmm13, xmm11
vinserti128 ymm10, ymm10, xmm10, 1
vinserti128 ymm13, ymm13, xmm13, 1
vpsllq ymm0, ymm10, 9
vpand ymm0, ymm0, ymm12
vpsrlq ymm2, ymm10, 21
vpsllq ymm1, ymm13, 9
vpand ymm1, ymm1, ymm12
vpsrlq ymm3, ymm13, 21
sub QWORD PTR [rsp+72], 1
jne 20b
vmovdqa ymm8, YMMWORD PTR [rsp+512]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpaddq ymm6, ymm10, YMMWORD PTR [rsp+320]
vpmuludq ymm4, ymm6, YMMWORD PTR [rsp+448]
vpand ymm4, ymm4, YMMWORD PTR [rsp+416]
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+928]
vpaddq ymm6, ymm6, ymm13
vmovdqa ymm8, YMMWORD PTR [rsp+544]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+960]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpmuludq ymm5, ymm6, YMMWORD PTR [rsp+448]
vpand ymm5, ymm5, YMMWORD PTR [rsp+416]
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+928]
vpaddq ymm6, ymm6, ymm13
vmovdqa ymm8, YMMWORD PTR [rsp+576]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+992]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+960]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+512], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+608]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1024]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+992]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+544], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+640]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1056]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1024]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+576], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+672]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1088]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1056]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+608], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+704]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1120]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1088]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+640], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+736]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1152]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1120]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+672], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+768]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1184]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1152]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+704], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+800]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1216]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1184]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+736], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+832]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1248]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1216]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+768], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+864]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1280]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1248]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+800], ymm11
vmovdqa ymm8, YMMWORD PTR [rsp+896]
vpshufd ymm9, ymm8, 0x4e
vpmuldq ymm10, ymm8, ymm0
vpmuldq ymm11, ymm9, ymm1
vpaddq ymm10, ymm10, ymm11
vpmuldq ymm13, ymm4, YMMWORD PTR [rsp+1312]
vpaddq ymm10, ymm10, ymm13
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1280]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpmuldq ymm7, ymm8, ymm2
vpmuldq ymm11, ymm9, ymm3
vpaddq ymm7, ymm7, ymm11
vpaddq ymm7, ymm7, YMMWORD PTR [rsp+352]
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+832], ymm11
vpxor ymm10, ymm10, ymm10
vpmuldq ymm13, ymm5, YMMWORD PTR [rsp+1312]
vpaddq ymm10, ymm10, ymm13
vpaddq ymm10, ymm10, ymm7
vpsrlq ymm6, ymm6, 30
vpaddq ymm6, ymm6, ymm10
vpand ymm11, ymm6, ymm12
vmovdqa YMMWORD PTR [rsp+864], ymm11
vpsrlq ymm11, ymm6, 30
vmovdqa YMMWORD PTR [rsp+896], ymm11
xor r8d, r8d
xor r9d, r9d
xor r10d, r10d
xor r11d, r11d
xor r12d, r12d
xor r13d, r13d
xor r14d, r14d
mov rax, QWORD PTR [rsp+528]
or r8, rax
mov rax, QWORD PTR [rsp+560]
shl rax, 30
or r8, rax
mov rax, QWORD PTR [rsp+592]
shl rax, 60
or r8, rax
mov rax, QWORD PTR [rsp+592]
shr rax, 4
or r9, rax
mov rax, QWORD PTR [rsp+624]
shl rax, 26
or r9, rax
mov rax, QWORD PTR [rsp+656]
shl rax, 56
or r9, rax
mov rax, QWORD PTR [rsp+656]
shr rax, 8
or r10, rax
mov rax, QWORD PTR [rsp+688]
shl rax, 22
or r10, rax
mov rax, QWORD PTR [rsp+720]
shl rax, 52
or r10, rax
mov rax, QWORD PTR [rsp+720]
shr rax, 12
or r11, rax
mov rax, QWORD PTR [rsp+752]
shl rax, 18
or r11, rax
mov rax, QWORD PTR [rsp+784]
shl rax, 48
or r11, rax
mov rax, QWORD PTR [rsp+784]
shr rax, 16
or r12, rax
mov rax, QWORD PTR [rsp+816]
shl rax, 14
or r12, rax
mov rax, QWORD PTR [rsp+848]
shl rax, 44
or r12, rax
mov rax, QWORD PTR [rsp+848]
shr rax, 20
or r13, rax
mov rax, QWORD PTR [rsp+880]
shl rax, 10
or r13, rax
movsxd rax, DWORD PTR [rsp+912]
shl rax, 40
or r13, rax
movsxd rax, DWORD PTR [rsp+912]
sar rax, 24
or r14, rax
mov rdi, QWORD PTR [rsp+56]
mov rcx, QWORD PTR [rsp+512]
shr ecx, 1
and ecx, 1
mov rdx, rcx
neg rdx
xor r8, rdx
xor r9, rdx
xor r10, rdx
xor r11, rdx
xor r12, rdx
xor r13, rdx
xor r14, rdx
add r8, rcx
adc r9, 0
adc r10, 0
adc r11, 0
adc r12, 0
adc r13, 0
adc r14, 0
mov rax, QWORD PTR [rdi+880]
shl rax, 5
mov rbx, QWORD PTR [rdi+888]
mov r15, QWORD PTR [rdi+880]
shld rbx, r15, 5
mov rcx, QWORD PTR [rdi+896]
mov r15, QWORD PTR [rdi+888]
shld rcx, r15, 5
mov rdx, QWORD PTR [rdi+904]
mov r15, QWORD PTR [rdi+896]
shld rdx, r15, 5
mov rsi, QWORD PTR [rdi+912]
mov r15, QWORD PTR [rdi+904]
shld rsi, r15, 5
mov rbp, QWORD PTR [rdi+920]
mov r15, QWORD PTR [rdi+912]
shld rbp, r15, 5
mov r15, QWORD PTR [rdi+920]
shr r15, 59
add r8, rax
adc r9, rbx
adc r10, rcx
adc r11, rdx
adc r12, rsi
adc r13, rbp
adc r14, r15
xor r15d, r15d
mov rsi, r8
imul rsi, QWORD PTR [rdi+4048]
xor ebx, ebx
mov rax, QWORD PTR [rdi+880]
mul rsi
add rax, rbx
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+888]
mul rsi
add rax, rbx
adc rdx, 0
add r9, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+896]
mul rsi
add rax, rbx
adc rdx, 0
add r10, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+904]
mul rsi
add rax, rbx
adc rdx, 0
add r11, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+912]
mul rsi
add rax, rbx
adc rdx, 0
add r12, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+920]
mul rsi
add rax, rbx
adc rdx, 0
add r13, rax
adc rdx, 0
mov rbx, rdx
add r14, rbx
adc r15, 0
mov rsi, r9
imul rsi, QWORD PTR [rdi+4048]
shl rsi, 53
shr rsi, 53
xor ebx, ebx
mov rax, QWORD PTR [rdi+880]
mul rsi
add rax, rbx
adc rdx, 0
add r9, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+888]
mul rsi
add rax, rbx
adc rdx, 0
add r10, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+896]
mul rsi
add rax, rbx
adc rdx, 0
add r11, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+904]
mul rsi
add rax, rbx
adc rdx, 0
add r12, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+912]
mul rsi
add rax, rbx
adc rdx, 0
add r13, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rdi+920]
mul rsi
add rax, rbx
adc rdx, 0
add r14, rax
adc rdx, 0
mov rbx, rdx
add r15, rbx
shrd r9, r10, 11
shrd r10, r11, 11
shrd r11, r12, 11
shrd r12, r13, 11
shrd r13, r14, 11
shrd r14, r15, 11
shr r15, 11
mov rax, r9
sub rax, QWORD PTR [rdi+880]
mov rbx, r10
sbb rbx, QWORD PTR [rdi+888]
mov rcx, r11
sbb rcx, QWORD PTR [rdi+896]
mov rdx, r12
sbb rdx, QWORD PTR [rdi+904]
mov rsi, r13
sbb rsi, QWORD PTR [rdi+912]
mov rbp, r14
sbb rbp, QWORD PTR [rdi+920]
sbb r15, 0
cmovc rax, r9
mov QWORD PTR [rdi+1456], rax
cmovc rbx, r10
mov QWORD PTR [rdi+1464], rbx
cmovc rcx, r11
mov QWORD PTR [rdi+1472], rcx
cmovc rdx, r12
mov QWORD PTR [rdi+1480], rdx
cmovc rsi, r13
mov QWORD PTR [rdi+1488], rsi
cmovc rbp, r14
mov QWORD PTR [rdi+1496], rbp
vmovdqu ymm6, YMMWORD PTR [rsp+1344]
vmovdqu ymm7, YMMWORD PTR [rsp+1376]
vmovdqu ymm8, YMMWORD PTR [rsp+1408]
vmovdqu ymm9, YMMWORD PTR [rsp+1440]
vmovdqu ymm10, YMMWORD PTR [rsp+1472]
vmovdqu ymm11, YMMWORD PTR [rsp+1504]
vmovdqu ymm12, YMMWORD PTR [rsp+1536]
vmovdqu ymm13, YMMWORD PTR [rsp+1568]
vmovdqu ymm14, YMMWORD PTR [rsp+1600]
vmovdqu ymm15, YMMWORD PTR [rsp+1632]
mov rbx, QWORD PTR [rsp+8]
mov rbp, QWORD PTR [rsp+16]
mov r12, QWORD PTR [rsp+24]
mov r13, QWORD PTR [rsp+32]
mov r14, QWORD PTR [rsp+40]
mov r15, QWORD PTR [rsp+48]
mov rsp, QWORD PTR [rsp+0]
ret
