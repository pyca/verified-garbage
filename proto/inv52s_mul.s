.intel_syntax noprefix
.text
.globl inv52
inv52:
mov rax, rsp
and rsp, -64
sub rsp, 832
mov QWORD PTR [rsp+0], rax
mov QWORD PTR [rsp+56], rdi
mov QWORD PTR [rsp+8], rbx
mov QWORD PTR [rsp+16], rbp
mov QWORD PTR [rsp+24], r12
mov QWORD PTR [rsp+32], r13
mov QWORD PTR [rsp+40], r14
mov QWORD PTR [rsp+48], r15
mov rax, QWORD PTR [rdi+4048]
mov QWORD PTR [rsp+64], rax
mov QWORD PTR [rsp+72], 9
mov rax, QWORD PTR [rdi+880]
mov QWORD PTR [rsp+240], rax
mov QWORD PTR [rsp+320], rax
mov rax, QWORD PTR [rdi+888]
mov QWORD PTR [rsp+248], rax
mov QWORD PTR [rsp+328], rax
mov rax, QWORD PTR [rdi+896]
mov QWORD PTR [rsp+256], rax
mov QWORD PTR [rsp+336], rax
mov rax, QWORD PTR [rdi+904]
mov QWORD PTR [rsp+264], rax
mov QWORD PTR [rsp+344], rax
mov rax, QWORD PTR [rdi+912]
mov QWORD PTR [rsp+272], rax
mov QWORD PTR [rsp+352], rax
mov rax, QWORD PTR [rdi+920]
mov QWORD PTR [rsp+280], rax
mov QWORD PTR [rsp+360], rax
mov rax, QWORD PTR [rdi+928]
mov QWORD PTR [rsp+376], rax
mov rax, QWORD PTR [rdi+936]
mov QWORD PTR [rsp+384], rax
mov rax, QWORD PTR [rdi+944]
mov QWORD PTR [rsp+392], rax
mov rax, QWORD PTR [rdi+952]
mov QWORD PTR [rsp+400], rax
mov rax, QWORD PTR [rdi+960]
mov QWORD PTR [rsp+408], rax
mov rax, QWORD PTR [rdi+968]
mov QWORD PTR [rsp+416], rax
mov rax, QWORD PTR [rdi+1504]
mov QWORD PTR [rsp+488], rax
mov rax, QWORD PTR [rdi+1512]
mov QWORD PTR [rsp+496], rax
mov rax, QWORD PTR [rdi+1520]
mov QWORD PTR [rsp+504], rax
mov rax, QWORD PTR [rdi+1528]
mov QWORD PTR [rsp+512], rax
mov rax, QWORD PTR [rdi+1536]
mov QWORD PTR [rsp+520], rax
mov rax, QWORD PTR [rdi+1544]
mov QWORD PTR [rsp+528], rax
xor eax, eax
mov QWORD PTR [rsp+432], rax
mov QWORD PTR [rsp+440], rax
mov QWORD PTR [rsp+448], rax
mov QWORD PTR [rsp+456], rax
mov QWORD PTR [rsp+464], rax
mov QWORD PTR [rsp+472], rax
mov QWORD PTR [rsp+480], rax
mov QWORD PTR [rsp+368], rax
mov QWORD PTR [rsp+424], rax
mov QWORD PTR [rsp+536], rax
mov rax, 0x10000000000000
mov rcx, 0x8000000000000
mov QWORD PTR [rsp+208], rax
mov QWORD PTR [rsp+216], rcx
mov QWORD PTR [rsp+224], rcx
mov QWORD PTR [rsp+232], rax
mov r9, QWORD PTR [rdi+880]
mov r12, r9
and r12d, 0x3ffffff
mov rax, r9
shr rax, 26
mov QWORD PTR [rsp+104], rax
shl r9, 38
shr r9, 32
mov rbx, QWORD PTR [rdi+928]
mov eax, ebx
and eax, 0x3ffffff
mov QWORD PTR [rsp+96], rax
mov rax, rbx
shr rax, 26
mov QWORD PTR [rsp+112], rax
shl rbx, 38
shr rbx, 31
bts rbx, 60
xor ebp, ebp
xor r10d, r10d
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
mov r14, QWORD PTR [rsp+96]
imul r14, r13
imul r14, QWORD PTR [rsp+104]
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
mov r12, QWORD PTR [rsp+112]
sub r12, r14
and r12d, 0x1ffffff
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
shl r12, 6
mov QWORD PTR [rsp+128], r12
add r12, r12
mov QWORD PTR [rsp+136], r12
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
mov rax, QWORD PTR [rsp+320]
mul QWORD PTR [rsp+208]
mov rsi, rax
mov rbx, rdx
mov rax, QWORD PTR [rsp+328]
mul QWORD PTR [rsp+208]
add rbx, rax
adc rdx, 0
mov r8, rdx
mov rax, QWORD PTR [rsp+336]
mul QWORD PTR [rsp+208]
add r8, rax
adc rdx, 0
mov rbp, rdx
mov rax, QWORD PTR [rsp+344]
mul QWORD PTR [rsp+208]
add rbp, rax
adc rdx, 0
mov rdi, rdx
mov rax, QWORD PTR [rsp+352]
mul QWORD PTR [rsp+208]
add rdi, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+360]
mul QWORD PTR [rsp+208]
add r12, rax
adc rdx, 0
mov r13, rdx
mov rax, QWORD PTR [rsp+368]
imul rax, QWORD PTR [rsp+208]
add r13, rax
mov rax, QWORD PTR [rsp+376]
mul QWORD PTR [rsp+216]
add rsi, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+384]
mul QWORD PTR [rsp+216]
add rbx, rax
adc rdx, 0
add rbx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+392]
mul QWORD PTR [rsp+216]
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+400]
mul QWORD PTR [rsp+216]
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+408]
mul QWORD PTR [rsp+216]
add rdi, rax
adc rdx, 0
add rdi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+416]
mul QWORD PTR [rsp+216]
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
mov rax, QWORD PTR [rsp+424]
imul rax, QWORD PTR [rsp+216]
add r13, rax
shrd rsi, rbx, 51
shrd rbx, r8, 51
shrd r8, rbp, 51
shrd rbp, rdi, 51
shrd rdi, r12, 51
shrd r12, r13, 51
sar r13, 51
sub rsi, QWORD PTR [rsp+320]
sbb rbx, QWORD PTR [rsp+328]
sbb r8, QWORD PTR [rsp+336]
sbb rbp, QWORD PTR [rsp+344]
sbb rdi, QWORD PTR [rsp+352]
sbb r12, QWORD PTR [rsp+360]
sbb r13, QWORD PTR [rsp+368]
sub rsi, QWORD PTR [rsp+376]
sbb rbx, QWORD PTR [rsp+384]
sbb r8, QWORD PTR [rsp+392]
sbb rbp, QWORD PTR [rsp+400]
sbb rdi, QWORD PTR [rsp+408]
sbb r12, QWORD PTR [rsp+416]
sbb r13, QWORD PTR [rsp+424]
mov QWORD PTR [rsp+576], rsi
mov QWORD PTR [rsp+584], rbx
mov QWORD PTR [rsp+592], r8
mov QWORD PTR [rsp+600], rbp
mov QWORD PTR [rsp+608], rdi
mov QWORD PTR [rsp+616], r12
mov QWORD PTR [rsp+624], r13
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
mov rax, QWORD PTR [rsp+320]
mul QWORD PTR [rsp+224]
mov r11, rax
mov r8, rdx
mov rax, QWORD PTR [rsp+328]
mul QWORD PTR [rsp+224]
add r8, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rsp+336]
mul QWORD PTR [rsp+224]
add rbx, rax
adc rdx, 0
mov rcx, rdx
mov rax, QWORD PTR [rsp+344]
mul QWORD PTR [rsp+224]
add rcx, rax
adc rdx, 0
mov rdi, rdx
mov rax, QWORD PTR [rsp+352]
mul QWORD PTR [rsp+224]
add rdi, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+360]
mul QWORD PTR [rsp+224]
add r12, rax
adc rdx, 0
mov r13, rdx
mov rax, QWORD PTR [rsp+368]
imul rax, QWORD PTR [rsp+224]
add r13, rax
mov rax, QWORD PTR [rsp+376]
mul QWORD PTR [rsp+232]
add r11, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+384]
mul QWORD PTR [rsp+232]
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+392]
mul QWORD PTR [rsp+232]
add rbx, rax
adc rdx, 0
add rbx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+400]
mul QWORD PTR [rsp+232]
add rcx, rax
adc rdx, 0
add rcx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+408]
mul QWORD PTR [rsp+232]
add rdi, rax
adc rdx, 0
add rdi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+416]
mul QWORD PTR [rsp+232]
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
mov rax, QWORD PTR [rsp+424]
imul rax, QWORD PTR [rsp+232]
add r13, rax
shrd r11, r8, 51
shrd r8, rbx, 51
shrd rbx, rcx, 51
shrd rcx, rdi, 51
shrd rdi, r12, 51
shrd r12, r13, 51
sar r13, 51
sub r11, QWORD PTR [rsp+320]
sbb r8, QWORD PTR [rsp+328]
sbb rbx, QWORD PTR [rsp+336]
sbb rcx, QWORD PTR [rsp+344]
sbb rdi, QWORD PTR [rsp+352]
sbb r12, QWORD PTR [rsp+360]
sbb r13, QWORD PTR [rsp+368]
sub r11, QWORD PTR [rsp+376]
sbb r8, QWORD PTR [rsp+384]
sbb rbx, QWORD PTR [rsp+392]
sbb rcx, QWORD PTR [rsp+400]
sbb rdi, QWORD PTR [rsp+408]
sbb r12, QWORD PTR [rsp+416]
sbb r13, QWORD PTR [rsp+424]
mov QWORD PTR [rsp+632], r11
mov QWORD PTR [rsp+640], r8
mov QWORD PTR [rsp+648], rbx
mov QWORD PTR [rsp+656], rcx
mov QWORD PTR [rsp+664], rdi
mov QWORD PTR [rsp+672], r12
mov QWORD PTR [rsp+680], r13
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
lea r13, [r15+r15*2]
xor r13, 2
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
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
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
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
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
mov QWORD PTR [rsp+152], r13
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
mov rax, QWORD PTR [rsp+432]
mul QWORD PTR [rsp+208]
mov rdi, rax
mov r8, rdx
mov rax, QWORD PTR [rsp+440]
mul QWORD PTR [rsp+208]
add r8, rax
adc rdx, 0
mov rsi, rdx
mov rax, QWORD PTR [rsp+448]
mul QWORD PTR [rsp+208]
add rsi, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rsp+456]
mul QWORD PTR [rsp+208]
add rbx, rax
adc rdx, 0
mov rbp, rdx
mov rax, QWORD PTR [rsp+464]
mul QWORD PTR [rsp+208]
add rbp, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+472]
mul QWORD PTR [rsp+208]
add r12, rax
adc rdx, 0
mov r13, rdx
mov rax, QWORD PTR [rsp+480]
imul rax, QWORD PTR [rsp+208]
add r13, rax
mov rax, QWORD PTR [rsp+488]
mul QWORD PTR [rsp+216]
add rdi, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+496]
mul QWORD PTR [rsp+216]
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+504]
mul QWORD PTR [rsp+216]
add rsi, rax
adc rdx, 0
add rsi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+512]
mul QWORD PTR [rsp+216]
add rbx, rax
adc rdx, 0
add rbx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+520]
mul QWORD PTR [rsp+216]
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+528]
mul QWORD PTR [rsp+216]
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
mov rax, QWORD PTR [rsp+536]
imul rax, QWORD PTR [rsp+216]
add r13, rax
mov r15, rdi
imul r15, QWORD PTR [rsp+64]
shl r15, 13
shr r15, 13
mov rax, QWORD PTR [rsp+240]
mul r15
add rdi, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+248]
mul r15
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+256]
mul r15
add rsi, rax
adc rdx, 0
add rsi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+264]
mul r15
add rbx, rax
adc rdx, 0
add rbx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+272]
mul r15
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+280]
mul r15
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
shrd rdi, r8, 51
shrd r8, rsi, 51
shrd rsi, rbx, 51
shrd rbx, rbp, 51
shrd rbp, r12, 51
shrd r12, r13, 51
sar r13, 51
sub rdi, QWORD PTR [rsp+432]
sbb r8, QWORD PTR [rsp+440]
sbb rsi, QWORD PTR [rsp+448]
sbb rbx, QWORD PTR [rsp+456]
sbb rbp, QWORD PTR [rsp+464]
sbb r12, QWORD PTR [rsp+472]
sbb r13, QWORD PTR [rsp+480]
sub rdi, QWORD PTR [rsp+488]
sbb r8, QWORD PTR [rsp+496]
sbb rsi, QWORD PTR [rsp+504]
sbb rbx, QWORD PTR [rsp+512]
sbb rbp, QWORD PTR [rsp+520]
sbb r12, QWORD PTR [rsp+528]
sbb r13, QWORD PTR [rsp+536]
mov QWORD PTR [rsp+688], rdi
mov QWORD PTR [rsp+696], r8
mov QWORD PTR [rsp+704], rsi
mov QWORD PTR [rsp+712], rbx
mov QWORD PTR [rsp+720], rbp
mov QWORD PTR [rsp+728], r12
mov QWORD PTR [rsp+736], r13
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
mov rax, QWORD PTR [rsp+432]
mul QWORD PTR [rsp+224]
mov r11, rax
mov rsi, rdx
mov rax, QWORD PTR [rsp+440]
mul QWORD PTR [rsp+224]
add rsi, rax
adc rdx, 0
mov r8, rdx
mov rax, QWORD PTR [rsp+448]
mul QWORD PTR [rsp+224]
add r8, rax
adc rdx, 0
mov rcx, rdx
mov rax, QWORD PTR [rsp+456]
mul QWORD PTR [rsp+224]
add rcx, rax
adc rdx, 0
mov rbp, rdx
mov rax, QWORD PTR [rsp+464]
mul QWORD PTR [rsp+224]
add rbp, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+472]
mul QWORD PTR [rsp+224]
add r12, rax
adc rdx, 0
mov r13, rdx
mov rax, QWORD PTR [rsp+480]
imul rax, QWORD PTR [rsp+224]
add r13, rax
mov rax, QWORD PTR [rsp+488]
mul QWORD PTR [rsp+232]
add r11, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+496]
mul QWORD PTR [rsp+232]
add rsi, rax
adc rdx, 0
add rsi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+504]
mul QWORD PTR [rsp+232]
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+512]
mul QWORD PTR [rsp+232]
add rcx, rax
adc rdx, 0
add rcx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+520]
mul QWORD PTR [rsp+232]
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+528]
mul QWORD PTR [rsp+232]
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
mov rax, QWORD PTR [rsp+536]
imul rax, QWORD PTR [rsp+232]
add r13, rax
mov r15, r11
imul r15, QWORD PTR [rsp+64]
shl r15, 13
shr r15, 13
mov rax, QWORD PTR [rsp+240]
mul r15
add r11, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+248]
mul r15
add rsi, rax
adc rdx, 0
add rsi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+256]
mul r15
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+264]
mul r15
add rcx, rax
adc rdx, 0
add rcx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+272]
mul r15
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+280]
mul r15
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
shrd r11, rsi, 51
shrd rsi, r8, 51
shrd r8, rcx, 51
shrd rcx, rbp, 51
shrd rbp, r12, 51
shrd r12, r13, 51
sar r13, 51
sub r11, QWORD PTR [rsp+432]
sbb rsi, QWORD PTR [rsp+440]
sbb r8, QWORD PTR [rsp+448]
sbb rcx, QWORD PTR [rsp+456]
sbb rbp, QWORD PTR [rsp+464]
sbb r12, QWORD PTR [rsp+472]
sbb r13, QWORD PTR [rsp+480]
sub r11, QWORD PTR [rsp+488]
sbb rsi, QWORD PTR [rsp+496]
sbb r8, QWORD PTR [rsp+504]
sbb rcx, QWORD PTR [rsp+512]
sbb rbp, QWORD PTR [rsp+520]
sbb r12, QWORD PTR [rsp+528]
sbb r13, QWORD PTR [rsp+536]
mov QWORD PTR [rsp+744], r11
mov QWORD PTR [rsp+752], rsi
mov QWORD PTR [rsp+760], r8
mov QWORD PTR [rsp+768], rcx
mov QWORD PTR [rsp+776], rbp
mov QWORD PTR [rsp+784], r12
mov QWORD PTR [rsp+792], r13
mov QWORD PTR [rsp+80], rdi
mov r12, 0x200000000
lea r13, [r9+r12]
sar r13, 34
lea r14, [rbx+r12*2]
sar r14, 35
mov r15, r13
imul r15, QWORD PTR [rsp+144]
and r9, -64
shl r9, 19
sub r9, r15
imul r9, QWORD PTR [rsp+152]
movsxd r9, r9d
mov r15, r14
imul r15, QWORD PTR [rsp+144]
and rbx, -128
shl rbx, 18
sub rbx, r15
imul rbx, QWORD PTR [rsp+152]
movsxd rax, ebx
mov r12, r9
imul r12, QWORD PTR [rsp+160]
mov r8, r13
imul r8, QWORD PTR [rsp+168]
add r12, r8
mov r15, r9
imul r15, QWORD PTR [rsp+176]
mov r8, r13
imul r8, QWORD PTR [rsp+184]
add r15, r8
mov rcx, rax
imul rcx, QWORD PTR [rsp+160]
mov r8, r14
imul r8, QWORD PTR [rsp+168]
add rcx, r8
mov rsi, rax
imul rsi, QWORD PTR [rsp+176]
mov r8, r14
imul r8, QWORD PTR [rsp+184]
add rsi, r8
mov r8, 0x8000000000000
add r12, r8
add r15, r8
add rcx, r8
add rsi, r8
mov QWORD PTR [rsp+208], r12
mov QWORD PTR [rsp+216], r15
mov QWORD PTR [rsp+224], rcx
mov QWORD PTR [rsp+232], rsi
mov rax, QWORD PTR [rsp+576]
mul r12
mov r13, rax
mov r9, rdx
mov r14, QWORD PTR [rsp+584]
imul r14, r12
add r9, r14
mov rax, QWORD PTR [rsp+632]
mul r15
mov r11, rax
mov rax, rdx
mov r14, QWORD PTR [rsp+640]
imul r14, r15
add rax, r14
add r13, r11
adc r9, rax
shrd r13, r9, 51
mov r14, QWORD PTR [rsp+576]
add r14, QWORD PTR [rsp+632]
sub r13, r14
mov rax, QWORD PTR [rsp+576]
mul rcx
mov r8, rax
mov r9, rdx
mov r14, QWORD PTR [rsp+584]
imul r14, rcx
add r9, r14
mov rax, QWORD PTR [rsp+632]
mul rsi
mov r11, rax
mov rax, rdx
mov r14, QWORD PTR [rsp+640]
imul r14, rsi
add rax, r14
add r8, r11
adc r9, rax
shrd r8, r9, 51
mov r14, QWORD PTR [rsp+576]
add r14, QWORD PTR [rsp+632]
sub r8, r14
mov r9, r13
shl r9, 38
shr r9, 32
mov r12d, r13d
and r12d, 0x3ffffff
shr r13, 26
mov QWORD PTR [rsp+104], r13
mov eax, r8d
and eax, 0x3ffffff
mov QWORD PTR [rsp+96], rax
mov rax, r8
shr rax, 26
mov QWORD PTR [rsp+112], rax
mov rbx, r8
shl rbx, 38
shr rbx, 31
bts rbx, 60
mov rbp, QWORD PTR [rsp+80]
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
mov r14, QWORD PTR [rsp+96]
imul r14, r13
imul r14, QWORD PTR [rsp+104]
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
mov r12, QWORD PTR [rsp+112]
sub r12, r14
and r12d, 0x1ffffff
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
shl r12, 6
mov QWORD PTR [rsp+128], r12
add r12, r12
mov QWORD PTR [rsp+136], r12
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
mov rax, QWORD PTR [rsp+576]
mul QWORD PTR [rsp+208]
mov rsi, rax
mov rbx, rdx
mov rax, QWORD PTR [rsp+584]
mul QWORD PTR [rsp+208]
add rbx, rax
adc rdx, 0
mov r8, rdx
mov rax, QWORD PTR [rsp+592]
mul QWORD PTR [rsp+208]
add r8, rax
adc rdx, 0
mov rbp, rdx
mov rax, QWORD PTR [rsp+600]
mul QWORD PTR [rsp+208]
add rbp, rax
adc rdx, 0
mov rdi, rdx
mov rax, QWORD PTR [rsp+608]
mul QWORD PTR [rsp+208]
add rdi, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+616]
mul QWORD PTR [rsp+208]
add r12, rax
adc rdx, 0
mov r13, rdx
mov rax, QWORD PTR [rsp+624]
imul rax, QWORD PTR [rsp+208]
add r13, rax
mov rax, QWORD PTR [rsp+632]
mul QWORD PTR [rsp+216]
add rsi, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+640]
mul QWORD PTR [rsp+216]
add rbx, rax
adc rdx, 0
add rbx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+648]
mul QWORD PTR [rsp+216]
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+656]
mul QWORD PTR [rsp+216]
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+664]
mul QWORD PTR [rsp+216]
add rdi, rax
adc rdx, 0
add rdi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+672]
mul QWORD PTR [rsp+216]
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
mov rax, QWORD PTR [rsp+680]
imul rax, QWORD PTR [rsp+216]
add r13, rax
shrd rsi, rbx, 51
shrd rbx, r8, 51
shrd r8, rbp, 51
shrd rbp, rdi, 51
shrd rdi, r12, 51
shrd r12, r13, 51
sar r13, 51
sub rsi, QWORD PTR [rsp+576]
sbb rbx, QWORD PTR [rsp+584]
sbb r8, QWORD PTR [rsp+592]
sbb rbp, QWORD PTR [rsp+600]
sbb rdi, QWORD PTR [rsp+608]
sbb r12, QWORD PTR [rsp+616]
sbb r13, QWORD PTR [rsp+624]
sub rsi, QWORD PTR [rsp+632]
sbb rbx, QWORD PTR [rsp+640]
sbb r8, QWORD PTR [rsp+648]
sbb rbp, QWORD PTR [rsp+656]
sbb rdi, QWORD PTR [rsp+664]
sbb r12, QWORD PTR [rsp+672]
sbb r13, QWORD PTR [rsp+680]
mov QWORD PTR [rsp+320], rsi
mov QWORD PTR [rsp+328], rbx
mov QWORD PTR [rsp+336], r8
mov QWORD PTR [rsp+344], rbp
mov QWORD PTR [rsp+352], rdi
mov QWORD PTR [rsp+360], r12
mov QWORD PTR [rsp+368], r13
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
mov rax, QWORD PTR [rsp+576]
mul QWORD PTR [rsp+224]
mov r11, rax
mov r8, rdx
mov rax, QWORD PTR [rsp+584]
mul QWORD PTR [rsp+224]
add r8, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rsp+592]
mul QWORD PTR [rsp+224]
add rbx, rax
adc rdx, 0
mov rcx, rdx
mov rax, QWORD PTR [rsp+600]
mul QWORD PTR [rsp+224]
add rcx, rax
adc rdx, 0
mov rdi, rdx
mov rax, QWORD PTR [rsp+608]
mul QWORD PTR [rsp+224]
add rdi, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+616]
mul QWORD PTR [rsp+224]
add r12, rax
adc rdx, 0
mov r13, rdx
mov rax, QWORD PTR [rsp+624]
imul rax, QWORD PTR [rsp+224]
add r13, rax
mov rax, QWORD PTR [rsp+632]
mul QWORD PTR [rsp+232]
add r11, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+640]
mul QWORD PTR [rsp+232]
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+648]
mul QWORD PTR [rsp+232]
add rbx, rax
adc rdx, 0
add rbx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+656]
mul QWORD PTR [rsp+232]
add rcx, rax
adc rdx, 0
add rcx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+664]
mul QWORD PTR [rsp+232]
add rdi, rax
adc rdx, 0
add rdi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+672]
mul QWORD PTR [rsp+232]
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
mov rax, QWORD PTR [rsp+680]
imul rax, QWORD PTR [rsp+232]
add r13, rax
shrd r11, r8, 51
shrd r8, rbx, 51
shrd rbx, rcx, 51
shrd rcx, rdi, 51
shrd rdi, r12, 51
shrd r12, r13, 51
sar r13, 51
sub r11, QWORD PTR [rsp+576]
sbb r8, QWORD PTR [rsp+584]
sbb rbx, QWORD PTR [rsp+592]
sbb rcx, QWORD PTR [rsp+600]
sbb rdi, QWORD PTR [rsp+608]
sbb r12, QWORD PTR [rsp+616]
sbb r13, QWORD PTR [rsp+624]
sub r11, QWORD PTR [rsp+632]
sbb r8, QWORD PTR [rsp+640]
sbb rbx, QWORD PTR [rsp+648]
sbb rcx, QWORD PTR [rsp+656]
sbb rdi, QWORD PTR [rsp+664]
sbb r12, QWORD PTR [rsp+672]
sbb r13, QWORD PTR [rsp+680]
mov QWORD PTR [rsp+376], r11
mov QWORD PTR [rsp+384], r8
mov QWORD PTR [rsp+392], rbx
mov QWORD PTR [rsp+400], rcx
mov QWORD PTR [rsp+408], rdi
mov QWORD PTR [rsp+416], r12
mov QWORD PTR [rsp+424], r13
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
lea r13, [r15+r15*2]
xor r13, 2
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
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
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
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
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
mov QWORD PTR [rsp+152], r13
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
mov rax, QWORD PTR [rsp+688]
mul QWORD PTR [rsp+208]
mov rdi, rax
mov r8, rdx
mov rax, QWORD PTR [rsp+696]
mul QWORD PTR [rsp+208]
add r8, rax
adc rdx, 0
mov rsi, rdx
mov rax, QWORD PTR [rsp+704]
mul QWORD PTR [rsp+208]
add rsi, rax
adc rdx, 0
mov rbx, rdx
mov rax, QWORD PTR [rsp+712]
mul QWORD PTR [rsp+208]
add rbx, rax
adc rdx, 0
mov rbp, rdx
mov rax, QWORD PTR [rsp+720]
mul QWORD PTR [rsp+208]
add rbp, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+728]
mul QWORD PTR [rsp+208]
add r12, rax
adc rdx, 0
mov r13, rdx
mov rax, QWORD PTR [rsp+736]
imul rax, QWORD PTR [rsp+208]
add r13, rax
mov rax, QWORD PTR [rsp+744]
mul QWORD PTR [rsp+216]
add rdi, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+752]
mul QWORD PTR [rsp+216]
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+760]
mul QWORD PTR [rsp+216]
add rsi, rax
adc rdx, 0
add rsi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+768]
mul QWORD PTR [rsp+216]
add rbx, rax
adc rdx, 0
add rbx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+776]
mul QWORD PTR [rsp+216]
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+784]
mul QWORD PTR [rsp+216]
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
mov rax, QWORD PTR [rsp+792]
imul rax, QWORD PTR [rsp+216]
add r13, rax
mov r15, rdi
imul r15, QWORD PTR [rsp+64]
shl r15, 13
shr r15, 13
mov rax, QWORD PTR [rsp+240]
mul r15
add rdi, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+248]
mul r15
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+256]
mul r15
add rsi, rax
adc rdx, 0
add rsi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+264]
mul r15
add rbx, rax
adc rdx, 0
add rbx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+272]
mul r15
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+280]
mul r15
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
shrd rdi, r8, 51
shrd r8, rsi, 51
shrd rsi, rbx, 51
shrd rbx, rbp, 51
shrd rbp, r12, 51
shrd r12, r13, 51
sar r13, 51
sub rdi, QWORD PTR [rsp+688]
sbb r8, QWORD PTR [rsp+696]
sbb rsi, QWORD PTR [rsp+704]
sbb rbx, QWORD PTR [rsp+712]
sbb rbp, QWORD PTR [rsp+720]
sbb r12, QWORD PTR [rsp+728]
sbb r13, QWORD PTR [rsp+736]
sub rdi, QWORD PTR [rsp+744]
sbb r8, QWORD PTR [rsp+752]
sbb rsi, QWORD PTR [rsp+760]
sbb rbx, QWORD PTR [rsp+768]
sbb rbp, QWORD PTR [rsp+776]
sbb r12, QWORD PTR [rsp+784]
sbb r13, QWORD PTR [rsp+792]
mov QWORD PTR [rsp+432], rdi
mov QWORD PTR [rsp+440], r8
mov QWORD PTR [rsp+448], rsi
mov QWORD PTR [rsp+456], rbx
mov QWORD PTR [rsp+464], rbp
mov QWORD PTR [rsp+472], r12
mov QWORD PTR [rsp+480], r13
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
mov rax, QWORD PTR [rsp+688]
mul QWORD PTR [rsp+224]
mov r11, rax
mov rsi, rdx
mov rax, QWORD PTR [rsp+696]
mul QWORD PTR [rsp+224]
add rsi, rax
adc rdx, 0
mov r8, rdx
mov rax, QWORD PTR [rsp+704]
mul QWORD PTR [rsp+224]
add r8, rax
adc rdx, 0
mov rcx, rdx
mov rax, QWORD PTR [rsp+712]
mul QWORD PTR [rsp+224]
add rcx, rax
adc rdx, 0
mov rbp, rdx
mov rax, QWORD PTR [rsp+720]
mul QWORD PTR [rsp+224]
add rbp, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+728]
mul QWORD PTR [rsp+224]
add r12, rax
adc rdx, 0
mov r13, rdx
mov rax, QWORD PTR [rsp+736]
imul rax, QWORD PTR [rsp+224]
add r13, rax
mov rax, QWORD PTR [rsp+744]
mul QWORD PTR [rsp+232]
add r11, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+752]
mul QWORD PTR [rsp+232]
add rsi, rax
adc rdx, 0
add rsi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+760]
mul QWORD PTR [rsp+232]
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+768]
mul QWORD PTR [rsp+232]
add rcx, rax
adc rdx, 0
add rcx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+776]
mul QWORD PTR [rsp+232]
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+784]
mul QWORD PTR [rsp+232]
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
mov rax, QWORD PTR [rsp+792]
imul rax, QWORD PTR [rsp+232]
add r13, rax
mov r15, r11
imul r15, QWORD PTR [rsp+64]
shl r15, 13
shr r15, 13
mov rax, QWORD PTR [rsp+240]
mul r15
add r11, rax
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+248]
mul r15
add rsi, rax
adc rdx, 0
add rsi, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+256]
mul r15
add r8, rax
adc rdx, 0
add r8, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+264]
mul r15
add rcx, rax
adc rdx, 0
add rcx, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+272]
mul r15
add rbp, rax
adc rdx, 0
add rbp, r14
adc rdx, 0
mov r14, rdx
mov rax, QWORD PTR [rsp+280]
mul r15
add r12, rax
adc rdx, 0
add r12, r14
adc rdx, 0
mov r14, rdx
add r13, r14
shrd r11, rsi, 51
shrd rsi, r8, 51
shrd r8, rcx, 51
shrd rcx, rbp, 51
shrd rbp, r12, 51
shrd r12, r13, 51
sar r13, 51
sub r11, QWORD PTR [rsp+688]
sbb rsi, QWORD PTR [rsp+696]
sbb r8, QWORD PTR [rsp+704]
sbb rcx, QWORD PTR [rsp+712]
sbb rbp, QWORD PTR [rsp+720]
sbb r12, QWORD PTR [rsp+728]
sbb r13, QWORD PTR [rsp+736]
sub r11, QWORD PTR [rsp+744]
sbb rsi, QWORD PTR [rsp+752]
sbb r8, QWORD PTR [rsp+760]
sbb rcx, QWORD PTR [rsp+768]
sbb rbp, QWORD PTR [rsp+776]
sbb r12, QWORD PTR [rsp+784]
sbb r13, QWORD PTR [rsp+792]
mov QWORD PTR [rsp+488], r11
mov QWORD PTR [rsp+496], rsi
mov QWORD PTR [rsp+504], r8
mov QWORD PTR [rsp+512], rcx
mov QWORD PTR [rsp+520], rbp
mov QWORD PTR [rsp+528], r12
mov QWORD PTR [rsp+536], r13
mov QWORD PTR [rsp+80], rdi
mov r12, 0x200000000
lea r13, [r9+r12]
sar r13, 34
lea r14, [rbx+r12*2]
sar r14, 35
mov r15, r13
imul r15, QWORD PTR [rsp+144]
and r9, -64
shl r9, 19
sub r9, r15
imul r9, QWORD PTR [rsp+152]
movsxd r9, r9d
mov r15, r14
imul r15, QWORD PTR [rsp+144]
and rbx, -128
shl rbx, 18
sub rbx, r15
imul rbx, QWORD PTR [rsp+152]
movsxd rax, ebx
mov r12, r9
imul r12, QWORD PTR [rsp+160]
mov r8, r13
imul r8, QWORD PTR [rsp+168]
add r12, r8
mov r15, r9
imul r15, QWORD PTR [rsp+176]
mov r8, r13
imul r8, QWORD PTR [rsp+184]
add r15, r8
mov rcx, rax
imul rcx, QWORD PTR [rsp+160]
mov r8, r14
imul r8, QWORD PTR [rsp+168]
add rcx, r8
mov rsi, rax
imul rsi, QWORD PTR [rsp+176]
mov r8, r14
imul r8, QWORD PTR [rsp+184]
add rsi, r8
mov r8, 0x8000000000000
add r12, r8
add r15, r8
add rcx, r8
add rsi, r8
mov QWORD PTR [rsp+208], r12
mov QWORD PTR [rsp+216], r15
mov QWORD PTR [rsp+224], rcx
mov QWORD PTR [rsp+232], rsi
mov rax, QWORD PTR [rsp+320]
mul r12
mov r13, rax
mov r9, rdx
mov r14, QWORD PTR [rsp+328]
imul r14, r12
add r9, r14
mov rax, QWORD PTR [rsp+376]
mul r15
mov r11, rax
mov rax, rdx
mov r14, QWORD PTR [rsp+384]
imul r14, r15
add rax, r14
add r13, r11
adc r9, rax
shrd r13, r9, 51
mov r14, QWORD PTR [rsp+320]
add r14, QWORD PTR [rsp+376]
sub r13, r14
mov rax, QWORD PTR [rsp+320]
mul rcx
mov r8, rax
mov r9, rdx
mov r14, QWORD PTR [rsp+328]
imul r14, rcx
add r9, r14
mov rax, QWORD PTR [rsp+376]
mul rsi
mov r11, rax
mov rax, rdx
mov r14, QWORD PTR [rsp+384]
imul r14, rsi
add rax, r14
add r8, r11
adc r9, rax
shrd r8, r9, 51
mov r14, QWORD PTR [rsp+320]
add r14, QWORD PTR [rsp+376]
sub r8, r14
mov r9, r13
shl r9, 38
shr r9, 32
mov r12d, r13d
and r12d, 0x3ffffff
shr r13, 26
mov QWORD PTR [rsp+104], r13
mov eax, r8d
and eax, 0x3ffffff
mov QWORD PTR [rsp+96], rax
mov rax, r8
shr rax, 26
mov QWORD PTR [rsp+112], rax
mov rbx, r8
shl rbx, 38
shr rbx, 31
bts rbx, 60
mov rbp, QWORD PTR [rsp+80]
sub QWORD PTR [rsp+72], 1
jne 20b
mov rax, QWORD PTR [rsp+320]
mul QWORD PTR [rsp+208]
mov rbx, rax
mov rbp, rdx
mov rax, QWORD PTR [rsp+328]
mul QWORD PTR [rsp+208]
add rbp, rax
adc rdx, 0
mov rcx, rdx
mov rax, QWORD PTR [rsp+336]
mul QWORD PTR [rsp+208]
add rcx, rax
adc rdx, 0
mov r11, rdx
mov rax, QWORD PTR [rsp+344]
mul QWORD PTR [rsp+208]
add r11, rax
adc rdx, 0
mov rsi, rdx
mov rax, QWORD PTR [rsp+352]
mul QWORD PTR [rsp+208]
add rsi, rax
adc rdx, 0
mov r8, rdx
mov rax, QWORD PTR [rsp+360]
mul QWORD PTR [rsp+208]
add r8, rax
adc rdx, 0
mov rdi, rdx
mov rax, QWORD PTR [rsp+368]
imul rax, QWORD PTR [rsp+208]
add rdi, rax
mov rax, QWORD PTR [rsp+376]
mul QWORD PTR [rsp+216]
add rbx, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+384]
mul QWORD PTR [rsp+216]
add rbp, rax
adc rdx, 0
add rbp, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+392]
mul QWORD PTR [rsp+216]
add rcx, rax
adc rdx, 0
add rcx, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+400]
mul QWORD PTR [rsp+216]
add r11, rax
adc rdx, 0
add r11, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+408]
mul QWORD PTR [rsp+216]
add rsi, rax
adc rdx, 0
add rsi, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+416]
mul QWORD PTR [rsp+216]
add r8, rax
adc rdx, 0
add r8, r12
adc rdx, 0
mov r12, rdx
add rdi, r12
mov rax, QWORD PTR [rsp+424]
imul rax, QWORD PTR [rsp+216]
add rdi, rax
shrd rbx, rbp, 51
shrd rbp, rcx, 51
shrd rcx, r11, 51
shrd r11, rsi, 51
shrd rsi, r8, 51
shrd r8, rdi, 51
sar rdi, 51
sub rbx, QWORD PTR [rsp+320]
sbb rbp, QWORD PTR [rsp+328]
sbb rcx, QWORD PTR [rsp+336]
sbb r11, QWORD PTR [rsp+344]
sbb rsi, QWORD PTR [rsp+352]
sbb r8, QWORD PTR [rsp+360]
sbb rdi, QWORD PTR [rsp+368]
sub rbx, QWORD PTR [rsp+376]
sbb rbp, QWORD PTR [rsp+384]
sbb rcx, QWORD PTR [rsp+392]
sbb r11, QWORD PTR [rsp+400]
sbb rsi, QWORD PTR [rsp+408]
sbb r8, QWORD PTR [rsp+416]
sbb rdi, QWORD PTR [rsp+424]
mov QWORD PTR [rsp+576], rbx
mov QWORD PTR [rsp+584], rbp
mov QWORD PTR [rsp+592], rcx
mov QWORD PTR [rsp+600], r11
mov QWORD PTR [rsp+608], rsi
mov QWORD PTR [rsp+616], r8
mov QWORD PTR [rsp+624], rdi
mov rax, QWORD PTR [rsp+432]
mul QWORD PTR [rsp+208]
mov rbx, rax
mov rbp, rdx
mov rax, QWORD PTR [rsp+440]
mul QWORD PTR [rsp+208]
add rbp, rax
adc rdx, 0
mov rcx, rdx
mov rax, QWORD PTR [rsp+448]
mul QWORD PTR [rsp+208]
add rcx, rax
adc rdx, 0
mov r11, rdx
mov rax, QWORD PTR [rsp+456]
mul QWORD PTR [rsp+208]
add r11, rax
adc rdx, 0
mov rsi, rdx
mov rax, QWORD PTR [rsp+464]
mul QWORD PTR [rsp+208]
add rsi, rax
adc rdx, 0
mov r8, rdx
mov rax, QWORD PTR [rsp+472]
mul QWORD PTR [rsp+208]
add r8, rax
adc rdx, 0
mov rdi, rdx
mov rax, QWORD PTR [rsp+480]
imul rax, QWORD PTR [rsp+208]
add rdi, rax
mov rax, QWORD PTR [rsp+488]
mul QWORD PTR [rsp+216]
add rbx, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+496]
mul QWORD PTR [rsp+216]
add rbp, rax
adc rdx, 0
add rbp, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+504]
mul QWORD PTR [rsp+216]
add rcx, rax
adc rdx, 0
add rcx, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+512]
mul QWORD PTR [rsp+216]
add r11, rax
adc rdx, 0
add r11, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+520]
mul QWORD PTR [rsp+216]
add rsi, rax
adc rdx, 0
add rsi, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+528]
mul QWORD PTR [rsp+216]
add r8, rax
adc rdx, 0
add r8, r12
adc rdx, 0
mov r12, rdx
add rdi, r12
mov rax, QWORD PTR [rsp+536]
imul rax, QWORD PTR [rsp+216]
add rdi, rax
mov r13, rbx
imul r13, QWORD PTR [rsp+64]
shl r13, 13
shr r13, 13
mov rax, QWORD PTR [rsp+240]
mul r13
add rbx, rax
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+248]
mul r13
add rbp, rax
adc rdx, 0
add rbp, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+256]
mul r13
add rcx, rax
adc rdx, 0
add rcx, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+264]
mul r13
add r11, rax
adc rdx, 0
add r11, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+272]
mul r13
add rsi, rax
adc rdx, 0
add rsi, r12
adc rdx, 0
mov r12, rdx
mov rax, QWORD PTR [rsp+280]
mul r13
add r8, rax
adc rdx, 0
add r8, r12
adc rdx, 0
mov r12, rdx
add rdi, r12
shrd rbx, rbp, 51
shrd rbp, rcx, 51
shrd rcx, r11, 51
shrd r11, rsi, 51
shrd rsi, r8, 51
shrd r8, rdi, 51
sar rdi, 51
sub rbx, QWORD PTR [rsp+432]
sbb rbp, QWORD PTR [rsp+440]
sbb rcx, QWORD PTR [rsp+448]
sbb r11, QWORD PTR [rsp+456]
sbb rsi, QWORD PTR [rsp+464]
sbb r8, QWORD PTR [rsp+472]
sbb rdi, QWORD PTR [rsp+480]
sub rbx, QWORD PTR [rsp+488]
sbb rbp, QWORD PTR [rsp+496]
sbb rcx, QWORD PTR [rsp+504]
sbb r11, QWORD PTR [rsp+512]
sbb rsi, QWORD PTR [rsp+520]
sbb r8, QWORD PTR [rsp+528]
sbb rdi, QWORD PTR [rsp+536]
mov QWORD PTR [rsp+688], rbx
mov QWORD PTR [rsp+696], rbp
mov QWORD PTR [rsp+704], rcx
mov QWORD PTR [rsp+712], r11
mov QWORD PTR [rsp+720], rsi
mov QWORD PTR [rsp+728], r8
mov QWORD PTR [rsp+736], rdi
mov rdi, QWORD PTR [rsp+56]
mov r8, QWORD PTR [rsp+688]
mov r9, QWORD PTR [rsp+696]
mov r10, QWORD PTR [rsp+704]
mov r11, QWORD PTR [rsp+712]
mov r12, QWORD PTR [rsp+720]
mov r13, QWORD PTR [rsp+728]
mov r14, QWORD PTR [rsp+736]
mov rcx, QWORD PTR [rsp+576]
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
and esi, 0x7ff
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
mov rbx, QWORD PTR [rsp+8]
mov rbp, QWORD PTR [rsp+16]
mov r12, QWORD PTR [rsp+24]
mov r13, QWORD PTR [rsp+32]
mov r14, QWORD PTR [rsp+40]
mov r15, QWORD PTR [rsp+48]
mov rsp, QWORD PTR [rsp+0]
ret
