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
mov rdx, QWORD PTR [rsp+208]
mulx rbx, rsi, QWORD PTR [rsp+320]
mulx r8, r13, QWORD PTR [rsp+328]
add rbx, r13
mulx rbp, r13, QWORD PTR [rsp+336]
adc r8, r13
mulx rdi, r13, QWORD PTR [rsp+344]
adc rbp, r13
mulx rax, r13, QWORD PTR [rsp+352]
adc rdi, r13
mulx r12, r13, QWORD PTR [rsp+360]
adc rax, r13
mulx r14, r13, QWORD PTR [rsp+368]
adc r12, r13
mov rdx, QWORD PTR [rsp+216]
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+376]
adcx rsi, r13
adox rbx, r14
mulx r14, r13, QWORD PTR [rsp+384]
adcx rbx, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+392]
adcx r8, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+400]
adcx rbp, r13
adox rdi, r14
mulx r14, r13, QWORD PTR [rsp+408]
adcx rdi, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+416]
adcx rax, r13
adox r12, r14
mulx r14, r13, QWORD PTR [rsp+424]
adcx r12, r13
shrd rsi, rbx, 51
shrd rbx, r8, 51
shrd r8, rbp, 51
shrd rbp, rdi, 51
shrd rdi, rax, 51
shrd rax, r12, 51
sar r12, 51
sub rsi, QWORD PTR [rsp+320]
sbb rbx, QWORD PTR [rsp+328]
sbb r8, QWORD PTR [rsp+336]
sbb rbp, QWORD PTR [rsp+344]
sbb rdi, QWORD PTR [rsp+352]
sbb rax, QWORD PTR [rsp+360]
sbb r12, QWORD PTR [rsp+368]
sub rsi, QWORD PTR [rsp+376]
sbb rbx, QWORD PTR [rsp+384]
sbb r8, QWORD PTR [rsp+392]
sbb rbp, QWORD PTR [rsp+400]
sbb rdi, QWORD PTR [rsp+408]
sbb rax, QWORD PTR [rsp+416]
sbb r12, QWORD PTR [rsp+424]
mov QWORD PTR [rsp+576], rsi
mov QWORD PTR [rsp+584], rbx
mov QWORD PTR [rsp+592], r8
mov QWORD PTR [rsp+600], rbp
mov QWORD PTR [rsp+608], rdi
mov QWORD PTR [rsp+616], rax
mov QWORD PTR [rsp+624], r12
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
mov rdx, QWORD PTR [rsp+224]
mulx r8, r11, QWORD PTR [rsp+320]
mulx rbx, r13, QWORD PTR [rsp+328]
add r8, r13
mulx rcx, r13, QWORD PTR [rsp+336]
adc rbx, r13
mulx rdi, r13, QWORD PTR [rsp+344]
adc rcx, r13
mulx rax, r13, QWORD PTR [rsp+352]
adc rdi, r13
mulx r12, r13, QWORD PTR [rsp+360]
adc rax, r13
mulx r14, r13, QWORD PTR [rsp+368]
adc r12, r13
mov rdx, QWORD PTR [rsp+232]
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+376]
adcx r11, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+384]
adcx r8, r13
adox rbx, r14
mulx r14, r13, QWORD PTR [rsp+392]
adcx rbx, r13
adox rcx, r14
mulx r14, r13, QWORD PTR [rsp+400]
adcx rcx, r13
adox rdi, r14
mulx r14, r13, QWORD PTR [rsp+408]
adcx rdi, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+416]
adcx rax, r13
adox r12, r14
mulx r14, r13, QWORD PTR [rsp+424]
adcx r12, r13
shrd r11, r8, 51
shrd r8, rbx, 51
shrd rbx, rcx, 51
shrd rcx, rdi, 51
shrd rdi, rax, 51
shrd rax, r12, 51
sar r12, 51
sub r11, QWORD PTR [rsp+320]
sbb r8, QWORD PTR [rsp+328]
sbb rbx, QWORD PTR [rsp+336]
sbb rcx, QWORD PTR [rsp+344]
sbb rdi, QWORD PTR [rsp+352]
sbb rax, QWORD PTR [rsp+360]
sbb r12, QWORD PTR [rsp+368]
sub r11, QWORD PTR [rsp+376]
sbb r8, QWORD PTR [rsp+384]
sbb rbx, QWORD PTR [rsp+392]
sbb rcx, QWORD PTR [rsp+400]
sbb rdi, QWORD PTR [rsp+408]
sbb rax, QWORD PTR [rsp+416]
sbb r12, QWORD PTR [rsp+424]
mov QWORD PTR [rsp+632], r11
mov QWORD PTR [rsp+640], r8
mov QWORD PTR [rsp+648], rbx
mov QWORD PTR [rsp+656], rcx
mov QWORD PTR [rsp+664], rdi
mov QWORD PTR [rsp+672], rax
mov QWORD PTR [rsp+680], r12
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
mov rdx, QWORD PTR [rsp+208]
mulx r8, rdi, QWORD PTR [rsp+432]
mulx rsi, r13, QWORD PTR [rsp+440]
add r8, r13
mulx rbx, r13, QWORD PTR [rsp+448]
adc rsi, r13
mulx rbp, r13, QWORD PTR [rsp+456]
adc rbx, r13
mulx rax, r13, QWORD PTR [rsp+464]
adc rbp, r13
mulx r12, r13, QWORD PTR [rsp+472]
adc rax, r13
mulx r14, r13, QWORD PTR [rsp+480]
adc r12, r13
mov rdx, QWORD PTR [rsp+216]
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+488]
adcx rdi, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+496]
adcx r8, r13
adox rsi, r14
mulx r14, r13, QWORD PTR [rsp+504]
adcx rsi, r13
adox rbx, r14
mulx r14, r13, QWORD PTR [rsp+512]
adcx rbx, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+520]
adcx rbp, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+528]
adcx rax, r13
adox r12, r14
mulx r14, r13, QWORD PTR [rsp+536]
adcx r12, r13
mov r14, rdi
imul r14, QWORD PTR [rsp+64]
shl r14, 13
shr r14, 13
mov rdx, r14
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+240]
adcx rdi, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+248]
adcx r8, r13
adox rsi, r14
mulx r14, r13, QWORD PTR [rsp+256]
adcx rsi, r13
adox rbx, r14
mulx r14, r13, QWORD PTR [rsp+264]
adcx rbx, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+272]
adcx rbp, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+280]
adcx rax, r13
adox r12, r14
adc r12, 0
shrd rdi, r8, 51
shrd r8, rsi, 51
shrd rsi, rbx, 51
shrd rbx, rbp, 51
shrd rbp, rax, 51
shrd rax, r12, 51
sar r12, 51
sub rdi, QWORD PTR [rsp+432]
sbb r8, QWORD PTR [rsp+440]
sbb rsi, QWORD PTR [rsp+448]
sbb rbx, QWORD PTR [rsp+456]
sbb rbp, QWORD PTR [rsp+464]
sbb rax, QWORD PTR [rsp+472]
sbb r12, QWORD PTR [rsp+480]
sub rdi, QWORD PTR [rsp+488]
sbb r8, QWORD PTR [rsp+496]
sbb rsi, QWORD PTR [rsp+504]
sbb rbx, QWORD PTR [rsp+512]
sbb rbp, QWORD PTR [rsp+520]
sbb rax, QWORD PTR [rsp+528]
sbb r12, QWORD PTR [rsp+536]
mov QWORD PTR [rsp+688], rdi
mov QWORD PTR [rsp+696], r8
mov QWORD PTR [rsp+704], rsi
mov QWORD PTR [rsp+712], rbx
mov QWORD PTR [rsp+720], rbp
mov QWORD PTR [rsp+728], rax
mov QWORD PTR [rsp+736], r12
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
mov rdx, QWORD PTR [rsp+224]
mulx rsi, r11, QWORD PTR [rsp+432]
mulx r8, r13, QWORD PTR [rsp+440]
add rsi, r13
mulx rcx, r13, QWORD PTR [rsp+448]
adc r8, r13
mulx rbp, r13, QWORD PTR [rsp+456]
adc rcx, r13
mulx rax, r13, QWORD PTR [rsp+464]
adc rbp, r13
mulx r12, r13, QWORD PTR [rsp+472]
adc rax, r13
mulx r14, r13, QWORD PTR [rsp+480]
adc r12, r13
mov rdx, QWORD PTR [rsp+232]
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+488]
adcx r11, r13
adox rsi, r14
mulx r14, r13, QWORD PTR [rsp+496]
adcx rsi, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+504]
adcx r8, r13
adox rcx, r14
mulx r14, r13, QWORD PTR [rsp+512]
adcx rcx, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+520]
adcx rbp, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+528]
adcx rax, r13
adox r12, r14
mulx r14, r13, QWORD PTR [rsp+536]
adcx r12, r13
mov r14, r11
imul r14, QWORD PTR [rsp+64]
shl r14, 13
shr r14, 13
mov rdx, r14
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+240]
adcx r11, r13
adox rsi, r14
mulx r14, r13, QWORD PTR [rsp+248]
adcx rsi, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+256]
adcx r8, r13
adox rcx, r14
mulx r14, r13, QWORD PTR [rsp+264]
adcx rcx, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+272]
adcx rbp, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+280]
adcx rax, r13
adox r12, r14
adc r12, 0
shrd r11, rsi, 51
shrd rsi, r8, 51
shrd r8, rcx, 51
shrd rcx, rbp, 51
shrd rbp, rax, 51
shrd rax, r12, 51
sar r12, 51
sub r11, QWORD PTR [rsp+432]
sbb rsi, QWORD PTR [rsp+440]
sbb r8, QWORD PTR [rsp+448]
sbb rcx, QWORD PTR [rsp+456]
sbb rbp, QWORD PTR [rsp+464]
sbb rax, QWORD PTR [rsp+472]
sbb r12, QWORD PTR [rsp+480]
sub r11, QWORD PTR [rsp+488]
sbb rsi, QWORD PTR [rsp+496]
sbb r8, QWORD PTR [rsp+504]
sbb rcx, QWORD PTR [rsp+512]
sbb rbp, QWORD PTR [rsp+520]
sbb rax, QWORD PTR [rsp+528]
sbb r12, QWORD PTR [rsp+536]
mov QWORD PTR [rsp+744], r11
mov QWORD PTR [rsp+752], rsi
mov QWORD PTR [rsp+760], r8
mov QWORD PTR [rsp+768], rcx
mov QWORD PTR [rsp+776], rbp
mov QWORD PTR [rsp+784], rax
mov QWORD PTR [rsp+792], r12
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
mov rdx, r12
mulx r9, r13, QWORD PTR [rsp+576]
mov r14, QWORD PTR [rsp+584]
imul r14, rdx
add r9, r14
mov rdx, r15
mulx rax, r11, QWORD PTR [rsp+632]
mov r14, QWORD PTR [rsp+640]
imul r14, rdx
add rax, r14
add r13, r11
adc r9, rax
shrd r13, r9, 51
mov r14, QWORD PTR [rsp+576]
add r14, QWORD PTR [rsp+632]
sub r13, r14
mov rdx, rcx
mulx r9, r8, QWORD PTR [rsp+576]
mov r14, QWORD PTR [rsp+584]
imul r14, rdx
add r9, r14
mov rdx, rsi
mulx rax, r11, QWORD PTR [rsp+632]
mov r14, QWORD PTR [rsp+640]
imul r14, rdx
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
mov rdx, QWORD PTR [rsp+208]
mulx rbx, rsi, QWORD PTR [rsp+576]
mulx r8, r13, QWORD PTR [rsp+584]
add rbx, r13
mulx rbp, r13, QWORD PTR [rsp+592]
adc r8, r13
mulx rdi, r13, QWORD PTR [rsp+600]
adc rbp, r13
mulx rax, r13, QWORD PTR [rsp+608]
adc rdi, r13
mulx r12, r13, QWORD PTR [rsp+616]
adc rax, r13
mulx r14, r13, QWORD PTR [rsp+624]
adc r12, r13
mov rdx, QWORD PTR [rsp+216]
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+632]
adcx rsi, r13
adox rbx, r14
mulx r14, r13, QWORD PTR [rsp+640]
adcx rbx, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+648]
adcx r8, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+656]
adcx rbp, r13
adox rdi, r14
mulx r14, r13, QWORD PTR [rsp+664]
adcx rdi, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+672]
adcx rax, r13
adox r12, r14
mulx r14, r13, QWORD PTR [rsp+680]
adcx r12, r13
shrd rsi, rbx, 51
shrd rbx, r8, 51
shrd r8, rbp, 51
shrd rbp, rdi, 51
shrd rdi, rax, 51
shrd rax, r12, 51
sar r12, 51
sub rsi, QWORD PTR [rsp+576]
sbb rbx, QWORD PTR [rsp+584]
sbb r8, QWORD PTR [rsp+592]
sbb rbp, QWORD PTR [rsp+600]
sbb rdi, QWORD PTR [rsp+608]
sbb rax, QWORD PTR [rsp+616]
sbb r12, QWORD PTR [rsp+624]
sub rsi, QWORD PTR [rsp+632]
sbb rbx, QWORD PTR [rsp+640]
sbb r8, QWORD PTR [rsp+648]
sbb rbp, QWORD PTR [rsp+656]
sbb rdi, QWORD PTR [rsp+664]
sbb rax, QWORD PTR [rsp+672]
sbb r12, QWORD PTR [rsp+680]
mov QWORD PTR [rsp+320], rsi
mov QWORD PTR [rsp+328], rbx
mov QWORD PTR [rsp+336], r8
mov QWORD PTR [rsp+344], rbp
mov QWORD PTR [rsp+352], rdi
mov QWORD PTR [rsp+360], rax
mov QWORD PTR [rsp+368], r12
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
mov rdx, QWORD PTR [rsp+224]
mulx r8, r11, QWORD PTR [rsp+576]
mulx rbx, r13, QWORD PTR [rsp+584]
add r8, r13
mulx rcx, r13, QWORD PTR [rsp+592]
adc rbx, r13
mulx rdi, r13, QWORD PTR [rsp+600]
adc rcx, r13
mulx rax, r13, QWORD PTR [rsp+608]
adc rdi, r13
mulx r12, r13, QWORD PTR [rsp+616]
adc rax, r13
mulx r14, r13, QWORD PTR [rsp+624]
adc r12, r13
mov rdx, QWORD PTR [rsp+232]
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+632]
adcx r11, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+640]
adcx r8, r13
adox rbx, r14
mulx r14, r13, QWORD PTR [rsp+648]
adcx rbx, r13
adox rcx, r14
mulx r14, r13, QWORD PTR [rsp+656]
adcx rcx, r13
adox rdi, r14
mulx r14, r13, QWORD PTR [rsp+664]
adcx rdi, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+672]
adcx rax, r13
adox r12, r14
mulx r14, r13, QWORD PTR [rsp+680]
adcx r12, r13
shrd r11, r8, 51
shrd r8, rbx, 51
shrd rbx, rcx, 51
shrd rcx, rdi, 51
shrd rdi, rax, 51
shrd rax, r12, 51
sar r12, 51
sub r11, QWORD PTR [rsp+576]
sbb r8, QWORD PTR [rsp+584]
sbb rbx, QWORD PTR [rsp+592]
sbb rcx, QWORD PTR [rsp+600]
sbb rdi, QWORD PTR [rsp+608]
sbb rax, QWORD PTR [rsp+616]
sbb r12, QWORD PTR [rsp+624]
sub r11, QWORD PTR [rsp+632]
sbb r8, QWORD PTR [rsp+640]
sbb rbx, QWORD PTR [rsp+648]
sbb rcx, QWORD PTR [rsp+656]
sbb rdi, QWORD PTR [rsp+664]
sbb rax, QWORD PTR [rsp+672]
sbb r12, QWORD PTR [rsp+680]
mov QWORD PTR [rsp+376], r11
mov QWORD PTR [rsp+384], r8
mov QWORD PTR [rsp+392], rbx
mov QWORD PTR [rsp+400], rcx
mov QWORD PTR [rsp+408], rdi
mov QWORD PTR [rsp+416], rax
mov QWORD PTR [rsp+424], r12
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
mov rdx, QWORD PTR [rsp+208]
mulx r8, rdi, QWORD PTR [rsp+688]
mulx rsi, r13, QWORD PTR [rsp+696]
add r8, r13
mulx rbx, r13, QWORD PTR [rsp+704]
adc rsi, r13
mulx rbp, r13, QWORD PTR [rsp+712]
adc rbx, r13
mulx rax, r13, QWORD PTR [rsp+720]
adc rbp, r13
mulx r12, r13, QWORD PTR [rsp+728]
adc rax, r13
mulx r14, r13, QWORD PTR [rsp+736]
adc r12, r13
mov rdx, QWORD PTR [rsp+216]
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+744]
adcx rdi, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+752]
adcx r8, r13
adox rsi, r14
mulx r14, r13, QWORD PTR [rsp+760]
adcx rsi, r13
adox rbx, r14
mulx r14, r13, QWORD PTR [rsp+768]
adcx rbx, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+776]
adcx rbp, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+784]
adcx rax, r13
adox r12, r14
mulx r14, r13, QWORD PTR [rsp+792]
adcx r12, r13
mov r14, rdi
imul r14, QWORD PTR [rsp+64]
shl r14, 13
shr r14, 13
mov rdx, r14
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+240]
adcx rdi, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+248]
adcx r8, r13
adox rsi, r14
mulx r14, r13, QWORD PTR [rsp+256]
adcx rsi, r13
adox rbx, r14
mulx r14, r13, QWORD PTR [rsp+264]
adcx rbx, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+272]
adcx rbp, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+280]
adcx rax, r13
adox r12, r14
adc r12, 0
shrd rdi, r8, 51
shrd r8, rsi, 51
shrd rsi, rbx, 51
shrd rbx, rbp, 51
shrd rbp, rax, 51
shrd rax, r12, 51
sar r12, 51
sub rdi, QWORD PTR [rsp+688]
sbb r8, QWORD PTR [rsp+696]
sbb rsi, QWORD PTR [rsp+704]
sbb rbx, QWORD PTR [rsp+712]
sbb rbp, QWORD PTR [rsp+720]
sbb rax, QWORD PTR [rsp+728]
sbb r12, QWORD PTR [rsp+736]
sub rdi, QWORD PTR [rsp+744]
sbb r8, QWORD PTR [rsp+752]
sbb rsi, QWORD PTR [rsp+760]
sbb rbx, QWORD PTR [rsp+768]
sbb rbp, QWORD PTR [rsp+776]
sbb rax, QWORD PTR [rsp+784]
sbb r12, QWORD PTR [rsp+792]
mov QWORD PTR [rsp+432], rdi
mov QWORD PTR [rsp+440], r8
mov QWORD PTR [rsp+448], rsi
mov QWORD PTR [rsp+456], rbx
mov QWORD PTR [rsp+464], rbp
mov QWORD PTR [rsp+472], rax
mov QWORD PTR [rsp+480], r12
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
mov rdx, QWORD PTR [rsp+224]
mulx rsi, r11, QWORD PTR [rsp+688]
mulx r8, r13, QWORD PTR [rsp+696]
add rsi, r13
mulx rcx, r13, QWORD PTR [rsp+704]
adc r8, r13
mulx rbp, r13, QWORD PTR [rsp+712]
adc rcx, r13
mulx rax, r13, QWORD PTR [rsp+720]
adc rbp, r13
mulx r12, r13, QWORD PTR [rsp+728]
adc rax, r13
mulx r14, r13, QWORD PTR [rsp+736]
adc r12, r13
mov rdx, QWORD PTR [rsp+232]
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+744]
adcx r11, r13
adox rsi, r14
mulx r14, r13, QWORD PTR [rsp+752]
adcx rsi, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+760]
adcx r8, r13
adox rcx, r14
mulx r14, r13, QWORD PTR [rsp+768]
adcx rcx, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+776]
adcx rbp, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+784]
adcx rax, r13
adox r12, r14
mulx r14, r13, QWORD PTR [rsp+792]
adcx r12, r13
mov r14, r11
imul r14, QWORD PTR [rsp+64]
shl r14, 13
shr r14, 13
mov rdx, r14
xor r13, r13
mulx r14, r13, QWORD PTR [rsp+240]
adcx r11, r13
adox rsi, r14
mulx r14, r13, QWORD PTR [rsp+248]
adcx rsi, r13
adox r8, r14
mulx r14, r13, QWORD PTR [rsp+256]
adcx r8, r13
adox rcx, r14
mulx r14, r13, QWORD PTR [rsp+264]
adcx rcx, r13
adox rbp, r14
mulx r14, r13, QWORD PTR [rsp+272]
adcx rbp, r13
adox rax, r14
mulx r14, r13, QWORD PTR [rsp+280]
adcx rax, r13
adox r12, r14
adc r12, 0
shrd r11, rsi, 51
shrd rsi, r8, 51
shrd r8, rcx, 51
shrd rcx, rbp, 51
shrd rbp, rax, 51
shrd rax, r12, 51
sar r12, 51
sub r11, QWORD PTR [rsp+688]
sbb rsi, QWORD PTR [rsp+696]
sbb r8, QWORD PTR [rsp+704]
sbb rcx, QWORD PTR [rsp+712]
sbb rbp, QWORD PTR [rsp+720]
sbb rax, QWORD PTR [rsp+728]
sbb r12, QWORD PTR [rsp+736]
sub r11, QWORD PTR [rsp+744]
sbb rsi, QWORD PTR [rsp+752]
sbb r8, QWORD PTR [rsp+760]
sbb rcx, QWORD PTR [rsp+768]
sbb rbp, QWORD PTR [rsp+776]
sbb rax, QWORD PTR [rsp+784]
sbb r12, QWORD PTR [rsp+792]
mov QWORD PTR [rsp+488], r11
mov QWORD PTR [rsp+496], rsi
mov QWORD PTR [rsp+504], r8
mov QWORD PTR [rsp+512], rcx
mov QWORD PTR [rsp+520], rbp
mov QWORD PTR [rsp+528], rax
mov QWORD PTR [rsp+536], r12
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
mov rdx, r12
mulx r9, r13, QWORD PTR [rsp+320]
mov r14, QWORD PTR [rsp+328]
imul r14, rdx
add r9, r14
mov rdx, r15
mulx rax, r11, QWORD PTR [rsp+376]
mov r14, QWORD PTR [rsp+384]
imul r14, rdx
add rax, r14
add r13, r11
adc r9, rax
shrd r13, r9, 51
mov r14, QWORD PTR [rsp+320]
add r14, QWORD PTR [rsp+376]
sub r13, r14
mov rdx, rcx
mulx r9, r8, QWORD PTR [rsp+320]
mov r14, QWORD PTR [rsp+328]
imul r14, rdx
add r9, r14
mov rdx, rsi
mulx rax, r11, QWORD PTR [rsp+376]
mov r14, QWORD PTR [rsp+384]
imul r14, rdx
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
mov rdx, QWORD PTR [rsp+208]
mulx rbx, rax, QWORD PTR [rsp+320]
mulx rbp, rdi, QWORD PTR [rsp+328]
add rbx, rdi
mulx rcx, rdi, QWORD PTR [rsp+336]
adc rbp, rdi
mulx r11, rdi, QWORD PTR [rsp+344]
adc rcx, rdi
mulx rsi, rdi, QWORD PTR [rsp+352]
adc r11, rdi
mulx r8, rdi, QWORD PTR [rsp+360]
adc rsi, rdi
mulx r12, rdi, QWORD PTR [rsp+368]
adc r8, rdi
mov rdx, QWORD PTR [rsp+216]
xor rdi, rdi
mulx r12, rdi, QWORD PTR [rsp+376]
adcx rax, rdi
adox rbx, r12
mulx r12, rdi, QWORD PTR [rsp+384]
adcx rbx, rdi
adox rbp, r12
mulx r12, rdi, QWORD PTR [rsp+392]
adcx rbp, rdi
adox rcx, r12
mulx r12, rdi, QWORD PTR [rsp+400]
adcx rcx, rdi
adox r11, r12
mulx r12, rdi, QWORD PTR [rsp+408]
adcx r11, rdi
adox rsi, r12
mulx r12, rdi, QWORD PTR [rsp+416]
adcx rsi, rdi
adox r8, r12
mulx r12, rdi, QWORD PTR [rsp+424]
adcx r8, rdi
shrd rax, rbx, 51
shrd rbx, rbp, 51
shrd rbp, rcx, 51
shrd rcx, r11, 51
shrd r11, rsi, 51
shrd rsi, r8, 51
sar r8, 51
sub rax, QWORD PTR [rsp+320]
sbb rbx, QWORD PTR [rsp+328]
sbb rbp, QWORD PTR [rsp+336]
sbb rcx, QWORD PTR [rsp+344]
sbb r11, QWORD PTR [rsp+352]
sbb rsi, QWORD PTR [rsp+360]
sbb r8, QWORD PTR [rsp+368]
sub rax, QWORD PTR [rsp+376]
sbb rbx, QWORD PTR [rsp+384]
sbb rbp, QWORD PTR [rsp+392]
sbb rcx, QWORD PTR [rsp+400]
sbb r11, QWORD PTR [rsp+408]
sbb rsi, QWORD PTR [rsp+416]
sbb r8, QWORD PTR [rsp+424]
mov QWORD PTR [rsp+576], rax
mov QWORD PTR [rsp+584], rbx
mov QWORD PTR [rsp+592], rbp
mov QWORD PTR [rsp+600], rcx
mov QWORD PTR [rsp+608], r11
mov QWORD PTR [rsp+616], rsi
mov QWORD PTR [rsp+624], r8
mov rdx, QWORD PTR [rsp+208]
mulx rbx, rax, QWORD PTR [rsp+432]
mulx rbp, rdi, QWORD PTR [rsp+440]
add rbx, rdi
mulx rcx, rdi, QWORD PTR [rsp+448]
adc rbp, rdi
mulx r11, rdi, QWORD PTR [rsp+456]
adc rcx, rdi
mulx rsi, rdi, QWORD PTR [rsp+464]
adc r11, rdi
mulx r8, rdi, QWORD PTR [rsp+472]
adc rsi, rdi
mulx r12, rdi, QWORD PTR [rsp+480]
adc r8, rdi
mov rdx, QWORD PTR [rsp+216]
xor rdi, rdi
mulx r12, rdi, QWORD PTR [rsp+488]
adcx rax, rdi
adox rbx, r12
mulx r12, rdi, QWORD PTR [rsp+496]
adcx rbx, rdi
adox rbp, r12
mulx r12, rdi, QWORD PTR [rsp+504]
adcx rbp, rdi
adox rcx, r12
mulx r12, rdi, QWORD PTR [rsp+512]
adcx rcx, rdi
adox r11, r12
mulx r12, rdi, QWORD PTR [rsp+520]
adcx r11, rdi
adox rsi, r12
mulx r12, rdi, QWORD PTR [rsp+528]
adcx rsi, rdi
adox r8, r12
mulx r12, rdi, QWORD PTR [rsp+536]
adcx r8, rdi
mov r12, rax
imul r12, QWORD PTR [rsp+64]
shl r12, 13
shr r12, 13
mov rdx, r12
xor rdi, rdi
mulx r12, rdi, QWORD PTR [rsp+240]
adcx rax, rdi
adox rbx, r12
mulx r12, rdi, QWORD PTR [rsp+248]
adcx rbx, rdi
adox rbp, r12
mulx r12, rdi, QWORD PTR [rsp+256]
adcx rbp, rdi
adox rcx, r12
mulx r12, rdi, QWORD PTR [rsp+264]
adcx rcx, rdi
adox r11, r12
mulx r12, rdi, QWORD PTR [rsp+272]
adcx r11, rdi
adox rsi, r12
mulx r12, rdi, QWORD PTR [rsp+280]
adcx rsi, rdi
adox r8, r12
adc r8, 0
shrd rax, rbx, 51
shrd rbx, rbp, 51
shrd rbp, rcx, 51
shrd rcx, r11, 51
shrd r11, rsi, 51
shrd rsi, r8, 51
sar r8, 51
sub rax, QWORD PTR [rsp+432]
sbb rbx, QWORD PTR [rsp+440]
sbb rbp, QWORD PTR [rsp+448]
sbb rcx, QWORD PTR [rsp+456]
sbb r11, QWORD PTR [rsp+464]
sbb rsi, QWORD PTR [rsp+472]
sbb r8, QWORD PTR [rsp+480]
sub rax, QWORD PTR [rsp+488]
sbb rbx, QWORD PTR [rsp+496]
sbb rbp, QWORD PTR [rsp+504]
sbb rcx, QWORD PTR [rsp+512]
sbb r11, QWORD PTR [rsp+520]
sbb rsi, QWORD PTR [rsp+528]
sbb r8, QWORD PTR [rsp+536]
mov QWORD PTR [rsp+688], rax
mov QWORD PTR [rsp+696], rbx
mov QWORD PTR [rsp+704], rbp
mov QWORD PTR [rsp+712], rcx
mov QWORD PTR [rsp+720], r11
mov QWORD PTR [rsp+728], rsi
mov QWORD PTR [rsp+736], r8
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
mov rdx, r8
imul rdx, QWORD PTR [rdi+4048]
xor r15d, r15d
mulx rcx, rax, QWORD PTR [rdi+880]
adcx r8, rax
adox r9, rcx
mulx rcx, rax, QWORD PTR [rdi+888]
adcx r9, rax
adox r10, rcx
mulx rcx, rax, QWORD PTR [rdi+896]
adcx r10, rax
adox r11, rcx
mulx rcx, rax, QWORD PTR [rdi+904]
adcx r11, rax
adox r12, rcx
mulx rcx, rax, QWORD PTR [rdi+912]
adcx r12, rax
adox r13, rcx
mulx rcx, rax, QWORD PTR [rdi+920]
adcx r13, rax
adox r14, rcx
mov eax, 0
adcx r14, rax
adox r15, rax
adcx r15, rax
mov rdx, r9
imul rdx, QWORD PTR [rdi+4048]
and edx, 0x7ff
xor eax, eax
mulx rcx, rax, QWORD PTR [rdi+880]
adcx r9, rax
adox r10, rcx
mulx rcx, rax, QWORD PTR [rdi+888]
adcx r10, rax
adox r11, rcx
mulx rcx, rax, QWORD PTR [rdi+896]
adcx r11, rax
adox r12, rcx
mulx rcx, rax, QWORD PTR [rdi+904]
adcx r12, rax
adox r13, rcx
mulx rcx, rax, QWORD PTR [rdi+912]
adcx r13, rax
adox r14, rcx
mulx rcx, rax, QWORD PTR [rdi+920]
adcx r14, rax
adox r15, rcx
mov eax, 0
adcx r15, rax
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
