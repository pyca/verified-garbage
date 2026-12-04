.intel_syntax noprefix
.p2align 6
.globl vg_p384_setup
vg_p384_setup:
mov QWORD PTR [r8], rbx
mov QWORD PTR [r8+8], rbp
mov QWORD PTR [r8+16], r12
mov QWORD PTR [r8+24], r13
mov QWORD PTR [r8+32], r14
mov QWORD PTR [r8+40], r15
mov r14, rdi
mov rdi, r8
mov rax, QWORD PTR [rcx+40]
bswap rax
mov QWORD PTR [rdi+1552], rax
mov rax, QWORD PTR [rcx+32]
bswap rax
mov QWORD PTR [rdi+1560], rax
mov rax, QWORD PTR [rcx+24]
bswap rax
mov QWORD PTR [rdi+1568], rax
mov rax, QWORD PTR [rcx+16]
bswap rax
mov QWORD PTR [rdi+1576], rax
mov rax, QWORD PTR [rcx+8]
bswap rax
mov QWORD PTR [rdi+1584], rax
mov rax, QWORD PTR [rcx]
bswap rax
mov QWORD PTR [rdi+1592], rax
mov rax, QWORD PTR [rsi+40]
bswap rax
mov QWORD PTR [rdi+1600], rax
mov rax, QWORD PTR [rsi+32]
bswap rax
mov QWORD PTR [rdi+1608], rax
mov rax, QWORD PTR [rsi+24]
bswap rax
mov QWORD PTR [rdi+1616], rax
mov rax, QWORD PTR [rsi+16]
bswap rax
mov QWORD PTR [rdi+1624], rax
mov rax, QWORD PTR [rsi+8]
bswap rax
mov QWORD PTR [rdi+1632], rax
mov rax, QWORD PTR [rsi]
bswap rax
mov QWORD PTR [rdi+1640], rax
mov rax, QWORD PTR [rdx+40]
bswap rax
mov QWORD PTR [rdi+1648], rax
mov rax, QWORD PTR [rdx+32]
bswap rax
mov QWORD PTR [rdi+1656], rax
mov rax, QWORD PTR [rdx+24]
bswap rax
mov QWORD PTR [rdi+1664], rax
mov rax, QWORD PTR [rdx+16]
bswap rax
mov QWORD PTR [rdi+1672], rax
mov rax, QWORD PTR [rdx+8]
bswap rax
mov QWORD PTR [rdi+1680], rax
mov rax, QWORD PTR [rdx]
bswap rax
mov QWORD PTR [rdi+1688], rax
mov eax, -1
mov QWORD PTR [rdi+64], rax
movabs rax, -4294967296
mov QWORD PTR [rdi+72], rax
mov rax, -2
mov QWORD PTR [rdi+80], rax
mov rax, -1
mov QWORD PTR [rdi+88], rax
mov QWORD PTR [rdi+96], rax
mov QWORD PTR [rdi+104], rax
movabs rax, -1374695839762142861
mov QWORD PTR [rdi+112], rax
movabs rax, 6348401684107011962
mov QWORD PTR [rdi+120], rax
movabs rax, -4079331616924160545
mov QWORD PTR [rdi+128], rax
mov rax, -1
mov QWORD PTR [rdi+136], rax
mov QWORD PTR [rdi+144], rax
mov QWORD PTR [rdi+152], rax
xor eax, eax
mov QWORD PTR [rdi+208], rax
mov QWORD PTR [rdi+216], rax
mov QWORD PTR [rdi+224], rax
mov QWORD PTR [rdi+232], rax
mov QWORD PTR [rdi+240], rax
mov QWORD PTR [rdi+248], rax
mov eax, 1
mov QWORD PTR [rdi+256], rax
xor eax, eax
mov QWORD PTR [rdi+264], rax
mov QWORD PTR [rdi+272], rax
mov QWORD PTR [rdi+280], rax
mov QWORD PTR [rdi+288], rax
mov QWORD PTR [rdi+296], rax
movabs rax, -4294967295
mov QWORD PTR [rdi+304], rax
mov eax, -1
mov QWORD PTR [rdi+312], rax
mov eax, 1
mov QWORD PTR [rdi+320], rax
xor eax, eax
mov QWORD PTR [rdi+328], rax
mov QWORD PTR [rdi+336], rax
mov QWORD PTR [rdi+344], rax
movabs rax, 17179869180
mov QWORD PTR [rdi+352], rax
movabs rax, -17179869184
mov QWORD PTR [rdi+360], rax
mov rax, -5
mov QWORD PTR [rdi+368], rax
mov rax, -1
mov QWORD PTR [rdi+376], rax
mov QWORD PTR [rdi+384], rax
mov QWORD PTR [rdi+392], rax
movabs rax, 1744187536785508710
mov QWORD PTR [rdi+400], rax
movabs rax, -1910360172469643068
mov QWORD PTR [rdi+408], rax
movabs rax, 7482275382463301262
mov QWORD PTR [rdi+416], rax
movabs rax, -6222316845941481305
mov QWORD PTR [rdi+424], rax
movabs rax, 2486380466413134270
mov QWORD PTR [rdi+432], rax
movabs rax, 7428744631655809005
mov QWORD PTR [rdi+440], rax
movabs rax, 4454189113653900584
mov QWORD PTR [rdi+448], rax
movabs rax, 2369870743683386936
mov QWORD PTR [rdi+456], rax
movabs rax, -8674993926805172882
mov QWORD PTR [rdi+464], rax
movabs rax, 7229551204834152191
mov QWORD PTR [rdi+472], rax
movabs rax, -9137813387582972373
mov QWORD PTR [rdi+480], rax
movabs rax, 5564951339003155731
mov QWORD PTR [rdi+488], rax
movabs rax, 2523209505731486974
mov QWORD PTR [rdi+496], rax
movabs rax, -6791524172683761236
mov QWORD PTR [rdi+504], rax
movabs rax, -8381788974133039024
mov QWORD PTR [rdi+512], rax
movabs rax, -4124362564652695591
mov QWORD PTR [rdi+520], rax
movabs rax, -2485984631113275328
mov QWORD PTR [rdi+528], rax
movabs rax, 3132442392059561449
mov QWORD PTR [rdi+536], rax
movabs rax, 3256554584917936553
mov QWORD PTR [rdi+544], rax
movabs rax, -54744796168018919
mov QWORD PTR [rdi+552], rax
movabs rax, -4882385527837808313
mov QWORD PTR [rdi+560], rax
movabs rax, -3166794598585787195
mov QWORD PTR [rdi+568], rax
movabs rax, 4589268600508278933
mov QWORD PTR [rdi+576], rax
movabs rax, 902107514168524577
mov QWORD PTR [rdi+584], rax
movabs rax, 1374695839762142861
mov QWORD PTR [rdi+592], rax
movabs rax, -6348401684107011963
mov QWORD PTR [rdi+600], rax
movabs rax, 4079331616924160544
mov QWORD PTR [rdi+608], rax
xor eax, eax
mov QWORD PTR [rdi+616], rax
mov QWORD PTR [rdi+624], rax
mov QWORD PTR [rdi+632], rax
xor eax, eax
mov QWORD PTR [rdi+736], rax
mov QWORD PTR [rdi+744], rax
mov QWORD PTR [rdi+752], rax
mov QWORD PTR [rdi+760], rax
mov QWORD PTR [rdi+768], rax
mov QWORD PTR [rdi+776], rax
movabs rax, -4294967295
mov QWORD PTR [rdi+784], rax
mov eax, -1
mov QWORD PTR [rdi+792], rax
mov eax, 1
mov QWORD PTR [rdi+800], rax
xor eax, eax
mov QWORD PTR [rdi+808], rax
mov QWORD PTR [rdi+816], rax
mov QWORD PTR [rdi+824], rax
xor eax, eax
mov QWORD PTR [rdi+832], rax
mov QWORD PTR [rdi+840], rax
mov QWORD PTR [rdi+848], rax
mov QWORD PTR [rdi+856], rax
mov QWORD PTR [rdi+864], rax
mov QWORD PTR [rdi+872], rax
mov rax, -1
mov QWORD PTR [rdi+2176], rax
mov rsi, r14
ret
.p2align 6
.globl vg_p384_peer
vg_p384_peer:
movabs rax, -8589934591
mov QWORD PTR [rdi+1936], rax
movabs rax, 8589934592
mov QWORD PTR [rdi+1944], rax
movabs rax, -8589934592
mov QWORD PTR [rdi+1952], rax
movabs rax, 8589934592
mov QWORD PTR [rdi+1960], rax
mov eax, 1
mov QWORD PTR [rdi+1968], rax
xor eax, eax
mov QWORD PTR [rdi+1976], rax
movabs rax, 581395848458481100
mov QWORD PTR [rdi+1984], rax
movabs rax, -636786727019859220
mov QWORD PTR [rdi+1992], rax
movabs rax, 8643006485390950958
mov QWORD PTR [rdi+2000], rax
movabs rax, -2074105615313827102
mov QWORD PTR [rdi+2008], rax
movabs rax, -5320121202432139116
mov QWORD PTR [rdi+2016], rax
movabs rax, -3672666480684580871
mov QWORD PTR [rdi+2024], rax
mov rdx, r9
add rdx, 49
mov rax, QWORD PTR [rdx+40]
bswap rax
mov QWORD PTR [rdi+1792], rax
mov rax, QWORD PTR [rdx+32]
bswap rax
mov QWORD PTR [rdi+1800], rax
mov rax, QWORD PTR [rdx+24]
bswap rax
mov QWORD PTR [rdi+1808], rax
mov rax, QWORD PTR [rdx+16]
bswap rax
mov QWORD PTR [rdi+1816], rax
mov rax, QWORD PTR [rdx+8]
bswap rax
mov QWORD PTR [rdi+1824], rax
mov rax, QWORD PTR [rdx]
bswap rax
mov QWORD PTR [rdi+1832], rax
movzx edx, BYTE PTR [r9]
xor rdx, 4
cmp rdx, 1
sbb rdx, rdx
mov rax, QWORD PTR [rdi+2176]
and rax, rdx
mov QWORD PTR [rdi+2176], rax
ret
.p2align 6
.globl vg_p384_check_point_adx
vg_p384_check_point_adx:
movq xmm0, rbx
movq xmm1, rbp
movq xmm2, r12
movq xmm3, r13
movq xmm4, r14
movq xmm5, r15
mov rdx, QWORD PTR [rdi+1648]
sub rdx, QWORD PTR [rdi+64]
mov rdx, QWORD PTR [rdi+1656]
sbb rdx, QWORD PTR [rdi+72]
mov rdx, QWORD PTR [rdi+1664]
sbb rdx, QWORD PTR [rdi+80]
mov rdx, QWORD PTR [rdi+1672]
sbb rdx, QWORD PTR [rdi+88]
mov rdx, QWORD PTR [rdi+1680]
sbb rdx, QWORD PTR [rdi+96]
mov rdx, QWORD PTR [rdi+1688]
sbb rdx, QWORD PTR [rdi+104]
sbb rax, rax
mov rdx, rax
mov rax, QWORD PTR [rdi+2176]
and rax, rdx
mov QWORD PTR [rdi+2176], rax
mov rdx, QWORD PTR [rdi+1792]
sub rdx, QWORD PTR [rdi+64]
mov rdx, QWORD PTR [rdi+1800]
sbb rdx, QWORD PTR [rdi+72]
mov rdx, QWORD PTR [rdi+1808]
sbb rdx, QWORD PTR [rdi+80]
mov rdx, QWORD PTR [rdi+1816]
sbb rdx, QWORD PTR [rdi+88]
mov rdx, QWORD PTR [rdi+1824]
sbb rdx, QWORD PTR [rdi+96]
mov rdx, QWORD PTR [rdi+1832]
sbb rdx, QWORD PTR [rdi+104]
sbb rax, rax
mov rdx, rax
mov rax, QWORD PTR [rdi+2176]
and rax, rdx
mov QWORD PTR [rdi+2176], rax
mov rdx, QWORD PTR [rdi+1648]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1936]
mulx r10, rax, QWORD PTR [rdi+1944]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1952]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1960]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1968]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1976]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1656]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1664]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1672]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1680]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1688]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1696], r14
mov QWORD PTR [rdi+1704], r15
mov QWORD PTR [rdi+1712], r8
mov QWORD PTR [rdi+1720], r9
mov QWORD PTR [rdi+1728], r10
mov QWORD PTR [rdi+1736], r11
mov rdx, QWORD PTR [rdi+1792]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1936]
mulx r10, rax, QWORD PTR [rdi+1944]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1952]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1960]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1968]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1976]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1800]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1808]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1816]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1824]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1832]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1936]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1944]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1952]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1960]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1968]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1976]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1744], r14
mov QWORD PTR [rdi+1752], r15
mov QWORD PTR [rdi+1760], r8
mov QWORD PTR [rdi+1768], r9
mov QWORD PTR [rdi+1776], r10
mov QWORD PTR [rdi+1784], r11
mov rdx, QWORD PTR [rdi+1744]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1752]
mulx r10, rax, QWORD PTR [rdi+1760]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1768]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1776]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1784]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1752]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1760]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1768]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1776]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1784]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1760]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1768]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1776]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1784]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1768]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1776]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1784]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1776]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1784]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1744]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1752]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1760]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1768]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1776]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1784]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1840], r13
mov QWORD PTR [rdi+1848], r14
mov QWORD PTR [rdi+1856], r15
mov QWORD PTR [rdi+1864], r8
mov QWORD PTR [rdi+1872], r9
mov QWORD PTR [rdi+1880], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1840]
adc r14, QWORD PTR [rdi+1848]
adc r15, QWORD PTR [rdi+1856]
adc r10, QWORD PTR [rdi+1864]
adc r11, QWORD PTR [rdi+1872]
adc r12, QWORD PTR [rdi+1880]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1840], r13
mov QWORD PTR [rdi+1848], r14
mov QWORD PTR [rdi+1856], r15
mov QWORD PTR [rdi+1864], r10
mov QWORD PTR [rdi+1872], r11
mov QWORD PTR [rdi+1880], r12
mov rdx, QWORD PTR [rdi+1696]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1704]
mulx r10, rax, QWORD PTR [rdi+1712]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1720]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1728]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1736]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1704]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1736]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1712]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1736]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1720]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1736]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1728]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1736]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1696]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1704]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1712]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1720]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1728]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1736]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+2032], r13
mov QWORD PTR [rdi+2040], r14
mov QWORD PTR [rdi+2048], r15
mov QWORD PTR [rdi+2056], r8
mov QWORD PTR [rdi+2064], r9
mov QWORD PTR [rdi+2072], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+2032]
adc r14, QWORD PTR [rdi+2040]
adc r15, QWORD PTR [rdi+2048]
adc r10, QWORD PTR [rdi+2056]
adc r11, QWORD PTR [rdi+2064]
adc r12, QWORD PTR [rdi+2072]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+2032], r13
mov QWORD PTR [rdi+2040], r14
mov QWORD PTR [rdi+2048], r15
mov QWORD PTR [rdi+2056], r10
mov QWORD PTR [rdi+2064], r11
mov QWORD PTR [rdi+2072], r12
mov rdx, QWORD PTR [rdi+2032]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1696]
mulx r10, rax, QWORD PTR [rdi+1704]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1712]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1720]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1728]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1736]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+2040]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+2048]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+2056]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+2064]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+2072]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+2080], r14
mov QWORD PTR [rdi+2088], r15
mov QWORD PTR [rdi+2096], r8
mov QWORD PTR [rdi+2104], r9
mov QWORD PTR [rdi+2112], r10
mov QWORD PTR [rdi+2120], r11
mov rdx, QWORD PTR [rdi+352]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1696]
mulx r10, rax, QWORD PTR [rdi+1704]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1712]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1720]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1728]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1736]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+360]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+368]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+376]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+384]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+392]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+2032], r14
mov QWORD PTR [rdi+2040], r15
mov QWORD PTR [rdi+2048], r8
mov QWORD PTR [rdi+2056], r9
mov QWORD PTR [rdi+2064], r10
mov QWORD PTR [rdi+2072], r11
mov r8, QWORD PTR [rdi+2080]
mov r9, QWORD PTR [rdi+2088]
mov r10, QWORD PTR [rdi+2096]
mov r11, QWORD PTR [rdi+2104]
mov r12, QWORD PTR [rdi+2112]
mov r13, QWORD PTR [rdi+2120]
xor r14d, r14d
add r8, QWORD PTR [rdi+2032]
adc r9, QWORD PTR [rdi+2040]
adc r10, QWORD PTR [rdi+2048]
adc r11, QWORD PTR [rdi+2056]
adc r12, QWORD PTR [rdi+2064]
adc r13, QWORD PTR [rdi+2072]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1888], r8
mov QWORD PTR [rdi+1896], r9
mov QWORD PTR [rdi+1904], r10
mov QWORD PTR [rdi+1912], r11
mov QWORD PTR [rdi+1920], r12
mov QWORD PTR [rdi+1928], r13
mov r8, QWORD PTR [rdi+1888]
mov r9, QWORD PTR [rdi+1896]
mov r10, QWORD PTR [rdi+1904]
mov r11, QWORD PTR [rdi+1912]
mov r12, QWORD PTR [rdi+1920]
mov r13, QWORD PTR [rdi+1928]
xor r14d, r14d
add r8, QWORD PTR [rdi+1984]
adc r9, QWORD PTR [rdi+1992]
adc r10, QWORD PTR [rdi+2000]
adc r11, QWORD PTR [rdi+2008]
adc r12, QWORD PTR [rdi+2016]
adc r13, QWORD PTR [rdi+2024]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+2080], r8
mov QWORD PTR [rdi+2088], r9
mov QWORD PTR [rdi+2096], r10
mov QWORD PTR [rdi+2104], r11
mov QWORD PTR [rdi+2112], r12
mov QWORD PTR [rdi+2120], r13
mov r8, QWORD PTR [rdi+1840]
mov r9, QWORD PTR [rdi+1848]
mov r10, QWORD PTR [rdi+1856]
mov r11, QWORD PTR [rdi+1864]
mov r12, QWORD PTR [rdi+1872]
mov r13, QWORD PTR [rdi+1880]
sub r8, QWORD PTR [rdi+2080]
sbb r9, QWORD PTR [rdi+2088]
sbb r10, QWORD PTR [rdi+2096]
sbb r11, QWORD PTR [rdi+2104]
sbb r12, QWORD PTR [rdi+2112]
sbb r13, QWORD PTR [rdi+2120]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+2032], r8
mov QWORD PTR [rdi+2040], r9
mov QWORD PTR [rdi+2048], r10
mov QWORD PTR [rdi+2056], r11
mov QWORD PTR [rdi+2064], r12
mov QWORD PTR [rdi+2072], r13
mov rdx, QWORD PTR [rdi+2032]
or rdx, QWORD PTR [rdi+2040]
or rdx, QWORD PTR [rdi+2048]
or rdx, QWORD PTR [rdi+2056]
or rdx, QWORD PTR [rdi+2064]
or rdx, QWORD PTR [rdi+2072]
cmp rdx, 1
sbb rdx, rdx
mov rax, QWORD PTR [rdi+2176]
and rax, rdx
mov QWORD PTR [rdi+2176], rax
mov rcx, QWORD PTR [rdi+2176]
mov rax, QWORD PTR [rdi+448]
mov rdx, QWORD PTR [rdi+1696]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1888], rax
mov rax, QWORD PTR [rdi+456]
mov rdx, QWORD PTR [rdi+1704]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1896], rax
mov rax, QWORD PTR [rdi+464]
mov rdx, QWORD PTR [rdi+1712]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1904], rax
mov rax, QWORD PTR [rdi+472]
mov rdx, QWORD PTR [rdi+1720]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1912], rax
mov rax, QWORD PTR [rdi+480]
mov rdx, QWORD PTR [rdi+1728]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1920], rax
mov rax, QWORD PTR [rdi+488]
mov rdx, QWORD PTR [rdi+1736]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1928], rax
mov rax, QWORD PTR [rdi+496]
mov rdx, QWORD PTR [rdi+1744]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2128], rax
mov rax, QWORD PTR [rdi+504]
mov rdx, QWORD PTR [rdi+1752]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2136], rax
mov rax, QWORD PTR [rdi+512]
mov rdx, QWORD PTR [rdi+1760]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2144], rax
mov rax, QWORD PTR [rdi+520]
mov rdx, QWORD PTR [rdi+1768]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2152], rax
mov rax, QWORD PTR [rdi+528]
mov rdx, QWORD PTR [rdi+1776]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2160], rax
mov rax, QWORD PTR [rdi+536]
mov rdx, QWORD PTR [rdi+1784]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2168], rax
movq rbx, xmm0
movq rbp, xmm1
movq r12, xmm2
movq r13, xmm3
movq r14, xmm4
movq r15, xmm5
ret
.p2align 6
.globl vg_p384_mul_mod_n_adx
vg_p384_mul_mod_n_adx:
mov esi, esi
mov edx, edx
mov ecx, ecx
movq xmm0, rbx
movq xmm1, rbp
movq xmm2, r12
movq xmm3, r13
movq xmm4, r14
movq xmm5, r15
mov rbx, rdx
add rbx, rdi
add rcx, rdi
cmp rbx, rcx
movq xmm6, rsi
mov rsi, rcx
mov rax, QWORD PTR [rdi+4000]
movq xmm7, rax
mov rax, QWORD PTR [rdi+4008]
movq xmm8, rax
mov rax, QWORD PTR [rdi+4016]
movq xmm9, rax
mov rax, QWORD PTR [rdi+4024]
movq xmm10, rax
mov rax, QWORD PTR [rdi+4032]
movq xmm11, rax
mov rax, QWORD PTR [rdi+4040]
movq xmm12, rax
movabs rax, -1374695839762142861
mov QWORD PTR [rdi+4000], rax
movabs rax, 6348401684107011962
mov QWORD PTR [rdi+4008], rax
movabs rax, -4079331616924160545
mov QWORD PTR [rdi+4016], rax
mov rax, -1
mov QWORD PTR [rdi+4024], rax
mov QWORD PTR [rdi+4032], rax
mov QWORD PTR [rdi+4040], rax
xor r8d, r8d
xor r9d, r9d
xor r10d, r10d
xor r11d, r11d
xor r12d, r12d
xor r13d, r13d
xor r14d, r14d
xor r15d, r15d
mov rdx, QWORD PTR [rbx]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r13, rax
adcx r14, rcx
adox r14, rbp
adcx r15, rbp
adox r15, rbp
movabs rdx, 7986114184663260229
imul rdx, r8
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+4000]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+4008]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+4016]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+4024]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r13, rax
adcx r14, rcx
adox r14, rbp
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rbx+8]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 7986114184663260229
imul rdx, r9
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+4000]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+4008]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+4016]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+4024]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rbx+16]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 7986114184663260229
imul rdx, r10
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+4000]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+4008]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+4016]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4024]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
mov rdx, QWORD PTR [rbx+24]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 7986114184663260229
imul rdx, r11
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+4000]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+4008]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4016]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4024]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
mov rdx, QWORD PTR [rbx+32]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 7986114184663260229
imul rdx, r12
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+4000]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4008]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4016]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+4024]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
mov rdx, QWORD PTR [rbx+40]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 7986114184663260229
imul rdx, r13
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+4000]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4008]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+4016]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+4024]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
mov QWORD PTR [rdi+4048], r14
mov QWORD PTR [rdi+4056], r15
mov QWORD PTR [rdi+4064], r8
mov QWORD PTR [rdi+4072], r9
mov QWORD PTR [rdi+4080], r10
mov QWORD PTR [rdi+4088], r11
sub r14, QWORD PTR [rdi+4000]
sbb r15, QWORD PTR [rdi+4008]
sbb r8, QWORD PTR [rdi+4016]
sbb r9, QWORD PTR [rdi+4024]
sbb r10, QWORD PTR [rdi+4032]
sbb r11, QWORD PTR [rdi+4040]
sbb r12, 0
cmovb r14, QWORD PTR [rdi+4048]
cmovb r15, QWORD PTR [rdi+4056]
cmovb r8, QWORD PTR [rdi+4064]
cmovb r9, QWORD PTR [rdi+4072]
cmovb r10, QWORD PTR [rdi+4080]
cmovb r11, QWORD PTR [rdi+4088]
movq rsi, xmm6
add rsi, rdi
mov QWORD PTR [rsi], r14
mov QWORD PTR [rsi+8], r15
mov QWORD PTR [rsi+16], r8
mov QWORD PTR [rsi+24], r9
mov QWORD PTR [rsi+32], r10
mov QWORD PTR [rsi+40], r11
movq rax, xmm7
mov QWORD PTR [rdi+4000], rax
movq rax, xmm8
mov QWORD PTR [rdi+4008], rax
movq rax, xmm9
mov QWORD PTR [rdi+4016], rax
movq rax, xmm10
mov QWORD PTR [rdi+4024], rax
movq rax, xmm11
mov QWORD PTR [rdi+4032], rax
movq rax, xmm12
mov QWORD PTR [rdi+4040], rax
movq rbx, xmm0
movq rbp, xmm1
movq r12, xmm2
movq r13, xmm3
movq r14, xmm4
movq r15, xmm5
ret
.p2align 6
.globl vg_ecdsa_p384_verify_scalars_adx
vg_ecdsa_p384_verify_scalars_adx:
mov rdx, QWORD PTR [rdi+1552]
sub rdx, QWORD PTR [rdi+112]
mov rdx, QWORD PTR [rdi+1560]
sbb rdx, QWORD PTR [rdi+120]
mov rdx, QWORD PTR [rdi+1568]
sbb rdx, QWORD PTR [rdi+128]
mov rdx, QWORD PTR [rdi+1576]
sbb rdx, QWORD PTR [rdi+136]
mov rdx, QWORD PTR [rdi+1584]
sbb rdx, QWORD PTR [rdi+144]
mov rdx, QWORD PTR [rdi+1592]
sbb rdx, QWORD PTR [rdi+152]
sbb rax, rax
mov rbp, rax
mov rdx, QWORD PTR [rdi+1552]
or rdx, QWORD PTR [rdi+1560]
or rdx, QWORD PTR [rdi+1568]
or rdx, QWORD PTR [rdi+1576]
or rdx, QWORD PTR [rdi+1584]
or rdx, QWORD PTR [rdi+1592]
xor ecx, ecx
sub rcx, rdx
sbb rdx, rdx
and rdx, rbp
mov rax, QWORD PTR [rdi+2176]
and rax, rdx
mov QWORD PTR [rdi+2176], rax
mov rdx, QWORD PTR [rdi+1504]
sub rdx, QWORD PTR [rdi+112]
mov rdx, QWORD PTR [rdi+1512]
sbb rdx, QWORD PTR [rdi+120]
mov rdx, QWORD PTR [rdi+1520]
sbb rdx, QWORD PTR [rdi+128]
mov rdx, QWORD PTR [rdi+1528]
sbb rdx, QWORD PTR [rdi+136]
mov rdx, QWORD PTR [rdi+1536]
sbb rdx, QWORD PTR [rdi+144]
mov rdx, QWORD PTR [rdi+1544]
sbb rdx, QWORD PTR [rdi+152]
sbb rax, rax
mov rbp, rax
mov rdx, QWORD PTR [rdi+1504]
or rdx, QWORD PTR [rdi+1512]
or rdx, QWORD PTR [rdi+1520]
or rdx, QWORD PTR [rdi+1528]
or rdx, QWORD PTR [rdi+1536]
or rdx, QWORD PTR [rdi+1544]
xor ecx, ecx
sub rcx, rdx
sbb rdx, rdx
and rdx, rbp
mov rax, QWORD PTR [rdi+2176]
and rax, rdx
mov QWORD PTR [rdi+2176], rax
mov r12, rsi
mov esi, 1840
mov edx, 1504
mov ecx, 544
call vg_p384_mul_mod_n_adx
mov rsi, r12
ret
.p2align 6
.globl vg_inv6
vg_inv6:
movq xmm0, rbx
movq xmm1, rbp
movq xmm2, r12
movq xmm3, r13
movq xmm4, r14
movq xmm5, r15
mov r15, QWORD PTR [rdi+4048]
mov ebx, 1
mov r14d, 15
mov rax, QWORD PTR [rdi+880]
mov QWORD PTR [rdi+3400], rax
mov rax, QWORD PTR [rdi+888]
mov QWORD PTR [rdi+3408], rax
mov rax, QWORD PTR [rdi+896]
mov QWORD PTR [rdi+3416], rax
mov rax, QWORD PTR [rdi+904]
mov QWORD PTR [rdi+3424], rax
mov rax, QWORD PTR [rdi+912]
mov QWORD PTR [rdi+3432], rax
mov rax, QWORD PTR [rdi+920]
mov QWORD PTR [rdi+3440], rax
xor r8d, r8d
mov QWORD PTR [rdi+3448], r8
mov rax, QWORD PTR [rdi+928]
mov QWORD PTR [rdi+3456], rax
mov rax, QWORD PTR [rdi+936]
mov QWORD PTR [rdi+3464], rax
mov rax, QWORD PTR [rdi+944]
mov QWORD PTR [rdi+3472], rax
mov rax, QWORD PTR [rdi+952]
mov QWORD PTR [rdi+3480], rax
mov rax, QWORD PTR [rdi+960]
mov QWORD PTR [rdi+3488], rax
mov rax, QWORD PTR [rdi+968]
mov QWORD PTR [rdi+3496], rax
xor r8d, r8d
mov QWORD PTR [rdi+3504], r8
xor r8d, r8d
mov QWORD PTR [rdi+3512], r8
mov QWORD PTR [rdi+3520], r8
mov QWORD PTR [rdi+3528], r8
mov QWORD PTR [rdi+3536], r8
mov QWORD PTR [rdi+3544], r8
mov QWORD PTR [rdi+3552], r8
mov QWORD PTR [rdi+3560], r8
mov rax, QWORD PTR [rdi+1504]
mov QWORD PTR [rdi+3568], rax
mov rax, QWORD PTR [rdi+1512]
mov QWORD PTR [rdi+3576], rax
mov rax, QWORD PTR [rdi+1520]
mov QWORD PTR [rdi+3584], rax
mov rax, QWORD PTR [rdi+1528]
mov QWORD PTR [rdi+3592], rax
mov rax, QWORD PTR [rdi+1536]
mov QWORD PTR [rdi+3600], rax
mov rax, QWORD PTR [rdi+1544]
mov QWORD PTR [rdi+3608], rax
xor r8d, r8d
mov QWORD PTR [rdi+3616], r8
20:
mov rax, QWORD PTR [rdi+3400]
mov QWORD PTR [rdi+3736], rax
mov rax, QWORD PTR [rdi+3456]
mov QWORD PTR [rdi+3744], rax
xor rbx, -1
mov r8, QWORD PTR [rdi+3736]
and r8, 32767
movabs rax, 2147483648
add r8, rax
mov r13, QWORD PTR [rdi+3744]
and r13, 32767
movabs rax, 140737488355328
add r13, rax
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 63
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 62
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 61
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 60
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 59
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 58
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 57
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 56
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 55
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 54
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 53
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 52
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 51
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 50
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 49
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
mov rcx, r8
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
sub r8, 16384
mov rbp, r13
shr rbp, 47
sub rbp, 16384
shl r13, 17
shr r13, 48
sub r13, 16384
mov rax, QWORD PTR [rdi+3736]
mul r8
mov QWORD PTR [rdi+3752], rax
mov rax, QWORD PTR [rdi+3744]
mul rcx
add rax, QWORD PTR [rdi+3752]
shr rax, 15
mov QWORD PTR [rdi+3752], rax
mov rax, QWORD PTR [rdi+3736]
mul r13
mov QWORD PTR [rdi+3736], rax
mov rax, QWORD PTR [rdi+3744]
mul rbp
add rax, QWORD PTR [rdi+3736]
shr rax, 15
mov QWORD PTR [rdi+3744], rax
mov rax, QWORD PTR [rdi+3752]
mov QWORD PTR [rdi+3736], rax
mov r9, r8
mov r10, rcx
mov r11, r13
mov r12, rbp
mov r8, QWORD PTR [rdi+3736]
and r8, 32767
movabs rax, 2147483648
add r8, rax
mov r13, QWORD PTR [rdi+3744]
and r13, 32767
movabs rax, 140737488355328
add r13, rax
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 63
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 62
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 61
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 60
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 59
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 58
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 57
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 56
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 55
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 54
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 53
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 52
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 51
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 50
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 49
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
mov rcx, r8
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
sub r8, 16384
mov rbp, r13
shr rbp, 47
sub rbp, 16384
shl r13, 17
shr r13, 48
sub r13, 16384
mov rax, QWORD PTR [rdi+3736]
mul r8
mov QWORD PTR [rdi+3752], rax
mov rax, QWORD PTR [rdi+3744]
mul rcx
add rax, QWORD PTR [rdi+3752]
shr rax, 15
mov QWORD PTR [rdi+3752], rax
mov rax, QWORD PTR [rdi+3736]
mul r13
mov QWORD PTR [rdi+3736], rax
mov rax, QWORD PTR [rdi+3744]
mul rbp
add rax, QWORD PTR [rdi+3736]
shr rax, 15
mov QWORD PTR [rdi+3744], rax
mov rax, QWORD PTR [rdi+3752]
mov QWORD PTR [rdi+3736], rax
mov rax, r13
mul r9
mov QWORD PTR [rdi+3752], rax
mov rax, r8
mul r9
mov r9, rax
mov rax, rcx
mul r11
add r9, rax
mov rax, rbp
mul r11
add rax, QWORD PTR [rdi+3752]
mov r11, rax
mov rax, r13
mul r10
mov QWORD PTR [rdi+3752], rax
mov rax, r8
mul r10
mov r10, rax
mov rax, rcx
mul r12
add r10, rax
mov rax, rbp
mul r12
add rax, QWORD PTR [rdi+3752]
mov r12, rax
mov r8, QWORD PTR [rdi+3736]
and r8, 32767
movabs rax, 2147483648
add r8, rax
mov r13, QWORD PTR [rdi+3744]
and r13, 32767
movabs rax, 140737488355328
add r13, rax
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 63
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 62
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 61
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 60
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 59
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 58
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 57
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 56
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 55
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 54
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 53
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 52
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 51
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 50
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 49
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
mov rcx, r8
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
sub r8, 16384
mov rbp, r13
shr rbp, 47
sub rbp, 16384
shl r13, 17
shr r13, 48
sub r13, 16384
mov rax, QWORD PTR [rdi+3736]
mul r8
mov QWORD PTR [rdi+3752], rax
mov rax, QWORD PTR [rdi+3744]
mul rcx
add rax, QWORD PTR [rdi+3752]
shr rax, 15
mov QWORD PTR [rdi+3752], rax
mov rax, QWORD PTR [rdi+3736]
mul r13
mov QWORD PTR [rdi+3736], rax
mov rax, QWORD PTR [rdi+3744]
mul rbp
add rax, QWORD PTR [rdi+3736]
shr rax, 15
mov QWORD PTR [rdi+3744], rax
mov rax, QWORD PTR [rdi+3752]
mov QWORD PTR [rdi+3736], rax
mov rax, r13
mul r9
mov QWORD PTR [rdi+3752], rax
mov rax, r8
mul r9
mov r9, rax
mov rax, rcx
mul r11
add r9, rax
mov rax, rbp
mul r11
add rax, QWORD PTR [rdi+3752]
mov r11, rax
mov rax, r13
mul r10
mov QWORD PTR [rdi+3752], rax
mov rax, r8
mul r10
mov r10, rax
mov rax, rcx
mul r12
add r10, rax
mov rax, rbp
mul r12
add rax, QWORD PTR [rdi+3752]
mov r12, rax
mov r8, QWORD PTR [rdi+3736]
and r8, 32767
movabs rax, 2147483648
add r8, rax
mov r13, QWORD PTR [rdi+3744]
and r13, 32767
movabs rax, 140737488355328
add r13, rax
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 63
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 62
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 61
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 60
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 59
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 58
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 57
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 56
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 55
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 54
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 53
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 52
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov rax, r13
add rax, r8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 51
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
add r13, r8
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 50
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
mov rcx, r8
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
sub r8, 16384
mov rbp, r13
shr rbp, 47
sub rbp, 16384
shl r13, 17
shr r13, 48
sub r13, 16384
mov rax, r13
mul r9
mov QWORD PTR [rdi+3752], rax
mov rax, r8
mul r9
mov r9, rax
mov rax, rcx
mul r11
add r9, rax
mov rax, rbp
mul r11
add rax, QWORD PTR [rdi+3752]
mov r11, rax
mov rax, r13
mul r10
mov QWORD PTR [rdi+3752], rax
mov rax, r8
mul r10
mov r10, rax
mov rax, rcx
mul r12
add r10, rax
mov rax, rbp
mul r12
add rax, QWORD PTR [rdi+3752]
mov r12, rax
xor rbx, -1
mov rax, r9
shr rax, 63
xor edx, edx
sub rdx, rax
mov QWORD PTR [rdi+3800], rdx
mov rcx, r9
xor rcx, rdx
sub rcx, rdx
mov rax, r10
shr rax, 63
xor edx, edx
sub rdx, rax
mov QWORD PTR [rdi+3808], rdx
mov rbp, r10
xor rbp, rdx
sub rbp, rdx
mov r8, rcx
and r8, QWORD PTR [rdi+3800]
mov rax, rbp
and rax, QWORD PTR [rdi+3808]
add r8, rax
xor r13d, r13d
mov rax, QWORD PTR [rdi+3400]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3456]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3736], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3408]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3464]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3744], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3416]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3472]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3752], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3424]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3480]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3760], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3432]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3488]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3768], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3440]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3496]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3776], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3448]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3504]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3784], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3736]
mov r8, QWORD PTR [rdi+3744]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3624], rax
mov rax, QWORD PTR [rdi+3744]
mov r8, QWORD PTR [rdi+3752]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3632], rax
mov rax, QWORD PTR [rdi+3752]
mov r8, QWORD PTR [rdi+3760]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3640], rax
mov rax, QWORD PTR [rdi+3760]
mov r8, QWORD PTR [rdi+3768]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3648], rax
mov rax, QWORD PTR [rdi+3768]
mov r8, QWORD PTR [rdi+3776]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3656], rax
mov rax, QWORD PTR [rdi+3776]
mov r8, QWORD PTR [rdi+3784]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3664], rax
mov rdx, QWORD PTR [rdi+3784]
mov r8, rdx
shr r8, 63
xor eax, eax
sub rax, r8
mov r8, rax
mov rax, rdx
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3672], rax
mov rax, r11
shr rax, 63
xor edx, edx
sub rdx, rax
mov QWORD PTR [rdi+3800], rdx
mov rcx, r11
xor rcx, rdx
sub rcx, rdx
mov rax, r12
shr rax, 63
xor edx, edx
sub rdx, rax
mov QWORD PTR [rdi+3808], rdx
mov rbp, r12
xor rbp, rdx
sub rbp, rdx
mov r8, rcx
and r8, QWORD PTR [rdi+3800]
mov rax, rbp
and rax, QWORD PTR [rdi+3808]
add r8, rax
xor r13d, r13d
mov rax, QWORD PTR [rdi+3400]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3456]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3736], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3408]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3464]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3744], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3416]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3472]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3752], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3424]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3480]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3760], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3432]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3488]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3768], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3440]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3496]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3776], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3448]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3504]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3784], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3736]
mov r8, QWORD PTR [rdi+3744]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3680], rax
mov rax, QWORD PTR [rdi+3744]
mov r8, QWORD PTR [rdi+3752]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3688], rax
mov rax, QWORD PTR [rdi+3752]
mov r8, QWORD PTR [rdi+3760]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3696], rax
mov rax, QWORD PTR [rdi+3760]
mov r8, QWORD PTR [rdi+3768]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3704], rax
mov rax, QWORD PTR [rdi+3768]
mov r8, QWORD PTR [rdi+3776]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3712], rax
mov rax, QWORD PTR [rdi+3776]
mov r8, QWORD PTR [rdi+3784]
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3720], rax
mov rdx, QWORD PTR [rdi+3784]
mov r8, rdx
shr r8, 63
xor eax, eax
sub rax, r8
mov r8, rax
mov rax, rdx
shr rax, 59
shl r8, 5
add rax, r8
mov QWORD PTR [rdi+3728], rax
mov rax, QWORD PTR [rdi+3624]
mov QWORD PTR [rdi+3400], rax
mov rax, QWORD PTR [rdi+3632]
mov QWORD PTR [rdi+3408], rax
mov rax, QWORD PTR [rdi+3640]
mov QWORD PTR [rdi+3416], rax
mov rax, QWORD PTR [rdi+3648]
mov QWORD PTR [rdi+3424], rax
mov rax, QWORD PTR [rdi+3656]
mov QWORD PTR [rdi+3432], rax
mov rax, QWORD PTR [rdi+3664]
mov QWORD PTR [rdi+3440], rax
mov rax, QWORD PTR [rdi+3672]
mov QWORD PTR [rdi+3448], rax
mov rax, QWORD PTR [rdi+3680]
mov QWORD PTR [rdi+3456], rax
mov rax, QWORD PTR [rdi+3688]
mov QWORD PTR [rdi+3464], rax
mov rax, QWORD PTR [rdi+3696]
mov QWORD PTR [rdi+3472], rax
mov rax, QWORD PTR [rdi+3704]
mov QWORD PTR [rdi+3480], rax
mov rax, QWORD PTR [rdi+3712]
mov QWORD PTR [rdi+3488], rax
mov rax, QWORD PTR [rdi+3720]
mov QWORD PTR [rdi+3496], rax
mov rax, QWORD PTR [rdi+3728]
mov QWORD PTR [rdi+3504], rax
mov rax, r9
shr rax, 63
xor edx, edx
sub rdx, rax
mov QWORD PTR [rdi+3800], rdx
mov rcx, r9
xor rcx, rdx
sub rcx, rdx
mov rax, r10
shr rax, 63
xor edx, edx
sub rdx, rax
mov QWORD PTR [rdi+3808], rdx
mov rbp, r10
xor rbp, rdx
sub rbp, rdx
mov r8, rcx
and r8, QWORD PTR [rdi+3800]
mov rax, rbp
and rax, QWORD PTR [rdi+3808]
add r8, rax
xor r13d, r13d
mov rax, QWORD PTR [rdi+3512]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3568]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3736], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3520]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3576]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3744], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3528]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3584]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3752], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3536]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3592]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3760], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3544]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3600]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3768], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3552]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3608]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3776], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3560]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3616]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3784], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3736]
mul r15
mov rcx, rax
mov rdx, QWORD PTR [rdi+3784]
mov r8, rdx
shr r8, 63
xor eax, eax
sub rax, r8
mov r8, rax
mov QWORD PTR [rdi+3792], r8
xor ebp, ebp
mov r8, QWORD PTR [rdi+3736]
mov rax, QWORD PTR [rdi+880]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3736], r8
mov r8, QWORD PTR [rdi+3744]
mov rax, QWORD PTR [rdi+888]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3744], r8
mov r8, QWORD PTR [rdi+3752]
mov rax, QWORD PTR [rdi+896]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3752], r8
mov r8, QWORD PTR [rdi+3760]
mov rax, QWORD PTR [rdi+904]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3760], r8
mov r8, QWORD PTR [rdi+3768]
mov rax, QWORD PTR [rdi+912]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3768], r8
mov r8, QWORD PTR [rdi+3776]
mov rax, QWORD PTR [rdi+920]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3776], r8
mov r8, QWORD PTR [rdi+3784]
add r8, rbp
mov QWORD PTR [rdi+3784], r8
mov r8, QWORD PTR [rdi+3792]
adc r8, 0
mov QWORD PTR [rdi+3792], r8
mov rax, QWORD PTR [rdi+3744]
mov QWORD PTR [rdi+3624], rax
mov rax, QWORD PTR [rdi+3752]
mov QWORD PTR [rdi+3632], rax
mov rax, QWORD PTR [rdi+3760]
mov QWORD PTR [rdi+3640], rax
mov rax, QWORD PTR [rdi+3768]
mov QWORD PTR [rdi+3648], rax
mov rax, QWORD PTR [rdi+3776]
mov QWORD PTR [rdi+3656], rax
mov rax, QWORD PTR [rdi+3784]
mov QWORD PTR [rdi+3664], rax
mov rax, QWORD PTR [rdi+3792]
mov QWORD PTR [rdi+3672], rax
mov rax, r11
shr rax, 63
xor edx, edx
sub rdx, rax
mov QWORD PTR [rdi+3800], rdx
mov rcx, r11
xor rcx, rdx
sub rcx, rdx
mov rax, r12
shr rax, 63
xor edx, edx
sub rdx, rax
mov QWORD PTR [rdi+3808], rdx
mov rbp, r12
xor rbp, rdx
sub rbp, rdx
mov r8, rcx
and r8, QWORD PTR [rdi+3800]
mov rax, rbp
and rax, QWORD PTR [rdi+3808]
add r8, rax
xor r13d, r13d
mov rax, QWORD PTR [rdi+3512]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3568]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3736], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3520]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3576]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3744], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3528]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3584]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3752], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3536]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3592]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3760], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3544]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3600]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3768], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3552]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3608]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3776], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3560]
xor rax, QWORD PTR [rdi+3800]
mul rcx
add r8, rax
adc r13, rdx
mov rax, QWORD PTR [rdi+3616]
xor rax, QWORD PTR [rdi+3808]
mul rbp
add r8, rax
adc r13, rdx
mov QWORD PTR [rdi+3784], r8
mov r8, r13
xor r13d, r13d
mov rax, QWORD PTR [rdi+3736]
mul r15
mov rcx, rax
mov rdx, QWORD PTR [rdi+3784]
mov r8, rdx
shr r8, 63
xor eax, eax
sub rax, r8
mov r8, rax
mov QWORD PTR [rdi+3792], r8
xor ebp, ebp
mov r8, QWORD PTR [rdi+3736]
mov rax, QWORD PTR [rdi+880]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3736], r8
mov r8, QWORD PTR [rdi+3744]
mov rax, QWORD PTR [rdi+888]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3744], r8
mov r8, QWORD PTR [rdi+3752]
mov rax, QWORD PTR [rdi+896]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3752], r8
mov r8, QWORD PTR [rdi+3760]
mov rax, QWORD PTR [rdi+904]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3760], r8
mov r8, QWORD PTR [rdi+3768]
mov rax, QWORD PTR [rdi+912]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3768], r8
mov r8, QWORD PTR [rdi+3776]
mov rax, QWORD PTR [rdi+920]
mul rcx
add rax, rbp
adc rdx, 0
add r8, rax
adc rdx, 0
mov rbp, rdx
mov QWORD PTR [rdi+3776], r8
mov r8, QWORD PTR [rdi+3784]
add r8, rbp
mov QWORD PTR [rdi+3784], r8
mov r8, QWORD PTR [rdi+3792]
adc r8, 0
mov QWORD PTR [rdi+3792], r8
mov rax, QWORD PTR [rdi+3744]
mov QWORD PTR [rdi+3568], rax
mov rax, QWORD PTR [rdi+3752]
mov QWORD PTR [rdi+3576], rax
mov rax, QWORD PTR [rdi+3760]
mov QWORD PTR [rdi+3584], rax
mov rax, QWORD PTR [rdi+3768]
mov QWORD PTR [rdi+3592], rax
mov rax, QWORD PTR [rdi+3776]
mov QWORD PTR [rdi+3600], rax
mov rax, QWORD PTR [rdi+3784]
mov QWORD PTR [rdi+3608], rax
mov rax, QWORD PTR [rdi+3792]
mov QWORD PTR [rdi+3616], rax
mov rax, QWORD PTR [rdi+3624]
mov QWORD PTR [rdi+3512], rax
mov rax, QWORD PTR [rdi+3632]
mov QWORD PTR [rdi+3520], rax
mov rax, QWORD PTR [rdi+3640]
mov QWORD PTR [rdi+3528], rax
mov rax, QWORD PTR [rdi+3648]
mov QWORD PTR [rdi+3536], rax
mov rax, QWORD PTR [rdi+3656]
mov QWORD PTR [rdi+3544], rax
mov rax, QWORD PTR [rdi+3664]
mov QWORD PTR [rdi+3552], rax
mov rax, QWORD PTR [rdi+3672]
mov QWORD PTR [rdi+3560], rax
sub r14, 1
jne 20b
xor r8d, r8d
mov QWORD PTR [rdi+3728], r8
mov rdx, QWORD PTR [rdi+3560]
mov r13, rdx
shr r13, 63
xor eax, eax
sub rax, r13
mov r13, rax
mov r8, QWORD PTR [rdi+880]
and r8, r13
mov QWORD PTR [rdi+3680], r8
mov r8, QWORD PTR [rdi+888]
and r8, r13
mov QWORD PTR [rdi+3688], r8
mov r8, QWORD PTR [rdi+896]
and r8, r13
mov QWORD PTR [rdi+3696], r8
mov r8, QWORD PTR [rdi+904]
and r8, r13
mov QWORD PTR [rdi+3704], r8
mov r8, QWORD PTR [rdi+912]
and r8, r13
mov QWORD PTR [rdi+3712], r8
mov r8, QWORD PTR [rdi+920]
and r8, r13
mov QWORD PTR [rdi+3720], r8
mov r8, QWORD PTR [rdi+3512]
add r8, QWORD PTR [rdi+3680]
mov QWORD PTR [rdi+3512], r8
mov r8, QWORD PTR [rdi+3520]
adc r8, QWORD PTR [rdi+3688]
mov QWORD PTR [rdi+3520], r8
mov r8, QWORD PTR [rdi+3528]
adc r8, QWORD PTR [rdi+3696]
mov QWORD PTR [rdi+3528], r8
mov r8, QWORD PTR [rdi+3536]
adc r8, QWORD PTR [rdi+3704]
mov QWORD PTR [rdi+3536], r8
mov r8, QWORD PTR [rdi+3544]
adc r8, QWORD PTR [rdi+3712]
mov QWORD PTR [rdi+3544], r8
mov r8, QWORD PTR [rdi+3552]
adc r8, QWORD PTR [rdi+3720]
mov QWORD PTR [rdi+3552], r8
mov r8, QWORD PTR [rdi+3560]
adc r8, QWORD PTR [rdi+3728]
mov QWORD PTR [rdi+3560], r8
mov r13, -1
mov r8, QWORD PTR [rdi+880]
and r8, r13
mov QWORD PTR [rdi+3680], r8
mov r8, QWORD PTR [rdi+888]
and r8, r13
mov QWORD PTR [rdi+3688], r8
mov r8, QWORD PTR [rdi+896]
and r8, r13
mov QWORD PTR [rdi+3696], r8
mov r8, QWORD PTR [rdi+904]
and r8, r13
mov QWORD PTR [rdi+3704], r8
mov r8, QWORD PTR [rdi+912]
and r8, r13
mov QWORD PTR [rdi+3712], r8
mov r8, QWORD PTR [rdi+920]
and r8, r13
mov QWORD PTR [rdi+3720], r8
mov r8, QWORD PTR [rdi+3512]
sub r8, QWORD PTR [rdi+3680]
mov QWORD PTR [rdi+3512], r8
mov r8, QWORD PTR [rdi+3520]
sbb r8, QWORD PTR [rdi+3688]
mov QWORD PTR [rdi+3520], r8
mov r8, QWORD PTR [rdi+3528]
sbb r8, QWORD PTR [rdi+3696]
mov QWORD PTR [rdi+3528], r8
mov r8, QWORD PTR [rdi+3536]
sbb r8, QWORD PTR [rdi+3704]
mov QWORD PTR [rdi+3536], r8
mov r8, QWORD PTR [rdi+3544]
sbb r8, QWORD PTR [rdi+3712]
mov QWORD PTR [rdi+3544], r8
mov r8, QWORD PTR [rdi+3552]
sbb r8, QWORD PTR [rdi+3720]
mov QWORD PTR [rdi+3552], r8
mov r8, QWORD PTR [rdi+3560]
sbb r8, QWORD PTR [rdi+3728]
mov QWORD PTR [rdi+3560], r8
mov rdx, QWORD PTR [rdi+3560]
mov r13, rdx
shr r13, 63
xor eax, eax
sub rax, r13
mov r13, rax
mov r8, QWORD PTR [rdi+880]
and r8, r13
mov QWORD PTR [rdi+3680], r8
mov r8, QWORD PTR [rdi+888]
and r8, r13
mov QWORD PTR [rdi+3688], r8
mov r8, QWORD PTR [rdi+896]
and r8, r13
mov QWORD PTR [rdi+3696], r8
mov r8, QWORD PTR [rdi+904]
and r8, r13
mov QWORD PTR [rdi+3704], r8
mov r8, QWORD PTR [rdi+912]
and r8, r13
mov QWORD PTR [rdi+3712], r8
mov r8, QWORD PTR [rdi+920]
and r8, r13
mov QWORD PTR [rdi+3720], r8
mov r8, QWORD PTR [rdi+3512]
add r8, QWORD PTR [rdi+3680]
mov QWORD PTR [rdi+3512], r8
mov r8, QWORD PTR [rdi+3520]
adc r8, QWORD PTR [rdi+3688]
mov QWORD PTR [rdi+3520], r8
mov r8, QWORD PTR [rdi+3528]
adc r8, QWORD PTR [rdi+3696]
mov QWORD PTR [rdi+3528], r8
mov r8, QWORD PTR [rdi+3536]
adc r8, QWORD PTR [rdi+3704]
mov QWORD PTR [rdi+3536], r8
mov r8, QWORD PTR [rdi+3544]
adc r8, QWORD PTR [rdi+3712]
mov QWORD PTR [rdi+3544], r8
mov r8, QWORD PTR [rdi+3552]
adc r8, QWORD PTR [rdi+3720]
mov QWORD PTR [rdi+3552], r8
mov r8, QWORD PTR [rdi+3560]
adc r8, QWORD PTR [rdi+3728]
mov QWORD PTR [rdi+3560], r8
mov rdx, QWORD PTR [rdi+3448]
mov rcx, rdx
shr rcx, 63
xor eax, eax
sub rax, rcx
mov rcx, rax
mov r8, QWORD PTR [rdi+880]
sub r8, QWORD PTR [rdi+3512]
mov QWORD PTR [rdi+1456], r8
mov r8, QWORD PTR [rdi+888]
sbb r8, QWORD PTR [rdi+3520]
mov QWORD PTR [rdi+1464], r8
mov r8, QWORD PTR [rdi+896]
sbb r8, QWORD PTR [rdi+3528]
mov QWORD PTR [rdi+1472], r8
mov r8, QWORD PTR [rdi+904]
sbb r8, QWORD PTR [rdi+3536]
mov QWORD PTR [rdi+1480], r8
mov r8, QWORD PTR [rdi+912]
sbb r8, QWORD PTR [rdi+3544]
mov QWORD PTR [rdi+1488], r8
mov r8, QWORD PTR [rdi+920]
sbb r8, QWORD PTR [rdi+3552]
mov QWORD PTR [rdi+1496], r8
mov rax, rcx
mov rdx, QWORD PTR [rdi+1456]
mov r8, QWORD PTR [rdi+3512]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+1456], rdx
mov rdx, QWORD PTR [rdi+1464]
mov r8, QWORD PTR [rdi+3520]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+1464], rdx
mov rdx, QWORD PTR [rdi+1472]
mov r8, QWORD PTR [rdi+3528]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+1472], rdx
mov rdx, QWORD PTR [rdi+1480]
mov r8, QWORD PTR [rdi+3536]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+1480], rdx
mov rdx, QWORD PTR [rdi+1488]
mov r8, QWORD PTR [rdi+3544]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+1488], rdx
mov rdx, QWORD PTR [rdi+1496]
mov r8, QWORD PTR [rdi+3552]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+1496], rdx
movq rbx, xmm0
movq rbp, xmm1
movq r12, xmm2
movq r13, xmm3
movq r14, xmm4
movq r15, xmm5
ret
.p2align 6
.globl vg_ecdsa_p384_verify_uv_adx
vg_ecdsa_p384_verify_uv_adx:
mov r12, rsi
mov esi, 1984
mov edx, 1600
mov ecx, 544
call vg_p384_mul_mod_n_adx
mov rsi, r12
mov r12, rsi
mov esi, 1936
mov edx, 1552
mov ecx, 544
call vg_p384_mul_mod_n_adx
mov rsi, r12
mov r12, rsi
mov esi, 2032
mov edx, 1984
mov ecx, 1456
call vg_p384_mul_mod_n_adx
mov rsi, r12
mov r12, rsi
mov esi, 2080
mov edx, 1936
mov ecx, 1456
call vg_p384_mul_mod_n_adx
mov rsi, r12
mov r12, rsi
mov esi, 1696
mov edx, 2032
mov ecx, 256
call vg_p384_mul_mod_n_adx
mov rsi, r12
mov r12, rsi
mov esi, 1744
mov edx, 2080
mov ecx, 256
call vg_p384_mul_mod_n_adx
mov rsi, r12
ret
.p2align 6
.globl vg_p384_double_in_adx
vg_p384_double_in_adx:
mov rdx, QWORD PTR [rdi+832]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+840]
mulx r10, rax, QWORD PTR [rdi+848]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+856]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+864]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+872]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+840]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+848]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+872]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+848]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+856]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+872]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+856]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+864]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+872]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+864]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+872]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+832]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+840]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+848]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+856]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+864]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+872]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r8
mov QWORD PTR [rdi+1200], r9
mov QWORD PTR [rdi+1208], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1168]
adc r14, QWORD PTR [rdi+1176]
adc r15, QWORD PTR [rdi+1184]
adc r10, QWORD PTR [rdi+1192]
adc r11, QWORD PTR [rdi+1200]
adc r12, QWORD PTR [rdi+1208]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r10
mov QWORD PTR [rdi+1200], r11
mov QWORD PTR [rdi+1208], r12
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1168]
sbb r9, QWORD PTR [rdi+1176]
sbb r10, QWORD PTR [rdi+1184]
sbb r11, QWORD PTR [rdi+1192]
sbb r12, QWORD PTR [rdi+1200]
sbb r13, QWORD PTR [rdi+1208]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1216], r8
mov QWORD PTR [rdi+1224], r9
mov QWORD PTR [rdi+1232], r10
mov QWORD PTR [rdi+1240], r11
mov QWORD PTR [rdi+1248], r12
mov QWORD PTR [rdi+1256], r13
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
xor r14d, r14d
add r8, QWORD PTR [rdi+1168]
adc r9, QWORD PTR [rdi+1176]
adc r10, QWORD PTR [rdi+1184]
adc r11, QWORD PTR [rdi+1192]
adc r12, QWORD PTR [rdi+1200]
adc r13, QWORD PTR [rdi+1208]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1168], r8
mov QWORD PTR [rdi+1176], r9
mov QWORD PTR [rdi+1184], r10
mov QWORD PTR [rdi+1192], r11
mov QWORD PTR [rdi+1200], r12
mov QWORD PTR [rdi+1208], r13
mov rdx, QWORD PTR [rdi+784]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+792]
mulx r10, rax, QWORD PTR [rdi+800]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+808]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+816]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+824]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+792]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+800]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+824]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+800]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+808]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+824]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+808]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+816]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+824]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+816]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+824]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+784]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+792]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+800]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+808]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+816]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+824]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1264], r13
mov QWORD PTR [rdi+1272], r14
mov QWORD PTR [rdi+1280], r15
mov QWORD PTR [rdi+1288], r8
mov QWORD PTR [rdi+1296], r9
mov QWORD PTR [rdi+1304], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1264]
adc r14, QWORD PTR [rdi+1272]
adc r15, QWORD PTR [rdi+1280]
adc r10, QWORD PTR [rdi+1288]
adc r11, QWORD PTR [rdi+1296]
adc r12, QWORD PTR [rdi+1304]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1264], r13
mov QWORD PTR [rdi+1272], r14
mov QWORD PTR [rdi+1280], r15
mov QWORD PTR [rdi+1288], r10
mov QWORD PTR [rdi+1296], r11
mov QWORD PTR [rdi+1304], r12
mov rdx, QWORD PTR [rdi+784]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+832]
mulx r10, rax, QWORD PTR [rdi+840]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+848]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+856]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+864]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+872]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+792]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+800]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+808]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+816]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+824]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1312], r14
mov QWORD PTR [rdi+1320], r15
mov QWORD PTR [rdi+1328], r8
mov QWORD PTR [rdi+1336], r9
mov QWORD PTR [rdi+1344], r10
mov QWORD PTR [rdi+1352], r11
mov rdx, QWORD PTR [rdi+1216]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1168]
mulx r10, rax, QWORD PTR [rdi+1176]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1184]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1192]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1200]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1208]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1224]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1232]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1240]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1248]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1256]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1216], r14
mov QWORD PTR [rdi+1224], r15
mov QWORD PTR [rdi+1232], r8
mov QWORD PTR [rdi+1240], r9
mov QWORD PTR [rdi+1248], r10
mov QWORD PTR [rdi+1256], r11
mov r8, QWORD PTR [rdi+1264]
mov r9, QWORD PTR [rdi+1272]
mov r10, QWORD PTR [rdi+1280]
mov r11, QWORD PTR [rdi+1288]
mov r12, QWORD PTR [rdi+1296]
mov r13, QWORD PTR [rdi+1304]
xor r14d, r14d
add r8, QWORD PTR [rdi+1264]
adc r9, QWORD PTR [rdi+1272]
adc r10, QWORD PTR [rdi+1280]
adc r11, QWORD PTR [rdi+1288]
adc r12, QWORD PTR [rdi+1296]
adc r13, QWORD PTR [rdi+1304]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1264], r8
mov QWORD PTR [rdi+1272], r9
mov QWORD PTR [rdi+1280], r10
mov QWORD PTR [rdi+1288], r11
mov QWORD PTR [rdi+1296], r12
mov QWORD PTR [rdi+1304], r13
mov r8, QWORD PTR [rdi+1216]
mov r9, QWORD PTR [rdi+1224]
mov r10, QWORD PTR [rdi+1232]
mov r11, QWORD PTR [rdi+1240]
mov r12, QWORD PTR [rdi+1248]
mov r13, QWORD PTR [rdi+1256]
xor r14d, r14d
add r8, QWORD PTR [rdi+1216]
adc r9, QWORD PTR [rdi+1224]
adc r10, QWORD PTR [rdi+1232]
adc r11, QWORD PTR [rdi+1240]
adc r12, QWORD PTR [rdi+1248]
adc r13, QWORD PTR [rdi+1256]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1168], r8
mov QWORD PTR [rdi+1176], r9
mov QWORD PTR [rdi+1184], r10
mov QWORD PTR [rdi+1192], r11
mov QWORD PTR [rdi+1200], r12
mov QWORD PTR [rdi+1208], r13
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
xor r14d, r14d
add r8, QWORD PTR [rdi+1312]
adc r9, QWORD PTR [rdi+1320]
adc r10, QWORD PTR [rdi+1328]
adc r11, QWORD PTR [rdi+1336]
adc r12, QWORD PTR [rdi+1344]
adc r13, QWORD PTR [rdi+1352]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], r9
mov QWORD PTR [rdi+848], r10
mov QWORD PTR [rdi+856], r11
mov QWORD PTR [rdi+864], r12
mov QWORD PTR [rdi+872], r13
mov r8, QWORD PTR [rdi+1168]
mov r9, QWORD PTR [rdi+1176]
mov r10, QWORD PTR [rdi+1184]
mov r11, QWORD PTR [rdi+1192]
mov r12, QWORD PTR [rdi+1200]
mov r13, QWORD PTR [rdi+1208]
xor r14d, r14d
add r8, QWORD PTR [rdi+1216]
adc r9, QWORD PTR [rdi+1224]
adc r10, QWORD PTR [rdi+1232]
adc r11, QWORD PTR [rdi+1240]
adc r12, QWORD PTR [rdi+1248]
adc r13, QWORD PTR [rdi+1256]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1216], r8
mov QWORD PTR [rdi+1224], r9
mov QWORD PTR [rdi+1232], r10
mov QWORD PTR [rdi+1240], r11
mov QWORD PTR [rdi+1248], r12
mov QWORD PTR [rdi+1256], r13
mov rdx, QWORD PTR [rdi+1216]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1224]
mulx r10, rax, QWORD PTR [rdi+1232]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1240]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1248]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1256]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1224]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1256]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1232]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1256]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1240]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1256]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1248]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1256]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1216]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1224]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1232]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1240]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1248]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1256]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r8
mov QWORD PTR [rdi+1200], r9
mov QWORD PTR [rdi+1208], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1168]
adc r14, QWORD PTR [rdi+1176]
adc r15, QWORD PTR [rdi+1184]
adc r10, QWORD PTR [rdi+1192]
adc r11, QWORD PTR [rdi+1200]
adc r12, QWORD PTR [rdi+1208]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r10
mov QWORD PTR [rdi+1200], r11
mov QWORD PTR [rdi+1208], r12
mov rdx, QWORD PTR [rdi+736]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1264]
mulx r10, rax, QWORD PTR [rdi+1272]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1280]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1288]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1296]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1304]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+744]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+752]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+760]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+768]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+776]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1312], r14
mov QWORD PTR [rdi+1320], r15
mov QWORD PTR [rdi+1328], r8
mov QWORD PTR [rdi+1336], r9
mov QWORD PTR [rdi+1344], r10
mov QWORD PTR [rdi+1352], r11
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
xor r14d, r14d
add r8, QWORD PTR [rdi+1312]
adc r9, QWORD PTR [rdi+1320]
adc r10, QWORD PTR [rdi+1328]
adc r11, QWORD PTR [rdi+1336]
adc r12, QWORD PTR [rdi+1344]
adc r13, QWORD PTR [rdi+1352]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+1168]
mov r9, QWORD PTR [rdi+1176]
mov r10, QWORD PTR [rdi+1184]
mov r11, QWORD PTR [rdi+1192]
mov r12, QWORD PTR [rdi+1200]
mov r13, QWORD PTR [rdi+1208]
sub r8, QWORD PTR [rdi+1312]
sbb r9, QWORD PTR [rdi+1320]
sbb r10, QWORD PTR [rdi+1328]
sbb r11, QWORD PTR [rdi+1336]
sbb r12, QWORD PTR [rdi+1344]
sbb r13, QWORD PTR [rdi+1352]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1168], r8
mov QWORD PTR [rdi+1176], r9
mov QWORD PTR [rdi+1184], r10
mov QWORD PTR [rdi+1192], r11
mov QWORD PTR [rdi+1200], r12
mov QWORD PTR [rdi+1208], r13
mov rdx, QWORD PTR [rdi+1264]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1272]
mulx r10, rax, QWORD PTR [rdi+1280]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1288]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1296]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1304]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1272]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1304]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1280]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1304]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1288]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1304]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1296]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1304]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1264]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1272]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1280]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1288]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1296]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1304]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1264], r13
mov QWORD PTR [rdi+1272], r14
mov QWORD PTR [rdi+1280], r15
mov QWORD PTR [rdi+1288], r8
mov QWORD PTR [rdi+1296], r9
mov QWORD PTR [rdi+1304], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1264]
adc r14, QWORD PTR [rdi+1272]
adc r15, QWORD PTR [rdi+1280]
adc r10, QWORD PTR [rdi+1288]
adc r11, QWORD PTR [rdi+1296]
adc r12, QWORD PTR [rdi+1304]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1264], r13
mov QWORD PTR [rdi+1272], r14
mov QWORD PTR [rdi+1280], r15
mov QWORD PTR [rdi+1288], r10
mov QWORD PTR [rdi+1296], r11
mov QWORD PTR [rdi+1304], r12
mov r8, QWORD PTR [rdi+1168]
mov r9, QWORD PTR [rdi+1176]
mov r10, QWORD PTR [rdi+1184]
mov r11, QWORD PTR [rdi+1192]
mov r12, QWORD PTR [rdi+1200]
mov r13, QWORD PTR [rdi+1208]
sub r8, QWORD PTR [rdi+1312]
sbb r9, QWORD PTR [rdi+1320]
sbb r10, QWORD PTR [rdi+1328]
sbb r11, QWORD PTR [rdi+1336]
sbb r12, QWORD PTR [rdi+1344]
sbb r13, QWORD PTR [rdi+1352]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
sub r8, QWORD PTR [rdi+736]
sbb r9, QWORD PTR [rdi+744]
sbb r10, QWORD PTR [rdi+752]
sbb r11, QWORD PTR [rdi+760]
sbb r12, QWORD PTR [rdi+768]
sbb r13, QWORD PTR [rdi+776]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+1264]
mov r9, QWORD PTR [rdi+1272]
mov r10, QWORD PTR [rdi+1280]
mov r11, QWORD PTR [rdi+1288]
mov r12, QWORD PTR [rdi+1296]
mov r13, QWORD PTR [rdi+1304]
xor r14d, r14d
add r8, QWORD PTR [rdi+1264]
adc r9, QWORD PTR [rdi+1272]
adc r10, QWORD PTR [rdi+1280]
adc r11, QWORD PTR [rdi+1288]
adc r12, QWORD PTR [rdi+1296]
adc r13, QWORD PTR [rdi+1304]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1264], r8
mov QWORD PTR [rdi+1272], r9
mov QWORD PTR [rdi+1280], r10
mov QWORD PTR [rdi+1288], r11
mov QWORD PTR [rdi+1296], r12
mov QWORD PTR [rdi+1304], r13
mov rdx, QWORD PTR [rdi+1216]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1312]
mulx r10, rax, QWORD PTR [rdi+1320]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1328]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1336]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1344]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1352]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1224]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1232]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1240]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1248]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1256]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1312], r14
mov QWORD PTR [rdi+1320], r15
mov QWORD PTR [rdi+1328], r8
mov QWORD PTR [rdi+1336], r9
mov QWORD PTR [rdi+1344], r10
mov QWORD PTR [rdi+1352], r11
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
ret
.p2align 6
.globl vg_p384_mul_mod_p_adx
vg_p384_mul_mod_p_adx:
mov esi, esi
mov edx, edx
mov ecx, ecx
movq xmm0, rbx
movq xmm1, rbp
movq xmm2, r12
movq xmm3, r13
movq xmm4, r14
movq xmm5, r15
mov rbx, rdx
add rbx, rdi
add rcx, rdi
cmp rbx, rcx
je 20f
movq xmm6, rsi
mov rsi, rcx
mov rdx, QWORD PTR [rbx]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rsi]
mulx r10, rax, QWORD PTR [rsi+8]
adcx r9, rax
mulx r11, rax, QWORD PTR [rsi+16]
adcx r10, rax
mulx r12, rax, QWORD PTR [rsi+24]
adcx r11, rax
mulx r13, rax, QWORD PTR [rsi+32]
adcx r12, rax
mulx r14, rax, QWORD PTR [rsi+40]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rbx+8]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rbx+16]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rbx+24]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rbx+32]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rbx+40]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rsi]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rsi+8]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rsi+16]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rsi+24]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rsi+32]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rsi+40]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
mov rax, -1
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
sub r14, rcx
sbb r15, rdx
sbb r8, rbp
sbb r9, rax
sbb r10, rax
sbb r11, rax
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
movq rsi, xmm6
add rsi, rdi
mov QWORD PTR [rsi], r14
mov QWORD PTR [rsi+8], r15
mov QWORD PTR [rsi+16], r8
mov QWORD PTR [rsi+24], r9
mov QWORD PTR [rsi+32], r10
mov QWORD PTR [rsi+40], r11
jmp 21f
20:
add rsi, rdi
mov rdx, QWORD PTR [rbx]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rbx+8]
mulx r10, rax, QWORD PTR [rbx+16]
adcx r9, rax
mulx r11, rax, QWORD PTR [rbx+24]
adcx r10, rax
mulx r12, rax, QWORD PTR [rbx+32]
adcx r11, rax
mulx r13, rax, QWORD PTR [rbx+40]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rbx+8]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rbx+16]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rbx+40]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rbx+16]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rbx+24]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rbx+40]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rbx+24]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rbx+32]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rbx+40]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rbx+32]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rbx+40]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rbx]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rbx+8]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rbx+16]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rbx+24]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rbx+32]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rbx+40]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rsi], r13
mov QWORD PTR [rsi+8], r14
mov QWORD PTR [rsi+16], r15
mov QWORD PTR [rsi+24], r8
mov QWORD PTR [rsi+32], r9
mov QWORD PTR [rsi+40], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rsi]
adc r14, QWORD PTR [rsi+8]
adc r15, QWORD PTR [rsi+16]
adc r10, QWORD PTR [rsi+24]
adc r11, QWORD PTR [rsi+32]
adc r12, QWORD PTR [rsi+40]
adc r8, 0
mov rax, -1
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
sub r13, rcx
sbb r14, rdx
sbb r15, rbp
sbb r10, rax
sbb r11, rax
sbb r12, rax
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rsi], r13
mov QWORD PTR [rsi+8], r14
mov QWORD PTR [rsi+16], r15
mov QWORD PTR [rsi+24], r10
mov QWORD PTR [rsi+32], r11
mov QWORD PTR [rsi+40], r12
21:
movq rbx, xmm0
movq rbp, xmm1
movq r12, xmm2
movq r13, xmm3
movq r14, xmm4
movq r15, xmm5
ret
.p2align 6
.globl vg_p384_jac_add_tail_adx
vg_p384_jac_add_tail_adx:
mov rdx, QWORD PTR [rdi+1312]
or rdx, QWORD PTR [rdi+1320]
or rdx, QWORD PTR [rdi+1328]
or rdx, QWORD PTR [rdi+1336]
or rdx, QWORD PTR [rdi+1344]
or rdx, QWORD PTR [rdi+1352]
test rdx, rdx
je 20f
mov rdx, QWORD PTR [rdi+1312]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1320]
mulx r10, rax, QWORD PTR [rdi+1328]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1336]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1344]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1352]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1320]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1352]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1328]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1352]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1336]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1352]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1344]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1352]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1312]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1320]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1328]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1336]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1344]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1352]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r8
mov QWORD PTR [rdi+1200], r9
mov QWORD PTR [rdi+1208], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1168]
adc r14, QWORD PTR [rdi+1176]
adc r15, QWORD PTR [rdi+1184]
adc r10, QWORD PTR [rdi+1192]
adc r11, QWORD PTR [rdi+1200]
adc r12, QWORD PTR [rdi+1208]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r10
mov QWORD PTR [rdi+1200], r11
mov QWORD PTR [rdi+1208], r12
mov rdx, QWORD PTR [rdi+1168]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1312]
mulx r10, rax, QWORD PTR [rdi+1320]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1328]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1336]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1344]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1352]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1176]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1184]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1192]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1200]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1208]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1216], r14
mov QWORD PTR [rdi+1224], r15
mov QWORD PTR [rdi+1232], r8
mov QWORD PTR [rdi+1240], r9
mov QWORD PTR [rdi+1248], r10
mov QWORD PTR [rdi+1256], r11
mov rdx, QWORD PTR [rdi+1264]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1168]
mulx r10, rax, QWORD PTR [rdi+1176]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1184]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1192]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1200]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1208]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1272]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1280]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1288]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1296]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1304]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1264], r14
mov QWORD PTR [rdi+1272], r15
mov QWORD PTR [rdi+1280], r8
mov QWORD PTR [rdi+1288], r9
mov QWORD PTR [rdi+1296], r10
mov QWORD PTR [rdi+1304], r11
mov rdx, QWORD PTR [rdi+1408]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1416]
mulx r10, rax, QWORD PTR [rdi+1424]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1432]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1440]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1448]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1416]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1424]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1432]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1440]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1448]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1424]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1432]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1440]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1448]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1432]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1440]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1448]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1440]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1448]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1408]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1416]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1424]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1432]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1440]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1448]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+880], r13
mov QWORD PTR [rdi+888], r14
mov QWORD PTR [rdi+896], r15
mov QWORD PTR [rdi+904], r8
mov QWORD PTR [rdi+912], r9
mov QWORD PTR [rdi+920], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+880]
adc r14, QWORD PTR [rdi+888]
adc r15, QWORD PTR [rdi+896]
adc r10, QWORD PTR [rdi+904]
adc r11, QWORD PTR [rdi+912]
adc r12, QWORD PTR [rdi+920]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+880], r13
mov QWORD PTR [rdi+888], r14
mov QWORD PTR [rdi+896], r15
mov QWORD PTR [rdi+904], r10
mov QWORD PTR [rdi+912], r11
mov QWORD PTR [rdi+920], r12
mov r8, QWORD PTR [rdi+880]
mov r9, QWORD PTR [rdi+888]
mov r10, QWORD PTR [rdi+896]
mov r11, QWORD PTR [rdi+904]
mov r12, QWORD PTR [rdi+912]
mov r13, QWORD PTR [rdi+920]
sub r8, QWORD PTR [rdi+1216]
sbb r9, QWORD PTR [rdi+1224]
sbb r10, QWORD PTR [rdi+1232]
sbb r11, QWORD PTR [rdi+1240]
sbb r12, QWORD PTR [rdi+1248]
sbb r13, QWORD PTR [rdi+1256]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
mov r8, QWORD PTR [rdi+880]
mov r9, QWORD PTR [rdi+888]
mov r10, QWORD PTR [rdi+896]
mov r11, QWORD PTR [rdi+904]
mov r12, QWORD PTR [rdi+912]
mov r13, QWORD PTR [rdi+920]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
mov r8, QWORD PTR [rdi+880]
mov r9, QWORD PTR [rdi+888]
mov r10, QWORD PTR [rdi+896]
mov r11, QWORD PTR [rdi+904]
mov r12, QWORD PTR [rdi+912]
mov r13, QWORD PTR [rdi+920]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
mov r8, QWORD PTR [rdi+1264]
mov r9, QWORD PTR [rdi+1272]
mov r10, QWORD PTR [rdi+1280]
mov r11, QWORD PTR [rdi+1288]
mov r12, QWORD PTR [rdi+1296]
mov r13, QWORD PTR [rdi+1304]
sub r8, QWORD PTR [rdi+880]
sbb r9, QWORD PTR [rdi+888]
sbb r10, QWORD PTR [rdi+896]
sbb r11, QWORD PTR [rdi+904]
sbb r12, QWORD PTR [rdi+912]
sbb r13, QWORD PTR [rdi+920]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+928], r8
mov QWORD PTR [rdi+936], r9
mov QWORD PTR [rdi+944], r10
mov QWORD PTR [rdi+952], r11
mov QWORD PTR [rdi+960], r12
mov QWORD PTR [rdi+968], r13
mov rdx, QWORD PTR [rdi+1408]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+928]
mulx r10, rax, QWORD PTR [rdi+936]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+944]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+952]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+960]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+968]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1416]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+928]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+936]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+944]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+952]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+960]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+968]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1424]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+928]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+936]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+944]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+952]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+960]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+968]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1432]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+928]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+936]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+944]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+952]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+960]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+968]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1440]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+928]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+936]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+944]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+952]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+960]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+968]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1448]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+928]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+936]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+944]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+952]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+960]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+968]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+928], r14
mov QWORD PTR [rdi+936], r15
mov QWORD PTR [rdi+944], r8
mov QWORD PTR [rdi+952], r9
mov QWORD PTR [rdi+960], r10
mov QWORD PTR [rdi+968], r11
mov rdx, QWORD PTR [rdi+1360]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1216]
mulx r10, rax, QWORD PTR [rdi+1224]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1232]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1240]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1248]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1256]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1368]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1376]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1384]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1392]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1400]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1360], r14
mov QWORD PTR [rdi+1368], r15
mov QWORD PTR [rdi+1376], r8
mov QWORD PTR [rdi+1384], r9
mov QWORD PTR [rdi+1392], r10
mov QWORD PTR [rdi+1400], r11
mov r8, QWORD PTR [rdi+928]
mov r9, QWORD PTR [rdi+936]
mov r10, QWORD PTR [rdi+944]
mov r11, QWORD PTR [rdi+952]
mov r12, QWORD PTR [rdi+960]
mov r13, QWORD PTR [rdi+968]
sub r8, QWORD PTR [rdi+1360]
sbb r9, QWORD PTR [rdi+1368]
sbb r10, QWORD PTR [rdi+1376]
sbb r11, QWORD PTR [rdi+1384]
sbb r12, QWORD PTR [rdi+1392]
sbb r13, QWORD PTR [rdi+1400]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+928], r8
mov QWORD PTR [rdi+936], r9
mov QWORD PTR [rdi+944], r10
mov QWORD PTR [rdi+952], r11
mov QWORD PTR [rdi+960], r12
mov QWORD PTR [rdi+968], r13
mov rdx, QWORD PTR [rdi+976]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1312]
mulx r10, rax, QWORD PTR [rdi+1320]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1328]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1336]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1344]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1352]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+984]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+992]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1000]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1008]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1016]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+976], r14
mov QWORD PTR [rdi+984], r15
mov QWORD PTR [rdi+992], r8
mov QWORD PTR [rdi+1000], r9
mov QWORD PTR [rdi+1008], r10
mov QWORD PTR [rdi+1016], r11
jmp 21f
20:
mov rdx, QWORD PTR [rdi+1408]
or rdx, QWORD PTR [rdi+1416]
or rdx, QWORD PTR [rdi+1424]
or rdx, QWORD PTR [rdi+1432]
or rdx, QWORD PTR [rdi+1440]
or rdx, QWORD PTR [rdi+1448]
test rdx, rdx
je 22f
xor eax, eax
mov QWORD PTR [rdi+880], rax
mov QWORD PTR [rdi+888], rax
mov QWORD PTR [rdi+896], rax
mov QWORD PTR [rdi+904], rax
mov QWORD PTR [rdi+912], rax
mov QWORD PTR [rdi+920], rax
movabs rax, -4294967295
mov QWORD PTR [rdi+928], rax
mov eax, -1
mov QWORD PTR [rdi+936], rax
mov eax, 1
mov QWORD PTR [rdi+944], rax
xor eax, eax
mov QWORD PTR [rdi+952], rax
mov QWORD PTR [rdi+960], rax
mov QWORD PTR [rdi+968], rax
xor eax, eax
mov QWORD PTR [rdi+976], rax
mov QWORD PTR [rdi+984], rax
mov QWORD PTR [rdi+992], rax
mov QWORD PTR [rdi+1000], rax
mov QWORD PTR [rdi+1008], rax
mov QWORD PTR [rdi+1016], rax
jmp 23f
22:
mov r12, rsi
mov esi, 1168
mov edx, 832
mov ecx, 832
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r12, rsi
mov esi, 1216
mov edx, 784
mov ecx, 784
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r8, QWORD PTR [rdi+1216]
mov r9, QWORD PTR [rdi+1224]
mov r10, QWORD PTR [rdi+1232]
mov r11, QWORD PTR [rdi+1240]
mov r12, QWORD PTR [rdi+1248]
mov r13, QWORD PTR [rdi+1256]
xor r14d, r14d
add r8, QWORD PTR [rdi+1216]
adc r9, QWORD PTR [rdi+1224]
adc r10, QWORD PTR [rdi+1232]
adc r11, QWORD PTR [rdi+1240]
adc r12, QWORD PTR [rdi+1248]
adc r13, QWORD PTR [rdi+1256]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1216], r8
mov QWORD PTR [rdi+1224], r9
mov QWORD PTR [rdi+1232], r10
mov QWORD PTR [rdi+1240], r11
mov QWORD PTR [rdi+1248], r12
mov QWORD PTR [rdi+1256], r13
mov r12, rsi
mov esi, 1264
mov edx, 736
mov ecx, 1216
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1168]
sbb r9, QWORD PTR [rdi+1176]
sbb r10, QWORD PTR [rdi+1184]
sbb r11, QWORD PTR [rdi+1192]
sbb r12, QWORD PTR [rdi+1200]
sbb r13, QWORD PTR [rdi+1208]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
xor r14d, r14d
add r8, QWORD PTR [rdi+1168]
adc r9, QWORD PTR [rdi+1176]
adc r10, QWORD PTR [rdi+1184]
adc r11, QWORD PTR [rdi+1192]
adc r12, QWORD PTR [rdi+1200]
adc r13, QWORD PTR [rdi+1208]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
mov r12, rsi
mov esi, 1312
mov edx, 1312
mov ecx, 880
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
xor r14d, r14d
add r8, QWORD PTR [rdi+1312]
adc r9, QWORD PTR [rdi+1320]
adc r10, QWORD PTR [rdi+1328]
adc r11, QWORD PTR [rdi+1336]
adc r12, QWORD PTR [rdi+1344]
adc r13, QWORD PTR [rdi+1352]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
mov r8, QWORD PTR [rdi+880]
mov r9, QWORD PTR [rdi+888]
mov r10, QWORD PTR [rdi+896]
mov r11, QWORD PTR [rdi+904]
mov r12, QWORD PTR [rdi+912]
mov r13, QWORD PTR [rdi+920]
xor r14d, r14d
add r8, QWORD PTR [rdi+1312]
adc r9, QWORD PTR [rdi+1320]
adc r10, QWORD PTR [rdi+1328]
adc r11, QWORD PTR [rdi+1336]
adc r12, QWORD PTR [rdi+1344]
adc r13, QWORD PTR [rdi+1352]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+1264]
mov r9, QWORD PTR [rdi+1272]
mov r10, QWORD PTR [rdi+1280]
mov r11, QWORD PTR [rdi+1288]
mov r12, QWORD PTR [rdi+1296]
mov r13, QWORD PTR [rdi+1304]
xor r14d, r14d
add r8, QWORD PTR [rdi+1264]
adc r9, QWORD PTR [rdi+1272]
adc r10, QWORD PTR [rdi+1280]
adc r11, QWORD PTR [rdi+1288]
adc r12, QWORD PTR [rdi+1296]
adc r13, QWORD PTR [rdi+1304]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1264], r8
mov QWORD PTR [rdi+1272], r9
mov QWORD PTR [rdi+1280], r10
mov QWORD PTR [rdi+1288], r11
mov QWORD PTR [rdi+1296], r12
mov QWORD PTR [rdi+1304], r13
mov r12, rsi
mov esi, 976
mov edx, 784
mov ecx, 832
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r8, QWORD PTR [rdi+976]
mov r9, QWORD PTR [rdi+984]
mov r10, QWORD PTR [rdi+992]
mov r11, QWORD PTR [rdi+1000]
mov r12, QWORD PTR [rdi+1008]
mov r13, QWORD PTR [rdi+1016]
xor r14d, r14d
add r8, QWORD PTR [rdi+976]
adc r9, QWORD PTR [rdi+984]
adc r10, QWORD PTR [rdi+992]
adc r11, QWORD PTR [rdi+1000]
adc r12, QWORD PTR [rdi+1008]
adc r13, QWORD PTR [rdi+1016]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+976], r8
mov QWORD PTR [rdi+984], r9
mov QWORD PTR [rdi+992], r10
mov QWORD PTR [rdi+1000], r11
mov QWORD PTR [rdi+1008], r12
mov QWORD PTR [rdi+1016], r13
mov r12, rsi
mov esi, 880
mov edx, 1312
mov ecx, 1312
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r8, QWORD PTR [rdi+880]
mov r9, QWORD PTR [rdi+888]
mov r10, QWORD PTR [rdi+896]
mov r11, QWORD PTR [rdi+904]
mov r12, QWORD PTR [rdi+912]
mov r13, QWORD PTR [rdi+920]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
mov r8, QWORD PTR [rdi+880]
mov r9, QWORD PTR [rdi+888]
mov r10, QWORD PTR [rdi+896]
mov r11, QWORD PTR [rdi+904]
mov r12, QWORD PTR [rdi+912]
mov r13, QWORD PTR [rdi+920]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
mov r8, QWORD PTR [rdi+1264]
mov r9, QWORD PTR [rdi+1272]
mov r10, QWORD PTR [rdi+1280]
mov r11, QWORD PTR [rdi+1288]
mov r12, QWORD PTR [rdi+1296]
mov r13, QWORD PTR [rdi+1304]
sub r8, QWORD PTR [rdi+880]
sbb r9, QWORD PTR [rdi+888]
sbb r10, QWORD PTR [rdi+896]
sbb r11, QWORD PTR [rdi+904]
sbb r12, QWORD PTR [rdi+912]
sbb r13, QWORD PTR [rdi+920]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+928], r8
mov QWORD PTR [rdi+936], r9
mov QWORD PTR [rdi+944], r10
mov QWORD PTR [rdi+952], r11
mov QWORD PTR [rdi+960], r12
mov QWORD PTR [rdi+968], r13
mov r12, rsi
mov esi, 928
mov edx, 1312
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r12, rsi
mov esi, 1216
mov edx, 1216
mov ecx, 1216
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r8, QWORD PTR [rdi+1216]
mov r9, QWORD PTR [rdi+1224]
mov r10, QWORD PTR [rdi+1232]
mov r11, QWORD PTR [rdi+1240]
mov r12, QWORD PTR [rdi+1248]
mov r13, QWORD PTR [rdi+1256]
xor r14d, r14d
add r8, QWORD PTR [rdi+1216]
adc r9, QWORD PTR [rdi+1224]
adc r10, QWORD PTR [rdi+1232]
adc r11, QWORD PTR [rdi+1240]
adc r12, QWORD PTR [rdi+1248]
adc r13, QWORD PTR [rdi+1256]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1216], r8
mov QWORD PTR [rdi+1224], r9
mov QWORD PTR [rdi+1232], r10
mov QWORD PTR [rdi+1240], r11
mov QWORD PTR [rdi+1248], r12
mov QWORD PTR [rdi+1256], r13
mov r8, QWORD PTR [rdi+928]
mov r9, QWORD PTR [rdi+936]
mov r10, QWORD PTR [rdi+944]
mov r11, QWORD PTR [rdi+952]
mov r12, QWORD PTR [rdi+960]
mov r13, QWORD PTR [rdi+968]
sub r8, QWORD PTR [rdi+1216]
sbb r9, QWORD PTR [rdi+1224]
sbb r10, QWORD PTR [rdi+1232]
sbb r11, QWORD PTR [rdi+1240]
sbb r12, QWORD PTR [rdi+1248]
sbb r13, QWORD PTR [rdi+1256]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+928], r8
mov QWORD PTR [rdi+936], r9
mov QWORD PTR [rdi+944], r10
mov QWORD PTR [rdi+952], r11
mov QWORD PTR [rdi+960], r12
mov QWORD PTR [rdi+968], r13
23:
21:
ret
.p2align 6
.globl vg_p384_jac_add_cached_adx
vg_p384_jac_add_cached_adx:
movq xmm8, rbp
movq xmm9, r12
movq xmm10, r13
movq xmm11, r14
movq xmm12, r15
mov rdx, QWORD PTR [rdi+832]
or rdx, QWORD PTR [rdi+840]
or rdx, QWORD PTR [rdi+848]
or rdx, QWORD PTR [rdi+856]
or rdx, QWORD PTR [rdi+864]
or rdx, QWORD PTR [rdi+872]
test rdx, rdx
je 20f
mov rdx, QWORD PTR [rdi+1120]
or rdx, QWORD PTR [rdi+1128]
or rdx, QWORD PTR [rdi+1136]
or rdx, QWORD PTR [rdi+1144]
or rdx, QWORD PTR [rdi+1152]
or rdx, QWORD PTR [rdi+1160]
test rdx, rdx
je 22f
mov rdx, QWORD PTR [rdi+832]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1120]
mulx r10, rax, QWORD PTR [rdi+1128]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1136]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1144]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1152]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1160]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+840]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+848]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+856]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+864]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+872]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+976], r14
mov QWORD PTR [rdi+984], r15
mov QWORD PTR [rdi+992], r8
mov QWORD PTR [rdi+1000], r9
mov QWORD PTR [rdi+1008], r10
mov QWORD PTR [rdi+1016], r11
mov rdx, QWORD PTR [rdi+832]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+840]
mulx r10, rax, QWORD PTR [rdi+848]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+856]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+864]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+872]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+840]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+848]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+872]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+848]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+856]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+872]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+856]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+864]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+872]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+864]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+872]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+832]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+840]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+848]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+856]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+864]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+872]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r8
mov QWORD PTR [rdi+1200], r9
mov QWORD PTR [rdi+1208], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1168]
adc r14, QWORD PTR [rdi+1176]
adc r15, QWORD PTR [rdi+1184]
adc r10, QWORD PTR [rdi+1192]
adc r11, QWORD PTR [rdi+1200]
adc r12, QWORD PTR [rdi+1208]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r10
mov QWORD PTR [rdi+1200], r11
mov QWORD PTR [rdi+1208], r12
mov rdx, QWORD PTR [rdi+736]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+6160]
mulx r10, rax, QWORD PTR [rdi+6168]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+6176]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+6184]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+6192]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+6200]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+744]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6160]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+6168]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+6176]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+6184]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+6192]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6200]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+752]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6160]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+6168]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+6176]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+6184]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6192]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+6200]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+760]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6160]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+6168]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+6176]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6184]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+6192]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+6200]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+768]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6160]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+6168]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6176]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+6184]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+6192]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+6200]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+776]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6160]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6168]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+6176]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+6184]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+6192]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+6200]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1264], r14
mov QWORD PTR [rdi+1272], r15
mov QWORD PTR [rdi+1280], r8
mov QWORD PTR [rdi+1288], r9
mov QWORD PTR [rdi+1296], r10
mov QWORD PTR [rdi+1304], r11
mov rdx, QWORD PTR [rdi+1024]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1168]
mulx r10, rax, QWORD PTR [rdi+1176]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1184]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1192]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1200]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1208]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1032]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1040]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1048]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1056]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1064]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1312], r14
mov QWORD PTR [rdi+1320], r15
mov QWORD PTR [rdi+1328], r8
mov QWORD PTR [rdi+1336], r9
mov QWORD PTR [rdi+1344], r10
mov QWORD PTR [rdi+1352], r11
mov rdx, QWORD PTR [rdi+784]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+6208]
mulx r10, rax, QWORD PTR [rdi+6216]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+6224]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+6232]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+6240]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+6248]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+792]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6208]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+6216]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+6224]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+6232]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+6240]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6248]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+800]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6208]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+6216]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+6224]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+6232]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6240]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+6248]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+808]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6208]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+6216]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+6224]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6232]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+6240]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+6248]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+816]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6208]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+6216]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6224]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+6232]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+6240]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+6248]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+824]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+6208]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+6216]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+6224]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+6232]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+6240]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+6248]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1360], r14
mov QWORD PTR [rdi+1368], r15
mov QWORD PTR [rdi+1376], r8
mov QWORD PTR [rdi+1384], r9
mov QWORD PTR [rdi+1392], r10
mov QWORD PTR [rdi+1400], r11
mov rdx, QWORD PTR [rdi+1072]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+832]
mulx r10, rax, QWORD PTR [rdi+840]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+848]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+856]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+864]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+872]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1080]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1088]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1096]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1104]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1112]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1408], r14
mov QWORD PTR [rdi+1416], r15
mov QWORD PTR [rdi+1424], r8
mov QWORD PTR [rdi+1432], r9
mov QWORD PTR [rdi+1440], r10
mov QWORD PTR [rdi+1448], r11
mov rdx, QWORD PTR [rdi+1408]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1168]
mulx r10, rax, QWORD PTR [rdi+1176]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1184]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1192]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1200]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1208]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1416]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1424]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1432]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1440]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1448]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1408], r14
mov QWORD PTR [rdi+1416], r15
mov QWORD PTR [rdi+1424], r8
mov QWORD PTR [rdi+1432], r9
mov QWORD PTR [rdi+1440], r10
mov QWORD PTR [rdi+1448], r11
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+1408]
mov r9, QWORD PTR [rdi+1416]
mov r10, QWORD PTR [rdi+1424]
mov r11, QWORD PTR [rdi+1432]
mov r12, QWORD PTR [rdi+1440]
mov r13, QWORD PTR [rdi+1448]
sub r8, QWORD PTR [rdi+1360]
sbb r9, QWORD PTR [rdi+1368]
sbb r10, QWORD PTR [rdi+1376]
sbb r11, QWORD PTR [rdi+1384]
sbb r12, QWORD PTR [rdi+1392]
sbb r13, QWORD PTR [rdi+1400]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1408], r8
mov QWORD PTR [rdi+1416], r9
mov QWORD PTR [rdi+1424], r10
mov QWORD PTR [rdi+1432], r11
mov QWORD PTR [rdi+1440], r12
mov QWORD PTR [rdi+1448], r13
call vg_p384_jac_add_tail_adx
jmp 23f
22:
mov rax, QWORD PTR [rdi+736]
mov QWORD PTR [rdi+880], rax
mov rax, QWORD PTR [rdi+744]
mov QWORD PTR [rdi+888], rax
mov rax, QWORD PTR [rdi+752]
mov QWORD PTR [rdi+896], rax
mov rax, QWORD PTR [rdi+760]
mov QWORD PTR [rdi+904], rax
mov rax, QWORD PTR [rdi+768]
mov QWORD PTR [rdi+912], rax
mov rax, QWORD PTR [rdi+776]
mov QWORD PTR [rdi+920], rax
mov rax, QWORD PTR [rdi+784]
mov QWORD PTR [rdi+928], rax
mov rax, QWORD PTR [rdi+792]
mov QWORD PTR [rdi+936], rax
mov rax, QWORD PTR [rdi+800]
mov QWORD PTR [rdi+944], rax
mov rax, QWORD PTR [rdi+808]
mov QWORD PTR [rdi+952], rax
mov rax, QWORD PTR [rdi+816]
mov QWORD PTR [rdi+960], rax
mov rax, QWORD PTR [rdi+824]
mov QWORD PTR [rdi+968], rax
mov rax, QWORD PTR [rdi+832]
mov QWORD PTR [rdi+976], rax
mov rax, QWORD PTR [rdi+840]
mov QWORD PTR [rdi+984], rax
mov rax, QWORD PTR [rdi+848]
mov QWORD PTR [rdi+992], rax
mov rax, QWORD PTR [rdi+856]
mov QWORD PTR [rdi+1000], rax
mov rax, QWORD PTR [rdi+864]
mov QWORD PTR [rdi+1008], rax
mov rax, QWORD PTR [rdi+872]
mov QWORD PTR [rdi+1016], rax
23:
jmp 21f
20:
mov rax, QWORD PTR [rdi+1024]
mov QWORD PTR [rdi+880], rax
mov rax, QWORD PTR [rdi+1032]
mov QWORD PTR [rdi+888], rax
mov rax, QWORD PTR [rdi+1040]
mov QWORD PTR [rdi+896], rax
mov rax, QWORD PTR [rdi+1048]
mov QWORD PTR [rdi+904], rax
mov rax, QWORD PTR [rdi+1056]
mov QWORD PTR [rdi+912], rax
mov rax, QWORD PTR [rdi+1064]
mov QWORD PTR [rdi+920], rax
mov rax, QWORD PTR [rdi+1072]
mov QWORD PTR [rdi+928], rax
mov rax, QWORD PTR [rdi+1080]
mov QWORD PTR [rdi+936], rax
mov rax, QWORD PTR [rdi+1088]
mov QWORD PTR [rdi+944], rax
mov rax, QWORD PTR [rdi+1096]
mov QWORD PTR [rdi+952], rax
mov rax, QWORD PTR [rdi+1104]
mov QWORD PTR [rdi+960], rax
mov rax, QWORD PTR [rdi+1112]
mov QWORD PTR [rdi+968], rax
mov rax, QWORD PTR [rdi+1120]
mov QWORD PTR [rdi+976], rax
mov rax, QWORD PTR [rdi+1128]
mov QWORD PTR [rdi+984], rax
mov rax, QWORD PTR [rdi+1136]
mov QWORD PTR [rdi+992], rax
mov rax, QWORD PTR [rdi+1144]
mov QWORD PTR [rdi+1000], rax
mov rax, QWORD PTR [rdi+1152]
mov QWORD PTR [rdi+1008], rax
mov rax, QWORD PTR [rdi+1160]
mov QWORD PTR [rdi+1016], rax
21:
mov rax, QWORD PTR [rdi+880]
mov QWORD PTR [rdi+736], rax
mov rax, QWORD PTR [rdi+888]
mov QWORD PTR [rdi+744], rax
mov rax, QWORD PTR [rdi+896]
mov QWORD PTR [rdi+752], rax
mov rax, QWORD PTR [rdi+904]
mov QWORD PTR [rdi+760], rax
mov rax, QWORD PTR [rdi+912]
mov QWORD PTR [rdi+768], rax
mov rax, QWORD PTR [rdi+920]
mov QWORD PTR [rdi+776], rax
mov rax, QWORD PTR [rdi+928]
mov QWORD PTR [rdi+784], rax
mov rax, QWORD PTR [rdi+936]
mov QWORD PTR [rdi+792], rax
mov rax, QWORD PTR [rdi+944]
mov QWORD PTR [rdi+800], rax
mov rax, QWORD PTR [rdi+952]
mov QWORD PTR [rdi+808], rax
mov rax, QWORD PTR [rdi+960]
mov QWORD PTR [rdi+816], rax
mov rax, QWORD PTR [rdi+968]
mov QWORD PTR [rdi+824], rax
mov rax, QWORD PTR [rdi+976]
mov QWORD PTR [rdi+832], rax
mov rax, QWORD PTR [rdi+984]
mov QWORD PTR [rdi+840], rax
mov rax, QWORD PTR [rdi+992]
mov QWORD PTR [rdi+848], rax
mov rax, QWORD PTR [rdi+1000]
mov QWORD PTR [rdi+856], rax
mov rax, QWORD PTR [rdi+1008]
mov QWORD PTR [rdi+864], rax
mov rax, QWORD PTR [rdi+1016]
mov QWORD PTR [rdi+872], rax
movq rbp, xmm8
movq r12, xmm9
movq r13, xmm10
movq r14, xmm11
movq r15, xmm12
ret
.p2align 6
.globl vg_p384_jac_add_affine_adx
vg_p384_jac_add_affine_adx:
movq xmm8, rbp
movq xmm9, r12
movq xmm10, r13
movq xmm11, r14
movq xmm12, r15
mov rdx, QWORD PTR [rdi+832]
or rdx, QWORD PTR [rdi+840]
or rdx, QWORD PTR [rdi+848]
or rdx, QWORD PTR [rdi+856]
or rdx, QWORD PTR [rdi+864]
or rdx, QWORD PTR [rdi+872]
test rdx, rdx
je 20f
mov rax, QWORD PTR [rdi+736]
mov QWORD PTR [rdi+1264], rax
mov rax, QWORD PTR [rdi+744]
mov QWORD PTR [rdi+1272], rax
mov rax, QWORD PTR [rdi+752]
mov QWORD PTR [rdi+1280], rax
mov rax, QWORD PTR [rdi+760]
mov QWORD PTR [rdi+1288], rax
mov rax, QWORD PTR [rdi+768]
mov QWORD PTR [rdi+1296], rax
mov rax, QWORD PTR [rdi+776]
mov QWORD PTR [rdi+1304], rax
mov rax, QWORD PTR [rdi+784]
mov QWORD PTR [rdi+1360], rax
mov rax, QWORD PTR [rdi+792]
mov QWORD PTR [rdi+1368], rax
mov rax, QWORD PTR [rdi+800]
mov QWORD PTR [rdi+1376], rax
mov rax, QWORD PTR [rdi+808]
mov QWORD PTR [rdi+1384], rax
mov rax, QWORD PTR [rdi+816]
mov QWORD PTR [rdi+1392], rax
mov rax, QWORD PTR [rdi+824]
mov QWORD PTR [rdi+1400], rax
mov rax, QWORD PTR [rdi+832]
mov QWORD PTR [rdi+976], rax
mov rax, QWORD PTR [rdi+840]
mov QWORD PTR [rdi+984], rax
mov rax, QWORD PTR [rdi+848]
mov QWORD PTR [rdi+992], rax
mov rax, QWORD PTR [rdi+856]
mov QWORD PTR [rdi+1000], rax
mov rax, QWORD PTR [rdi+864]
mov QWORD PTR [rdi+1008], rax
mov rax, QWORD PTR [rdi+872]
mov QWORD PTR [rdi+1016], rax
mov rdx, QWORD PTR [rdi+832]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+840]
mulx r10, rax, QWORD PTR [rdi+848]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+856]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+864]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+872]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+840]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+848]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+872]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+848]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+856]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+872]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+856]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+864]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+872]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+864]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+872]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+832]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+840]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+848]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+856]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+864]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+872]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r8
mov QWORD PTR [rdi+1200], r9
mov QWORD PTR [rdi+1208], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1168]
adc r14, QWORD PTR [rdi+1176]
adc r15, QWORD PTR [rdi+1184]
adc r10, QWORD PTR [rdi+1192]
adc r11, QWORD PTR [rdi+1200]
adc r12, QWORD PTR [rdi+1208]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r10
mov QWORD PTR [rdi+1200], r11
mov QWORD PTR [rdi+1208], r12
mov rdx, QWORD PTR [rdi+1024]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1168]
mulx r10, rax, QWORD PTR [rdi+1176]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1184]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1192]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1200]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1208]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1032]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1040]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1048]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1056]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1064]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1312], r14
mov QWORD PTR [rdi+1320], r15
mov QWORD PTR [rdi+1328], r8
mov QWORD PTR [rdi+1336], r9
mov QWORD PTR [rdi+1344], r10
mov QWORD PTR [rdi+1352], r11
mov rdx, QWORD PTR [rdi+1072]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+832]
mulx r10, rax, QWORD PTR [rdi+840]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+848]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+856]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+864]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+872]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1080]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1088]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1096]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1104]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1112]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+832]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+840]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+848]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+856]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+864]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+872]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1408], r14
mov QWORD PTR [rdi+1416], r15
mov QWORD PTR [rdi+1424], r8
mov QWORD PTR [rdi+1432], r9
mov QWORD PTR [rdi+1440], r10
mov QWORD PTR [rdi+1448], r11
mov rdx, QWORD PTR [rdi+1408]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1168]
mulx r10, rax, QWORD PTR [rdi+1176]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1184]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1192]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1200]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1208]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1416]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1424]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1432]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1440]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1448]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1408], r14
mov QWORD PTR [rdi+1416], r15
mov QWORD PTR [rdi+1424], r8
mov QWORD PTR [rdi+1432], r9
mov QWORD PTR [rdi+1440], r10
mov QWORD PTR [rdi+1448], r11
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
sub r8, QWORD PTR [rdi+1264]
sbb r9, QWORD PTR [rdi+1272]
sbb r10, QWORD PTR [rdi+1280]
sbb r11, QWORD PTR [rdi+1288]
sbb r12, QWORD PTR [rdi+1296]
sbb r13, QWORD PTR [rdi+1304]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+1408]
mov r9, QWORD PTR [rdi+1416]
mov r10, QWORD PTR [rdi+1424]
mov r11, QWORD PTR [rdi+1432]
mov r12, QWORD PTR [rdi+1440]
mov r13, QWORD PTR [rdi+1448]
sub r8, QWORD PTR [rdi+1360]
sbb r9, QWORD PTR [rdi+1368]
sbb r10, QWORD PTR [rdi+1376]
sbb r11, QWORD PTR [rdi+1384]
sbb r12, QWORD PTR [rdi+1392]
sbb r13, QWORD PTR [rdi+1400]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1408], r8
mov QWORD PTR [rdi+1416], r9
mov QWORD PTR [rdi+1424], r10
mov QWORD PTR [rdi+1432], r11
mov QWORD PTR [rdi+1440], r12
mov QWORD PTR [rdi+1448], r13
call vg_p384_jac_add_tail_adx
jmp 21f
20:
mov rax, QWORD PTR [rdi+1024]
mov QWORD PTR [rdi+880], rax
mov rax, QWORD PTR [rdi+1032]
mov QWORD PTR [rdi+888], rax
mov rax, QWORD PTR [rdi+1040]
mov QWORD PTR [rdi+896], rax
mov rax, QWORD PTR [rdi+1048]
mov QWORD PTR [rdi+904], rax
mov rax, QWORD PTR [rdi+1056]
mov QWORD PTR [rdi+912], rax
mov rax, QWORD PTR [rdi+1064]
mov QWORD PTR [rdi+920], rax
mov rax, QWORD PTR [rdi+1072]
mov QWORD PTR [rdi+928], rax
mov rax, QWORD PTR [rdi+1080]
mov QWORD PTR [rdi+936], rax
mov rax, QWORD PTR [rdi+1088]
mov QWORD PTR [rdi+944], rax
mov rax, QWORD PTR [rdi+1096]
mov QWORD PTR [rdi+952], rax
mov rax, QWORD PTR [rdi+1104]
mov QWORD PTR [rdi+960], rax
mov rax, QWORD PTR [rdi+1112]
mov QWORD PTR [rdi+968], rax
mov rax, QWORD PTR [rdi+1120]
mov QWORD PTR [rdi+976], rax
mov rax, QWORD PTR [rdi+1128]
mov QWORD PTR [rdi+984], rax
mov rax, QWORD PTR [rdi+1136]
mov QWORD PTR [rdi+992], rax
mov rax, QWORD PTR [rdi+1144]
mov QWORD PTR [rdi+1000], rax
mov rax, QWORD PTR [rdi+1152]
mov QWORD PTR [rdi+1008], rax
mov rax, QWORD PTR [rdi+1160]
mov QWORD PTR [rdi+1016], rax
21:
mov rax, QWORD PTR [rdi+880]
mov QWORD PTR [rdi+736], rax
mov rax, QWORD PTR [rdi+888]
mov QWORD PTR [rdi+744], rax
mov rax, QWORD PTR [rdi+896]
mov QWORD PTR [rdi+752], rax
mov rax, QWORD PTR [rdi+904]
mov QWORD PTR [rdi+760], rax
mov rax, QWORD PTR [rdi+912]
mov QWORD PTR [rdi+768], rax
mov rax, QWORD PTR [rdi+920]
mov QWORD PTR [rdi+776], rax
mov rax, QWORD PTR [rdi+928]
mov QWORD PTR [rdi+784], rax
mov rax, QWORD PTR [rdi+936]
mov QWORD PTR [rdi+792], rax
mov rax, QWORD PTR [rdi+944]
mov QWORD PTR [rdi+800], rax
mov rax, QWORD PTR [rdi+952]
mov QWORD PTR [rdi+808], rax
mov rax, QWORD PTR [rdi+960]
mov QWORD PTR [rdi+816], rax
mov rax, QWORD PTR [rdi+968]
mov QWORD PTR [rdi+824], rax
mov rax, QWORD PTR [rdi+976]
mov QWORD PTR [rdi+832], rax
mov rax, QWORD PTR [rdi+984]
mov QWORD PTR [rdi+840], rax
mov rax, QWORD PTR [rdi+992]
mov QWORD PTR [rdi+848], rax
mov rax, QWORD PTR [rdi+1000]
mov QWORD PTR [rdi+856], rax
mov rax, QWORD PTR [rdi+1008]
mov QWORD PTR [rdi+864], rax
mov rax, QWORD PTR [rdi+1016]
mov QWORD PTR [rdi+872], rax
movq rbp, xmm8
movq r12, xmm9
movq r13, xmm10
movq r14, xmm11
movq r15, xmm12
ret
.p2align 6
.globl vg_p384_joint_adx
vg_p384_joint_adx:
mov rax, QWORD PTR [rdi+1888]
mov QWORD PTR [rdi+4096], rax
mov rax, QWORD PTR [rdi+1896]
mov QWORD PTR [rdi+4104], rax
mov rax, QWORD PTR [rdi+1904]
mov QWORD PTR [rdi+4112], rax
mov rax, QWORD PTR [rdi+1912]
mov QWORD PTR [rdi+4120], rax
mov rax, QWORD PTR [rdi+1920]
mov QWORD PTR [rdi+4128], rax
mov rax, QWORD PTR [rdi+1928]
mov QWORD PTR [rdi+4136], rax
mov rax, QWORD PTR [rdi+2128]
mov QWORD PTR [rdi+4144], rax
mov rax, QWORD PTR [rdi+2136]
mov QWORD PTR [rdi+4152], rax
mov rax, QWORD PTR [rdi+2144]
mov QWORD PTR [rdi+4160], rax
mov rax, QWORD PTR [rdi+2152]
mov QWORD PTR [rdi+4168], rax
mov rax, QWORD PTR [rdi+2160]
mov QWORD PTR [rdi+4176], rax
mov rax, QWORD PTR [rdi+2168]
mov QWORD PTR [rdi+4184], rax
mov rax, QWORD PTR [rdi+304]
mov QWORD PTR [rdi+4192], rax
mov rax, QWORD PTR [rdi+312]
mov QWORD PTR [rdi+4200], rax
mov rax, QWORD PTR [rdi+320]
mov QWORD PTR [rdi+4208], rax
mov rax, QWORD PTR [rdi+328]
mov QWORD PTR [rdi+4216], rax
mov rax, QWORD PTR [rdi+336]
mov QWORD PTR [rdi+4224], rax
mov rax, QWORD PTR [rdi+344]
mov QWORD PTR [rdi+4232], rax
mov ebx, 1
mov rdx, QWORD PTR [rdi+1888]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1896]
mulx r10, rax, QWORD PTR [rdi+1904]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1912]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1920]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1928]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1896]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1904]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1912]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1920]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1928]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1904]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1912]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1920]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1928]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1912]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1920]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1928]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1920]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1928]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1888]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1896]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1904]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1912]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1920]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1928]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r8
mov QWORD PTR [rdi+1200], r9
mov QWORD PTR [rdi+1208], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1168]
adc r14, QWORD PTR [rdi+1176]
adc r15, QWORD PTR [rdi+1184]
adc r10, QWORD PTR [rdi+1192]
adc r11, QWORD PTR [rdi+1200]
adc r12, QWORD PTR [rdi+1208]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1168], r13
mov QWORD PTR [rdi+1176], r14
mov QWORD PTR [rdi+1184], r15
mov QWORD PTR [rdi+1192], r10
mov QWORD PTR [rdi+1200], r11
mov QWORD PTR [rdi+1208], r12
mov rdx, QWORD PTR [rdi+2128]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+2136]
mulx r10, rax, QWORD PTR [rdi+2144]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+2152]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+2160]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+2168]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+2136]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+2144]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+2152]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+2160]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+2168]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+2144]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+2152]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+2160]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+2168]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+2152]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+2160]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+2168]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+2160]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+2168]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+2128]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+2136]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+2144]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+2152]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+2160]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+2168]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1216], r13
mov QWORD PTR [rdi+1224], r14
mov QWORD PTR [rdi+1232], r15
mov QWORD PTR [rdi+1240], r8
mov QWORD PTR [rdi+1248], r9
mov QWORD PTR [rdi+1256], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1216]
adc r14, QWORD PTR [rdi+1224]
adc r15, QWORD PTR [rdi+1232]
adc r10, QWORD PTR [rdi+1240]
adc r11, QWORD PTR [rdi+1248]
adc r12, QWORD PTR [rdi+1256]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1216], r13
mov QWORD PTR [rdi+1224], r14
mov QWORD PTR [rdi+1232], r15
mov QWORD PTR [rdi+1240], r10
mov QWORD PTR [rdi+1248], r11
mov QWORD PTR [rdi+1256], r12
mov rdx, QWORD PTR [rdi+1216]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1224]
mulx r10, rax, QWORD PTR [rdi+1232]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1240]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1248]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1256]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1224]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1256]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1232]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1256]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1240]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1256]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1248]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1256]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1216]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1224]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1232]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1240]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1248]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1256]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+784], r13
mov QWORD PTR [rdi+792], r14
mov QWORD PTR [rdi+800], r15
mov QWORD PTR [rdi+808], r8
mov QWORD PTR [rdi+816], r9
mov QWORD PTR [rdi+824], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+784]
adc r14, QWORD PTR [rdi+792]
adc r15, QWORD PTR [rdi+800]
adc r10, QWORD PTR [rdi+808]
adc r11, QWORD PTR [rdi+816]
adc r12, QWORD PTR [rdi+824]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+784], r13
mov QWORD PTR [rdi+792], r14
mov QWORD PTR [rdi+800], r15
mov QWORD PTR [rdi+808], r10
mov QWORD PTR [rdi+816], r11
mov QWORD PTR [rdi+824], r12
mov rdx, QWORD PTR [rdi+1888]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1216]
mulx r10, rax, QWORD PTR [rdi+1224]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1232]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1240]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1248]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1256]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1896]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1904]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1912]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1920]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1928]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+736], r14
mov QWORD PTR [rdi+744], r15
mov QWORD PTR [rdi+752], r8
mov QWORD PTR [rdi+760], r9
mov QWORD PTR [rdi+768], r10
mov QWORD PTR [rdi+776], r11
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
xor r14d, r14d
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
xor r14d, r14d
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov r8, QWORD PTR [rdi+1168]
mov r9, QWORD PTR [rdi+1176]
mov r10, QWORD PTR [rdi+1184]
mov r11, QWORD PTR [rdi+1192]
mov r12, QWORD PTR [rdi+1200]
mov r13, QWORD PTR [rdi+1208]
sub r8, QWORD PTR [rdi+304]
sbb r9, QWORD PTR [rdi+312]
sbb r10, QWORD PTR [rdi+320]
sbb r11, QWORD PTR [rdi+328]
sbb r12, QWORD PTR [rdi+336]
sbb r13, QWORD PTR [rdi+344]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1264], r8
mov QWORD PTR [rdi+1272], r9
mov QWORD PTR [rdi+1280], r10
mov QWORD PTR [rdi+1288], r11
mov QWORD PTR [rdi+1296], r12
mov QWORD PTR [rdi+1304], r13
mov r8, QWORD PTR [rdi+1264]
mov r9, QWORD PTR [rdi+1272]
mov r10, QWORD PTR [rdi+1280]
mov r11, QWORD PTR [rdi+1288]
mov r12, QWORD PTR [rdi+1296]
mov r13, QWORD PTR [rdi+1304]
xor r14d, r14d
add r8, QWORD PTR [rdi+1264]
adc r9, QWORD PTR [rdi+1272]
adc r10, QWORD PTR [rdi+1280]
adc r11, QWORD PTR [rdi+1288]
adc r12, QWORD PTR [rdi+1296]
adc r13, QWORD PTR [rdi+1304]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov r8, QWORD PTR [rdi+1312]
mov r9, QWORD PTR [rdi+1320]
mov r10, QWORD PTR [rdi+1328]
mov r11, QWORD PTR [rdi+1336]
mov r12, QWORD PTR [rdi+1344]
mov r13, QWORD PTR [rdi+1352]
xor r14d, r14d
add r8, QWORD PTR [rdi+1264]
adc r9, QWORD PTR [rdi+1272]
adc r10, QWORD PTR [rdi+1280]
adc r11, QWORD PTR [rdi+1288]
adc r12, QWORD PTR [rdi+1296]
adc r13, QWORD PTR [rdi+1304]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1264], r8
mov QWORD PTR [rdi+1272], r9
mov QWORD PTR [rdi+1280], r10
mov QWORD PTR [rdi+1288], r11
mov QWORD PTR [rdi+1296], r12
mov QWORD PTR [rdi+1304], r13
mov rdx, QWORD PTR [rdi+1264]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1272]
mulx r10, rax, QWORD PTR [rdi+1280]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1288]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1296]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1304]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1272]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1304]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1280]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1304]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1288]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1304]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1296]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1304]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1264]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1272]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1280]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1288]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1296]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1304]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1024], r13
mov QWORD PTR [rdi+1032], r14
mov QWORD PTR [rdi+1040], r15
mov QWORD PTR [rdi+1048], r8
mov QWORD PTR [rdi+1056], r9
mov QWORD PTR [rdi+1064], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1024]
adc r14, QWORD PTR [rdi+1032]
adc r15, QWORD PTR [rdi+1040]
adc r10, QWORD PTR [rdi+1048]
adc r11, QWORD PTR [rdi+1056]
adc r12, QWORD PTR [rdi+1064]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1024], r13
mov QWORD PTR [rdi+1032], r14
mov QWORD PTR [rdi+1040], r15
mov QWORD PTR [rdi+1048], r10
mov QWORD PTR [rdi+1056], r11
mov QWORD PTR [rdi+1064], r12
mov r8, QWORD PTR [rdi+1024]
mov r9, QWORD PTR [rdi+1032]
mov r10, QWORD PTR [rdi+1040]
mov r11, QWORD PTR [rdi+1048]
mov r12, QWORD PTR [rdi+1056]
mov r13, QWORD PTR [rdi+1064]
sub r8, QWORD PTR [rdi+736]
sbb r9, QWORD PTR [rdi+744]
sbb r10, QWORD PTR [rdi+752]
sbb r11, QWORD PTR [rdi+760]
sbb r12, QWORD PTR [rdi+768]
sbb r13, QWORD PTR [rdi+776]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1024], r8
mov QWORD PTR [rdi+1032], r9
mov QWORD PTR [rdi+1040], r10
mov QWORD PTR [rdi+1048], r11
mov QWORD PTR [rdi+1056], r12
mov QWORD PTR [rdi+1064], r13
mov r8, QWORD PTR [rdi+1024]
mov r9, QWORD PTR [rdi+1032]
mov r10, QWORD PTR [rdi+1040]
mov r11, QWORD PTR [rdi+1048]
mov r12, QWORD PTR [rdi+1056]
mov r13, QWORD PTR [rdi+1064]
sub r8, QWORD PTR [rdi+736]
sbb r9, QWORD PTR [rdi+744]
sbb r10, QWORD PTR [rdi+752]
sbb r11, QWORD PTR [rdi+760]
sbb r12, QWORD PTR [rdi+768]
sbb r13, QWORD PTR [rdi+776]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1024], r8
mov QWORD PTR [rdi+1032], r9
mov QWORD PTR [rdi+1040], r10
mov QWORD PTR [rdi+1048], r11
mov QWORD PTR [rdi+1056], r12
mov QWORD PTR [rdi+1064], r13
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1024]
sbb r9, QWORD PTR [rdi+1032]
sbb r10, QWORD PTR [rdi+1040]
sbb r11, QWORD PTR [rdi+1048]
sbb r12, QWORD PTR [rdi+1056]
sbb r13, QWORD PTR [rdi+1064]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1312], r8
mov QWORD PTR [rdi+1320], r9
mov QWORD PTR [rdi+1328], r10
mov QWORD PTR [rdi+1336], r11
mov QWORD PTR [rdi+1344], r12
mov QWORD PTR [rdi+1352], r13
mov rdx, QWORD PTR [rdi+1264]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1312]
mulx r10, rax, QWORD PTR [rdi+1320]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1328]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1336]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1344]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1352]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1272]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1280]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1288]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1296]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1304]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1312]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1320]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1328]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1336]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1344]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1352]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1072], r14
mov QWORD PTR [rdi+1080], r15
mov QWORD PTR [rdi+1088], r8
mov QWORD PTR [rdi+1096], r9
mov QWORD PTR [rdi+1104], r10
mov QWORD PTR [rdi+1112], r11
mov r8, QWORD PTR [rdi+784]
mov r9, QWORD PTR [rdi+792]
mov r10, QWORD PTR [rdi+800]
mov r11, QWORD PTR [rdi+808]
mov r12, QWORD PTR [rdi+816]
mov r13, QWORD PTR [rdi+824]
xor r14d, r14d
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov r8, QWORD PTR [rdi+784]
mov r9, QWORD PTR [rdi+792]
mov r10, QWORD PTR [rdi+800]
mov r11, QWORD PTR [rdi+808]
mov r12, QWORD PTR [rdi+816]
mov r13, QWORD PTR [rdi+824]
xor r14d, r14d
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov r8, QWORD PTR [rdi+784]
mov r9, QWORD PTR [rdi+792]
mov r10, QWORD PTR [rdi+800]
mov r11, QWORD PTR [rdi+808]
mov r12, QWORD PTR [rdi+816]
mov r13, QWORD PTR [rdi+824]
xor r14d, r14d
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov r8, QWORD PTR [rdi+1072]
mov r9, QWORD PTR [rdi+1080]
mov r10, QWORD PTR [rdi+1088]
mov r11, QWORD PTR [rdi+1096]
mov r12, QWORD PTR [rdi+1104]
mov r13, QWORD PTR [rdi+1112]
sub r8, QWORD PTR [rdi+784]
sbb r9, QWORD PTR [rdi+792]
sbb r10, QWORD PTR [rdi+800]
sbb r11, QWORD PTR [rdi+808]
sbb r12, QWORD PTR [rdi+816]
sbb r13, QWORD PTR [rdi+824]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1072], r8
mov QWORD PTR [rdi+1080], r9
mov QWORD PTR [rdi+1088], r10
mov QWORD PTR [rdi+1096], r11
mov QWORD PTR [rdi+1104], r12
mov QWORD PTR [rdi+1112], r13
mov r8, QWORD PTR [rdi+2128]
mov r9, QWORD PTR [rdi+2136]
mov r10, QWORD PTR [rdi+2144]
mov r11, QWORD PTR [rdi+2152]
mov r12, QWORD PTR [rdi+2160]
mov r13, QWORD PTR [rdi+2168]
xor r14d, r14d
add r8, QWORD PTR [rdi+2128]
adc r9, QWORD PTR [rdi+2136]
adc r10, QWORD PTR [rdi+2144]
adc r11, QWORD PTR [rdi+2152]
adc r12, QWORD PTR [rdi+2160]
adc r13, QWORD PTR [rdi+2168]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], r9
mov QWORD PTR [rdi+848], r10
mov QWORD PTR [rdi+856], r11
mov QWORD PTR [rdi+864], r12
mov QWORD PTR [rdi+872], r13
20:
mov r8, QWORD PTR [rdi+1024]
mov r9, QWORD PTR [rdi+1032]
mov r10, QWORD PTR [rdi+1040]
mov r11, QWORD PTR [rdi+1048]
mov r12, QWORD PTR [rdi+1056]
mov r13, QWORD PTR [rdi+1064]
sub r8, QWORD PTR [rdi+736]
sbb r9, QWORD PTR [rdi+744]
sbb r10, QWORD PTR [rdi+752]
sbb r11, QWORD PTR [rdi+760]
sbb r12, QWORD PTR [rdi+768]
sbb r13, QWORD PTR [rdi+776]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1168], r8
mov QWORD PTR [rdi+1176], r9
mov QWORD PTR [rdi+1184], r10
mov QWORD PTR [rdi+1192], r11
mov QWORD PTR [rdi+1200], r12
mov QWORD PTR [rdi+1208], r13
mov rdx, QWORD PTR [rdi+1168]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1176]
mulx r10, rax, QWORD PTR [rdi+1184]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1192]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1200]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1208]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1176]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1208]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1184]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1208]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1192]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1208]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1200]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1208]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1168]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1176]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1184]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1192]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1200]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1208]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1216], r13
mov QWORD PTR [rdi+1224], r14
mov QWORD PTR [rdi+1232], r15
mov QWORD PTR [rdi+1240], r8
mov QWORD PTR [rdi+1248], r9
mov QWORD PTR [rdi+1256], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1216]
adc r14, QWORD PTR [rdi+1224]
adc r15, QWORD PTR [rdi+1232]
adc r10, QWORD PTR [rdi+1240]
adc r11, QWORD PTR [rdi+1248]
adc r12, QWORD PTR [rdi+1256]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1216], r13
mov QWORD PTR [rdi+1224], r14
mov QWORD PTR [rdi+1232], r15
mov QWORD PTR [rdi+1240], r10
mov QWORD PTR [rdi+1248], r11
mov QWORD PTR [rdi+1256], r12
mov rdx, QWORD PTR [rdi+832]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1168]
mulx r10, rax, QWORD PTR [rdi+1176]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1184]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1192]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1200]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1208]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+840]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+848]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+856]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+864]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+872]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1168]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1176]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1184]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1192]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1200]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1208]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+832], r14
mov QWORD PTR [rdi+840], r15
mov QWORD PTR [rdi+848], r8
mov QWORD PTR [rdi+856], r9
mov QWORD PTR [rdi+864], r10
mov QWORD PTR [rdi+872], r11
mov rdx, QWORD PTR [rdi+1024]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1216]
mulx r10, rax, QWORD PTR [rdi+1224]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1232]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1240]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1248]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1256]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1032]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1040]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1048]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1056]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1064]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1024], r14
mov QWORD PTR [rdi+1032], r15
mov QWORD PTR [rdi+1040], r8
mov QWORD PTR [rdi+1048], r9
mov QWORD PTR [rdi+1056], r10
mov QWORD PTR [rdi+1064], r11
mov rdx, QWORD PTR [rdi+736]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1216]
mulx r10, rax, QWORD PTR [rdi+1224]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1232]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1240]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1248]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1256]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+744]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+752]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+760]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+768]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+776]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1216]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1224]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1232]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1240]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1248]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1256]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1312], r14
mov QWORD PTR [rdi+1320], r15
mov QWORD PTR [rdi+1328], r8
mov QWORD PTR [rdi+1336], r9
mov QWORD PTR [rdi+1344], r10
mov QWORD PTR [rdi+1352], r11
mov r8, QWORD PTR [rdi+1072]
mov r9, QWORD PTR [rdi+1080]
mov r10, QWORD PTR [rdi+1088]
mov r11, QWORD PTR [rdi+1096]
mov r12, QWORD PTR [rdi+1104]
mov r13, QWORD PTR [rdi+1112]
sub r8, QWORD PTR [rdi+784]
sbb r9, QWORD PTR [rdi+792]
sbb r10, QWORD PTR [rdi+800]
sbb r11, QWORD PTR [rdi+808]
sbb r12, QWORD PTR [rdi+816]
sbb r13, QWORD PTR [rdi+824]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1360], r8
mov QWORD PTR [rdi+1368], r9
mov QWORD PTR [rdi+1376], r10
mov QWORD PTR [rdi+1384], r11
mov QWORD PTR [rdi+1392], r12
mov QWORD PTR [rdi+1400], r13
mov rdx, QWORD PTR [rdi+1360]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1368]
mulx r10, rax, QWORD PTR [rdi+1376]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1384]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1392]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1400]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1368]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1376]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1384]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1392]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1400]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1376]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1384]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1392]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1400]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1384]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1392]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1400]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1392]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1400]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1360]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1368]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1376]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1384]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1392]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1400]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1408], r13
mov QWORD PTR [rdi+1416], r14
mov QWORD PTR [rdi+1424], r15
mov QWORD PTR [rdi+1432], r8
mov QWORD PTR [rdi+1440], r9
mov QWORD PTR [rdi+1448], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1408]
adc r14, QWORD PTR [rdi+1416]
adc r15, QWORD PTR [rdi+1424]
adc r10, QWORD PTR [rdi+1432]
adc r11, QWORD PTR [rdi+1440]
adc r12, QWORD PTR [rdi+1448]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1408], r13
mov QWORD PTR [rdi+1416], r14
mov QWORD PTR [rdi+1424], r15
mov QWORD PTR [rdi+1432], r10
mov QWORD PTR [rdi+1440], r11
mov QWORD PTR [rdi+1448], r12
mov r8, QWORD PTR [rdi+1024]
mov r9, QWORD PTR [rdi+1032]
mov r10, QWORD PTR [rdi+1040]
mov r11, QWORD PTR [rdi+1048]
mov r12, QWORD PTR [rdi+1056]
mov r13, QWORD PTR [rdi+1064]
sub r8, QWORD PTR [rdi+1312]
sbb r9, QWORD PTR [rdi+1320]
sbb r10, QWORD PTR [rdi+1328]
sbb r11, QWORD PTR [rdi+1336]
sbb r12, QWORD PTR [rdi+1344]
sbb r13, QWORD PTR [rdi+1352]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1264], r8
mov QWORD PTR [rdi+1272], r9
mov QWORD PTR [rdi+1280], r10
mov QWORD PTR [rdi+1288], r11
mov QWORD PTR [rdi+1296], r12
mov QWORD PTR [rdi+1304], r13
mov rdx, QWORD PTR [rdi+1072]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1264]
mulx r10, rax, QWORD PTR [rdi+1272]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1280]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1288]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1296]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1304]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1080]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1088]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1096]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1104]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1112]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1264]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1272]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1280]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1288]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1296]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1304]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1072], r14
mov QWORD PTR [rdi+1080], r15
mov QWORD PTR [rdi+1088], r8
mov QWORD PTR [rdi+1096], r9
mov QWORD PTR [rdi+1104], r10
mov QWORD PTR [rdi+1112], r11
mov r8, QWORD PTR [rdi+1408]
mov r9, QWORD PTR [rdi+1416]
mov r10, QWORD PTR [rdi+1424]
mov r11, QWORD PTR [rdi+1432]
mov r12, QWORD PTR [rdi+1440]
mov r13, QWORD PTR [rdi+1448]
sub r8, QWORD PTR [rdi+1024]
sbb r9, QWORD PTR [rdi+1032]
sbb r10, QWORD PTR [rdi+1040]
sbb r11, QWORD PTR [rdi+1048]
sbb r12, QWORD PTR [rdi+1056]
sbb r13, QWORD PTR [rdi+1064]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1312]
sbb r9, QWORD PTR [rdi+1320]
sbb r10, QWORD PTR [rdi+1328]
sbb r11, QWORD PTR [rdi+1336]
sbb r12, QWORD PTR [rdi+1344]
sbb r13, QWORD PTR [rdi+1352]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+736], r8
mov QWORD PTR [rdi+744], r9
mov QWORD PTR [rdi+752], r10
mov QWORD PTR [rdi+760], r11
mov QWORD PTR [rdi+768], r12
mov QWORD PTR [rdi+776], r13
mov r8, QWORD PTR [rdi+1024]
mov r9, QWORD PTR [rdi+1032]
mov r10, QWORD PTR [rdi+1040]
mov r11, QWORD PTR [rdi+1048]
mov r12, QWORD PTR [rdi+1056]
mov r13, QWORD PTR [rdi+1064]
sub r8, QWORD PTR [rdi+736]
sbb r9, QWORD PTR [rdi+744]
sbb r10, QWORD PTR [rdi+752]
sbb r11, QWORD PTR [rdi+760]
sbb r12, QWORD PTR [rdi+768]
sbb r13, QWORD PTR [rdi+776]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov rdx, QWORD PTR [rdi+1360]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+784]
mulx r10, rax, QWORD PTR [rdi+792]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+800]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+808]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+816]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+824]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1368]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+784]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1376]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+784]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1384]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+784]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1392]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+784]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1400]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+784]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+792]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+800]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+808]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+816]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+824]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+784], r14
mov QWORD PTR [rdi+792], r15
mov QWORD PTR [rdi+800], r8
mov QWORD PTR [rdi+808], r9
mov QWORD PTR [rdi+816], r10
mov QWORD PTR [rdi+824], r11
mov r8, QWORD PTR [rdi+784]
mov r9, QWORD PTR [rdi+792]
mov r10, QWORD PTR [rdi+800]
mov r11, QWORD PTR [rdi+808]
mov r12, QWORD PTR [rdi+816]
mov r13, QWORD PTR [rdi+824]
sub r8, QWORD PTR [rdi+1072]
sbb r9, QWORD PTR [rdi+1080]
sbb r10, QWORD PTR [rdi+1088]
sbb r11, QWORD PTR [rdi+1096]
sbb r12, QWORD PTR [rdi+1104]
sbb r13, QWORD PTR [rdi+1112]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+784], r8
mov QWORD PTR [rdi+792], r9
mov QWORD PTR [rdi+800], r10
mov QWORD PTR [rdi+808], r11
mov QWORD PTR [rdi+816], r12
mov QWORD PTR [rdi+824], r13
mov rax, rbx
mov ecx, 144
mul rcx
mov rdx, rdi
add rdx, 4096
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdi+736]
movdqu XMMWORD PTR [rdx], xmm0
movdqu xmm1, XMMWORD PTR [rdi+752]
movdqu XMMWORD PTR [rdx+16], xmm1
movdqu xmm2, XMMWORD PTR [rdi+768]
movdqu XMMWORD PTR [rdx+32], xmm2
movdqu xmm3, XMMWORD PTR [rdi+784]
movdqu XMMWORD PTR [rdx+48], xmm3
movdqu xmm4, XMMWORD PTR [rdi+800]
movdqu XMMWORD PTR [rdx+64], xmm4
movdqu xmm5, XMMWORD PTR [rdi+816]
movdqu XMMWORD PTR [rdx+80], xmm5
movdqu xmm6, XMMWORD PTR [rdi+832]
movdqu XMMWORD PTR [rdx+96], xmm6
movdqu xmm7, XMMWORD PTR [rdi+848]
movdqu XMMWORD PTR [rdx+112], xmm7
movdqu xmm8, XMMWORD PTR [rdi+864]
movdqu XMMWORD PTR [rdx+128], xmm8
add rbx, 1
cmp rbx, 8
jb 20b
mov rax, QWORD PTR [rdi+1024]
mov QWORD PTR [rdi+5248], rax
mov rax, QWORD PTR [rdi+1032]
mov QWORD PTR [rdi+5256], rax
mov rax, QWORD PTR [rdi+1040]
mov QWORD PTR [rdi+5264], rax
mov rax, QWORD PTR [rdi+1048]
mov QWORD PTR [rdi+5272], rax
mov rax, QWORD PTR [rdi+1056]
mov QWORD PTR [rdi+5280], rax
mov rax, QWORD PTR [rdi+1064]
mov QWORD PTR [rdi+5288], rax
mov rax, QWORD PTR [rdi+1072]
mov QWORD PTR [rdi+5296], rax
mov rax, QWORD PTR [rdi+1080]
mov QWORD PTR [rdi+5304], rax
mov rax, QWORD PTR [rdi+1088]
mov QWORD PTR [rdi+5312], rax
mov rax, QWORD PTR [rdi+1096]
mov QWORD PTR [rdi+5320], rax
mov rax, QWORD PTR [rdi+1104]
mov QWORD PTR [rdi+5328], rax
mov rax, QWORD PTR [rdi+1112]
mov QWORD PTR [rdi+5336], rax
mov rax, QWORD PTR [rdi+832]
mov QWORD PTR [rdi+5344], rax
mov rax, QWORD PTR [rdi+840]
mov QWORD PTR [rdi+5352], rax
mov rax, QWORD PTR [rdi+848]
mov QWORD PTR [rdi+5360], rax
mov rax, QWORD PTR [rdi+856]
mov QWORD PTR [rdi+5368], rax
mov rax, QWORD PTR [rdi+864]
mov QWORD PTR [rdi+5376], rax
mov rax, QWORD PTR [rdi+872]
mov QWORD PTR [rdi+5384], rax
xor ebx, ebx
21:
mov rax, rbx
mov ecx, 144
mul rcx
mov rdx, rdi
add rdx, 4096
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdx+96]
movdqu XMMWORD PTR [rdi+1120], xmm0
movdqu xmm1, XMMWORD PTR [rdx+112]
movdqu XMMWORD PTR [rdi+1136], xmm1
movdqu xmm2, XMMWORD PTR [rdx+128]
movdqu XMMWORD PTR [rdi+1152], xmm2
mov rdx, QWORD PTR [rdi+1120]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1128]
mulx r10, rax, QWORD PTR [rdi+1136]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1144]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1152]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1160]
adcx r12, rax
adcx r13, rbp
mov QWORD PTR [rdi+4056], r8
mov QWORD PTR [rdi+4064], r9
mov rdx, QWORD PTR [rdi+1128]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r12, rax
adcx r13, rcx
mulx r14, rax, QWORD PTR [rdi+1160]
adox r13, rax
adcx r14, rbp
adox r14, rbp
mov rdx, QWORD PTR [rdi+1136]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r13, rax
adcx r14, rcx
mulx r15, rax, QWORD PTR [rdi+1160]
adox r14, rax
adcx r15, rbp
adox r15, rbp
mov rdx, QWORD PTR [rdi+1144]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r14, rax
adcx r15, rcx
mulx r8, rax, QWORD PTR [rdi+1160]
adox r15, rax
adcx r8, rbp
adox r8, rbp
mov rdx, QWORD PTR [rdi+1152]
xor ebp, ebp
mulx r9, rax, QWORD PTR [rdi+1160]
adox r8, rax
adcx r9, rbp
adox r9, rbp
xor ebp, ebp
mov rdx, QWORD PTR [rdi+1120]
mulx rcx, rax, rdx
adcx rbp, rbp
adox rbp, rax
mov QWORD PTR [rdi+4048], rbp
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+1128]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4064], rdx
adcx r10, r10
adox r10, rcx
mov rdx, QWORD PTR [rdi+1136]
mulx rcx, rax, rdx
adcx r11, r11
adox r11, rax
adcx r12, r12
adox r12, rcx
mov rdx, QWORD PTR [rdi+1144]
mulx rcx, rax, rdx
adcx r13, r13
adox r13, rax
adcx r14, r14
adox r14, rcx
mov rdx, QWORD PTR [rdi+1152]
mulx rcx, rax, rdx
adcx r15, r15
adox r15, rax
adcx r8, r8
adox r8, rcx
mov rdx, QWORD PTR [rdi+1160]
mulx rcx, rax, rdx
adcx r9, r9
adox r9, rax
mov edx, 0
adcx rcx, rdx
adox rcx, rdx
mov QWORD PTR [rdi+1024], r13
mov QWORD PTR [rdi+1032], r14
mov QWORD PTR [rdi+1040], r15
mov QWORD PTR [rdi+1048], r8
mov QWORD PTR [rdi+1056], r9
mov QWORD PTR [rdi+1064], rcx
mov r13, QWORD PTR [rdi+4048]
mov r14, QWORD PTR [rdi+4056]
mov r15, QWORD PTR [rdi+4064]
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r10, rbp
sbb r11, 0
sbb r12, 0
mov r13, rdx
sbb r13, 0
movabs rdx, 4294967297
imul rdx, r14
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r14, rcx
xor ebp, ebp
add rax, r14
adc rcx, rdx
adc rbp, rbp
sub r15, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
mov r14, rdx
sbb r14, 0
movabs rdx, 4294967297
imul rdx, r15
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r15, rcx
xor ebp, ebp
add rax, r15
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
mov r15, rdx
sbb r15, 0
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
mov r10, rdx
sbb r10, 0
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r10, 0
mov r11, rdx
sbb r11, 0
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r10, 0
sbb r11, 0
mov r12, rdx
sbb r12, 0
xor r8d, r8d
add r13, QWORD PTR [rdi+1024]
adc r14, QWORD PTR [rdi+1032]
adc r15, QWORD PTR [rdi+1040]
adc r10, QWORD PTR [rdi+1048]
adc r11, QWORD PTR [rdi+1056]
adc r12, QWORD PTR [rdi+1064]
adc r8, 0
sub r13, QWORD PTR [rdi+64]
sbb r14, QWORD PTR [rdi+72]
sbb r15, QWORD PTR [rdi+80]
sbb r10, QWORD PTR [rdi+88]
sbb r11, QWORD PTR [rdi+96]
sbb r12, QWORD PTR [rdi+104]
sbb r8, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r13, rcx
adc r14, rdx
adc r15, rbp
adc r10, rax
adc r11, rax
adc r12, rax
mov QWORD PTR [rdi+1024], r13
mov QWORD PTR [rdi+1032], r14
mov QWORD PTR [rdi+1040], r15
mov QWORD PTR [rdi+1048], r10
mov QWORD PTR [rdi+1056], r11
mov QWORD PTR [rdi+1064], r12
mov rdx, QWORD PTR [rdi+1024]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1120]
mulx r10, rax, QWORD PTR [rdi+1128]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1136]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1144]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1152]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1160]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1032]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1040]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1048]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1056]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1064]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1120]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1128]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1136]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1144]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1152]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1160]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1072], r14
mov QWORD PTR [rdi+1080], r15
mov QWORD PTR [rdi+1088], r8
mov QWORD PTR [rdi+1096], r9
mov QWORD PTR [rdi+1104], r10
mov QWORD PTR [rdi+1112], r11
mov rax, rbx
mov ecx, 96
mul rcx
mov rdx, rdi
add rdx, 5392
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdi+1024]
movdqu XMMWORD PTR [rdx], xmm0
movdqu xmm1, XMMWORD PTR [rdi+1040]
movdqu XMMWORD PTR [rdx+16], xmm1
movdqu xmm2, XMMWORD PTR [rdi+1056]
movdqu XMMWORD PTR [rdx+32], xmm2
movdqu xmm3, XMMWORD PTR [rdi+1072]
movdqu XMMWORD PTR [rdx+48], xmm3
movdqu xmm4, XMMWORD PTR [rdi+1088]
movdqu XMMWORD PTR [rdx+64], xmm4
movdqu xmm5, XMMWORD PTR [rdi+1104]
movdqu XMMWORD PTR [rdx+80], xmm5
add rbx, 1
cmp rbx, 8
jb 21b
xor eax, eax
mov QWORD PTR [rdi+736], rax
mov QWORD PTR [rdi+744], rax
mov QWORD PTR [rdi+752], rax
mov QWORD PTR [rdi+760], rax
mov QWORD PTR [rdi+768], rax
mov QWORD PTR [rdi+776], rax
movabs rax, -4294967295
mov QWORD PTR [rdi+784], rax
mov eax, -1
mov QWORD PTR [rdi+792], rax
mov eax, 1
mov QWORD PTR [rdi+800], rax
xor eax, eax
mov QWORD PTR [rdi+808], rax
mov QWORD PTR [rdi+816], rax
mov QWORD PTR [rdi+824], rax
xor eax, eax
mov QWORD PTR [rdi+832], rax
mov QWORD PTR [rdi+840], rax
mov QWORD PTR [rdi+848], rax
mov QWORD PTR [rdi+856], rax
mov QWORD PTR [rdi+864], rax
mov QWORD PTR [rdi+872], rax
mov ebx, 385
22:
sub rbx, 1
cmp rbx, 384
je 23f
call vg_p384_double_in_adx
23:
movzx r8d, BYTE PTR [rdi+rbx*1+3568]
test r8, r8
je 24f
cmp r8, 128
jb 25f
mov eax, 256
sub rax, r8
mov r8, rax
mov rax, r8
sub rax, 1
shr rax, 1
mov ecx, 144
mul rcx
mov rdx, rdi
add rdx, 4096
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdx]
movdqu XMMWORD PTR [rdi+1024], xmm0
movdqu xmm1, XMMWORD PTR [rdx+16]
movdqu XMMWORD PTR [rdi+1040], xmm1
movdqu xmm2, XMMWORD PTR [rdx+32]
movdqu XMMWORD PTR [rdi+1056], xmm2
movdqu xmm3, XMMWORD PTR [rdx+48]
movdqu XMMWORD PTR [rdi+1072], xmm3
movdqu xmm4, XMMWORD PTR [rdx+64]
movdqu XMMWORD PTR [rdi+1088], xmm4
movdqu xmm5, XMMWORD PTR [rdx+80]
movdqu XMMWORD PTR [rdi+1104], xmm5
movdqu xmm6, XMMWORD PTR [rdx+96]
movdqu XMMWORD PTR [rdi+1120], xmm6
movdqu xmm7, XMMWORD PTR [rdx+112]
movdqu XMMWORD PTR [rdi+1136], xmm7
movdqu xmm8, XMMWORD PTR [rdx+128]
movdqu XMMWORD PTR [rdi+1152], xmm8
mov rax, r8
sub rax, 1
mov ecx, 48
mul rcx
mov rdx, rdi
add rdx, 5392
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdx]
movdqu XMMWORD PTR [rdi+6160], xmm0
movdqu xmm1, XMMWORD PTR [rdx+16]
movdqu XMMWORD PTR [rdi+6176], xmm1
movdqu xmm2, XMMWORD PTR [rdx+32]
movdqu XMMWORD PTR [rdi+6192], xmm2
movdqu xmm3, XMMWORD PTR [rdx+48]
movdqu XMMWORD PTR [rdi+6208], xmm3
movdqu xmm4, XMMWORD PTR [rdx+64]
movdqu XMMWORD PTR [rdi+6224], xmm4
movdqu xmm5, XMMWORD PTR [rdx+80]
movdqu XMMWORD PTR [rdi+6240], xmm5
mov r8, QWORD PTR [rdi+208]
mov r9, QWORD PTR [rdi+216]
mov r10, QWORD PTR [rdi+224]
mov r11, QWORD PTR [rdi+232]
mov r12, QWORD PTR [rdi+240]
mov r13, QWORD PTR [rdi+248]
sub r8, QWORD PTR [rdi+1072]
sbb r9, QWORD PTR [rdi+1080]
sbb r10, QWORD PTR [rdi+1088]
sbb r11, QWORD PTR [rdi+1096]
sbb r12, QWORD PTR [rdi+1104]
sbb r13, QWORD PTR [rdi+1112]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1072], r8
mov QWORD PTR [rdi+1080], r9
mov QWORD PTR [rdi+1088], r10
mov QWORD PTR [rdi+1096], r11
mov QWORD PTR [rdi+1104], r12
mov QWORD PTR [rdi+1112], r13
jmp 26f
25:
mov rax, r8
sub rax, 1
shr rax, 1
mov ecx, 144
mul rcx
mov rdx, rdi
add rdx, 4096
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdx]
movdqu XMMWORD PTR [rdi+1024], xmm0
movdqu xmm1, XMMWORD PTR [rdx+16]
movdqu XMMWORD PTR [rdi+1040], xmm1
movdqu xmm2, XMMWORD PTR [rdx+32]
movdqu XMMWORD PTR [rdi+1056], xmm2
movdqu xmm3, XMMWORD PTR [rdx+48]
movdqu XMMWORD PTR [rdi+1072], xmm3
movdqu xmm4, XMMWORD PTR [rdx+64]
movdqu XMMWORD PTR [rdi+1088], xmm4
movdqu xmm5, XMMWORD PTR [rdx+80]
movdqu XMMWORD PTR [rdi+1104], xmm5
movdqu xmm6, XMMWORD PTR [rdx+96]
movdqu XMMWORD PTR [rdi+1120], xmm6
movdqu xmm7, XMMWORD PTR [rdx+112]
movdqu XMMWORD PTR [rdi+1136], xmm7
movdqu xmm8, XMMWORD PTR [rdx+128]
movdqu XMMWORD PTR [rdi+1152], xmm8
mov rax, r8
sub rax, 1
mov ecx, 48
mul rcx
mov rdx, rdi
add rdx, 5392
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdx]
movdqu XMMWORD PTR [rdi+6160], xmm0
movdqu xmm1, XMMWORD PTR [rdx+16]
movdqu XMMWORD PTR [rdi+6176], xmm1
movdqu xmm2, XMMWORD PTR [rdx+32]
movdqu XMMWORD PTR [rdi+6192], xmm2
movdqu xmm3, XMMWORD PTR [rdx+48]
movdqu XMMWORD PTR [rdi+6208], xmm3
movdqu xmm4, XMMWORD PTR [rdx+64]
movdqu XMMWORD PTR [rdi+6224], xmm4
movdqu xmm5, XMMWORD PTR [rdx+80]
movdqu XMMWORD PTR [rdi+6240], xmm5
26:
call vg_p384_jac_add_cached_adx
24:
movzx r8d, WORD PTR [rdi+rbx*2+6400]
test r8, r8
je 27f
cmp r8, 256
jb 28f
mov eax, 65536
sub rax, r8
mov r8, rax
mov rax, r8
sub rax, 1
mov ecx, 96
mul rcx
lea rdx, [rip + VG_P384_GTAB]
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdx]
movdqu XMMWORD PTR [rdi+1024], xmm0
movdqu xmm1, XMMWORD PTR [rdx+16]
movdqu XMMWORD PTR [rdi+1040], xmm1
movdqu xmm2, XMMWORD PTR [rdx+32]
movdqu XMMWORD PTR [rdi+1056], xmm2
movdqu xmm3, XMMWORD PTR [rdx+48]
movdqu XMMWORD PTR [rdi+1072], xmm3
movdqu xmm4, XMMWORD PTR [rdx+64]
movdqu XMMWORD PTR [rdi+1088], xmm4
movdqu xmm5, XMMWORD PTR [rdx+80]
movdqu XMMWORD PTR [rdi+1104], xmm5
movabs rax, -4294967295
mov QWORD PTR [rdi+1120], rax
mov eax, -1
mov QWORD PTR [rdi+1128], rax
mov eax, 1
mov QWORD PTR [rdi+1136], rax
xor eax, eax
mov QWORD PTR [rdi+1144], rax
mov QWORD PTR [rdi+1152], rax
mov QWORD PTR [rdi+1160], rax
mov r8, QWORD PTR [rdi+208]
mov r9, QWORD PTR [rdi+216]
mov r10, QWORD PTR [rdi+224]
mov r11, QWORD PTR [rdi+232]
mov r12, QWORD PTR [rdi+240]
mov r13, QWORD PTR [rdi+248]
sub r8, QWORD PTR [rdi+1072]
sbb r9, QWORD PTR [rdi+1080]
sbb r10, QWORD PTR [rdi+1088]
sbb r11, QWORD PTR [rdi+1096]
sbb r12, QWORD PTR [rdi+1104]
sbb r13, QWORD PTR [rdi+1112]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1072], r8
mov QWORD PTR [rdi+1080], r9
mov QWORD PTR [rdi+1088], r10
mov QWORD PTR [rdi+1096], r11
mov QWORD PTR [rdi+1104], r12
mov QWORD PTR [rdi+1112], r13
jmp 29f
28:
mov rax, r8
sub rax, 1
mov ecx, 96
mul rcx
lea rdx, [rip + VG_P384_GTAB]
add rdx, rax
movdqu xmm0, XMMWORD PTR [rdx]
movdqu XMMWORD PTR [rdi+1024], xmm0
movdqu xmm1, XMMWORD PTR [rdx+16]
movdqu XMMWORD PTR [rdi+1040], xmm1
movdqu xmm2, XMMWORD PTR [rdx+32]
movdqu XMMWORD PTR [rdi+1056], xmm2
movdqu xmm3, XMMWORD PTR [rdx+48]
movdqu XMMWORD PTR [rdi+1072], xmm3
movdqu xmm4, XMMWORD PTR [rdx+64]
movdqu XMMWORD PTR [rdi+1088], xmm4
movdqu xmm5, XMMWORD PTR [rdx+80]
movdqu XMMWORD PTR [rdi+1104], xmm5
movabs rax, -4294967295
mov QWORD PTR [rdi+1120], rax
mov eax, -1
mov QWORD PTR [rdi+1128], rax
mov eax, 1
mov QWORD PTR [rdi+1136], rax
xor eax, eax
mov QWORD PTR [rdi+1144], rax
mov QWORD PTR [rdi+1152], rax
mov QWORD PTR [rdi+1160], rax
29:
call vg_p384_jac_add_affine_adx
27:
test rbx, rbx
jne 22b
ret
.p2align 6
.globl vg_ecdsa_p384_verify_tail_adx
vg_ecdsa_p384_verify_tail_adx:
mov r12, rsi
mov esi, 832
mov edx, 832
mov ecx, 832
call vg_p384_mul_mod_p_adx
mov rsi, r12
movabs rax, -8589934591
mov QWORD PTR [rdi+1696], rax
movabs rax, 8589934592
mov QWORD PTR [rdi+1704], rax
movabs rax, -8589934592
mov QWORD PTR [rdi+1712], rax
movabs rax, 8589934592
mov QWORD PTR [rdi+1720], rax
mov eax, 1
mov QWORD PTR [rdi+1728], rax
xor eax, eax
mov QWORD PTR [rdi+1736], rax
movabs rax, 2316802901605165427
mov QWORD PTR [rdi+1456], rax
movabs rax, -2580967570294927855
mov QWORD PTR [rdi+1464], rax
movabs rax, 633002615215383305
mov QWORD PTR [rdi+1472], rax
movabs rax, 5499242126189750188
mov QWORD PTR [rdi+1480], rax
movabs rax, -4079331617873953950
mov QWORD PTR [rdi+1488], rax
mov rax, -1
mov QWORD PTR [rdi+1496], rax
movabs rax, 1374695844057110156
mov QWORD PTR [rdi+112], rax
movabs rax, -6348401688401979259
mov QWORD PTR [rdi+120], rax
movabs rax, 4079331616924160543
mov QWORD PTR [rdi+128], rax
xor eax, eax
mov QWORD PTR [rdi+136], rax
mov QWORD PTR [rdi+144], rax
mov QWORD PTR [rdi+152], rax
mov rdx, QWORD PTR [rdi+1552]
xor ebp, ebp
mulx r9, r8, QWORD PTR [rdi+1696]
mulx r10, rax, QWORD PTR [rdi+1704]
adcx r9, rax
mulx r11, rax, QWORD PTR [rdi+1712]
adcx r10, rax
mulx r12, rax, QWORD PTR [rdi+1720]
adcx r11, rax
mulx r13, rax, QWORD PTR [rdi+1728]
adcx r12, rax
mulx r14, rax, QWORD PTR [rdi+1736]
adcx r13, rax
adcx r14, rbp
xor r15d, r15d
movabs rdx, 4294967297
imul rdx, r8
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r8, rcx
xor ebp, ebp
add rax, r8
adc rcx, rdx
adc rbp, rbp
sub r9, rax
sbb r10, rcx
sbb r11, rbp
sbb r12, 0
sbb r13, 0
sbb rdx, 0
add r14, rdx
adc r15, 0
xor r8d, r8d
mov rdx, QWORD PTR [rdi+1560]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r14, rax
adcx r15, rcx
adox r15, rbp
adcx r8, rbp
adox r8, rbp
movabs rdx, 4294967297
imul rdx, r9
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r9, rcx
xor ebp, ebp
add rax, r9
adc rcx, rdx
adc rbp, rbp
sub r10, rax
sbb r11, rcx
sbb r12, rbp
sbb r13, 0
sbb r14, 0
sbb rdx, 0
add r15, rdx
adc r8, 0
xor r9d, r9d
mov rdx, QWORD PTR [rdi+1568]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r15, rax
adcx r8, rcx
adox r8, rbp
adcx r9, rbp
adox r9, rbp
movabs rdx, 4294967297
imul rdx, r10
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r10, rcx
xor ebp, ebp
add rax, r10
adc rcx, rdx
adc rbp, rbp
sub r11, rax
sbb r12, rcx
sbb r13, rbp
sbb r14, 0
sbb r15, 0
sbb rdx, 0
add r8, rdx
adc r9, 0
xor r10d, r10d
mov rdx, QWORD PTR [rdi+1576]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r8, rax
adcx r9, rcx
adox r9, rbp
adcx r10, rbp
adox r10, rbp
movabs rdx, 4294967297
imul rdx, r11
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r11, rcx
xor ebp, ebp
add rax, r11
adc rcx, rdx
adc rbp, rbp
sub r12, rax
sbb r13, rcx
sbb r14, rbp
sbb r15, 0
sbb r8, 0
sbb rdx, 0
add r9, rdx
adc r10, 0
xor r11d, r11d
mov rdx, QWORD PTR [rdi+1584]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r9, rax
adcx r10, rcx
adox r10, rbp
adcx r11, rbp
adox r11, rbp
movabs rdx, 4294967297
imul rdx, r12
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r12, rcx
xor ebp, ebp
add rax, r12
adc rcx, rdx
adc rbp, rbp
sub r13, rax
sbb r14, rcx
sbb r15, rbp
sbb r8, 0
sbb r9, 0
sbb rdx, 0
add r10, rdx
adc r11, 0
xor r12d, r12d
mov rdx, QWORD PTR [rdi+1592]
xor ebp, ebp
mulx rcx, rax, QWORD PTR [rdi+1696]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+1704]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rdi+1712]
adox r15, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+1720]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+1728]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+1736]
adox r10, rax
adcx r11, rcx
adox r11, rbp
adcx r12, rbp
adox r12, rbp
movabs rdx, 4294967297
imul rdx, r13
movabs rax, -4294967295
mulx rax, rcx, rax
mov ecx, -1
mulx rcx, r13, rcx
xor ebp, ebp
add rax, r13
adc rcx, rdx
adc rbp, rbp
sub r14, rax
sbb r15, rcx
sbb r8, rbp
sbb r9, 0
sbb r10, 0
sbb rdx, 0
add r11, rdx
adc r12, 0
xor r13d, r13d
sub r14, QWORD PTR [rdi+64]
sbb r15, QWORD PTR [rdi+72]
sbb r8, QWORD PTR [rdi+80]
sbb r9, QWORD PTR [rdi+88]
sbb r10, QWORD PTR [rdi+96]
sbb r11, QWORD PTR [rdi+104]
sbb r12, 0
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r14, rcx
adc r15, rdx
adc r8, rbp
adc r9, rax
adc r10, rax
adc r11, rax
mov QWORD PTR [rdi+1696], r14
mov QWORD PTR [rdi+1704], r15
mov QWORD PTR [rdi+1712], r8
mov QWORD PTR [rdi+1720], r9
mov QWORD PTR [rdi+1728], r10
mov QWORD PTR [rdi+1736], r11
mov r12, rsi
mov esi, 1744
mov edx, 1696
mov ecx, 832
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1744]
sbb r9, QWORD PTR [rdi+1752]
sbb r10, QWORD PTR [rdi+1760]
sbb r11, QWORD PTR [rdi+1768]
sbb r12, QWORD PTR [rdi+1776]
sbb r13, QWORD PTR [rdi+1784]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1984], r8
mov QWORD PTR [rdi+1992], r9
mov QWORD PTR [rdi+2000], r10
mov QWORD PTR [rdi+2008], r11
mov QWORD PTR [rdi+2016], r12
mov QWORD PTR [rdi+2024], r13
mov r8, QWORD PTR [rdi+1696]
mov r9, QWORD PTR [rdi+1704]
mov r10, QWORD PTR [rdi+1712]
mov r11, QWORD PTR [rdi+1720]
mov r12, QWORD PTR [rdi+1728]
mov r13, QWORD PTR [rdi+1736]
xor r14d, r14d
add r8, QWORD PTR [rdi+1456]
adc r9, QWORD PTR [rdi+1464]
adc r10, QWORD PTR [rdi+1472]
adc r11, QWORD PTR [rdi+1480]
adc r12, QWORD PTR [rdi+1488]
adc r13, QWORD PTR [rdi+1496]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1696], r8
mov QWORD PTR [rdi+1704], r9
mov QWORD PTR [rdi+1712], r10
mov QWORD PTR [rdi+1720], r11
mov QWORD PTR [rdi+1728], r12
mov QWORD PTR [rdi+1736], r13
mov r12, rsi
mov esi, 1744
mov edx, 1696
mov ecx, 832
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r8, QWORD PTR [rdi+736]
mov r9, QWORD PTR [rdi+744]
mov r10, QWORD PTR [rdi+752]
mov r11, QWORD PTR [rdi+760]
mov r12, QWORD PTR [rdi+768]
mov r13, QWORD PTR [rdi+776]
sub r8, QWORD PTR [rdi+1744]
sbb r9, QWORD PTR [rdi+1752]
sbb r10, QWORD PTR [rdi+1760]
sbb r11, QWORD PTR [rdi+1768]
sbb r12, QWORD PTR [rdi+1776]
sbb r13, QWORD PTR [rdi+1784]
sbb rax, rax
mov ecx, eax
mov rdx, rax
shl rdx, 32
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+1888], r8
mov QWORD PTR [rdi+1896], r9
mov QWORD PTR [rdi+1904], r10
mov QWORD PTR [rdi+1912], r11
mov QWORD PTR [rdi+1920], r12
mov QWORD PTR [rdi+1928], r13
mov rdx, QWORD PTR [rdi+1984]
or rdx, QWORD PTR [rdi+1992]
or rdx, QWORD PTR [rdi+2000]
or rdx, QWORD PTR [rdi+2008]
or rdx, QWORD PTR [rdi+2016]
or rdx, QWORD PTR [rdi+2024]
cmp rdx, 1
sbb rdx, rdx
mov rbp, rdx
mov rdx, QWORD PTR [rdi+1552]
sub rdx, QWORD PTR [rdi+112]
mov rdx, QWORD PTR [rdi+1560]
sbb rdx, QWORD PTR [rdi+120]
mov rdx, QWORD PTR [rdi+1568]
sbb rdx, QWORD PTR [rdi+128]
mov rdx, QWORD PTR [rdi+1576]
sbb rdx, QWORD PTR [rdi+136]
mov rdx, QWORD PTR [rdi+1584]
sbb rdx, QWORD PTR [rdi+144]
mov rdx, QWORD PTR [rdi+1592]
sbb rdx, QWORD PTR [rdi+152]
sbb rax, rax
mov r12, rax
mov rdx, QWORD PTR [rdi+1888]
or rdx, QWORD PTR [rdi+1896]
or rdx, QWORD PTR [rdi+1904]
or rdx, QWORD PTR [rdi+1912]
or rdx, QWORD PTR [rdi+1920]
or rdx, QWORD PTR [rdi+1928]
cmp rdx, 1
sbb rdx, rdx
and rdx, r12
or rdx, rbp
mov rax, QWORD PTR [rdi+2176]
and rax, rdx
mov QWORD PTR [rdi+2176], rax
mov rdx, QWORD PTR [rdi+832]
or rdx, QWORD PTR [rdi+840]
or rdx, QWORD PTR [rdi+848]
or rdx, QWORD PTR [rdi+856]
or rdx, QWORD PTR [rdi+864]
or rdx, QWORD PTR [rdi+872]
xor ecx, ecx
sub rcx, rdx
sbb rdx, rdx
mov rax, QWORD PTR [rdi+2176]
and rax, rdx
mov QWORD PTR [rdi+2176], rax
mov rax, QWORD PTR [rdi+2176]
and rax, 1
mov rbx, QWORD PTR [rdi]
mov rbp, QWORD PTR [rdi+8]
mov r12, QWORD PTR [rdi+16]
mov r13, QWORD PTR [rdi+24]
mov r14, QWORD PTR [rdi+32]
mov r15, QWORD PTR [rdi+40]
ret
.p2align 6
.globl v0
v0:
lea rsp, [rsp-88]
mov r9, rsp
add r9, 8
cmp rdx, 48
jb 20f
movzx r10d, BYTE PTR [rsi]
mov BYTE PTR [r9], r10b
movzx r10d, BYTE PTR [rsi+1]
mov BYTE PTR [r9+1], r10b
movzx r10d, BYTE PTR [rsi+2]
mov BYTE PTR [r9+2], r10b
movzx r10d, BYTE PTR [rsi+3]
mov BYTE PTR [r9+3], r10b
movzx r10d, BYTE PTR [rsi+4]
mov BYTE PTR [r9+4], r10b
movzx r10d, BYTE PTR [rsi+5]
mov BYTE PTR [r9+5], r10b
movzx r10d, BYTE PTR [rsi+6]
mov BYTE PTR [r9+6], r10b
movzx r10d, BYTE PTR [rsi+7]
mov BYTE PTR [r9+7], r10b
movzx r10d, BYTE PTR [rsi+8]
mov BYTE PTR [r9+8], r10b
movzx r10d, BYTE PTR [rsi+9]
mov BYTE PTR [r9+9], r10b
movzx r10d, BYTE PTR [rsi+10]
mov BYTE PTR [r9+10], r10b
movzx r10d, BYTE PTR [rsi+11]
mov BYTE PTR [r9+11], r10b
movzx r10d, BYTE PTR [rsi+12]
mov BYTE PTR [r9+12], r10b
movzx r10d, BYTE PTR [rsi+13]
mov BYTE PTR [r9+13], r10b
movzx r10d, BYTE PTR [rsi+14]
mov BYTE PTR [r9+14], r10b
movzx r10d, BYTE PTR [rsi+15]
mov BYTE PTR [r9+15], r10b
movzx r10d, BYTE PTR [rsi+16]
mov BYTE PTR [r9+16], r10b
movzx r10d, BYTE PTR [rsi+17]
mov BYTE PTR [r9+17], r10b
movzx r10d, BYTE PTR [rsi+18]
mov BYTE PTR [r9+18], r10b
movzx r10d, BYTE PTR [rsi+19]
mov BYTE PTR [r9+19], r10b
movzx r10d, BYTE PTR [rsi+20]
mov BYTE PTR [r9+20], r10b
movzx r10d, BYTE PTR [rsi+21]
mov BYTE PTR [r9+21], r10b
movzx r10d, BYTE PTR [rsi+22]
mov BYTE PTR [r9+22], r10b
movzx r10d, BYTE PTR [rsi+23]
mov BYTE PTR [r9+23], r10b
movzx r10d, BYTE PTR [rsi+24]
mov BYTE PTR [r9+24], r10b
movzx r10d, BYTE PTR [rsi+25]
mov BYTE PTR [r9+25], r10b
movzx r10d, BYTE PTR [rsi+26]
mov BYTE PTR [r9+26], r10b
movzx r10d, BYTE PTR [rsi+27]
mov BYTE PTR [r9+27], r10b
movzx r10d, BYTE PTR [rsi+28]
mov BYTE PTR [r9+28], r10b
movzx r10d, BYTE PTR [rsi+29]
mov BYTE PTR [r9+29], r10b
movzx r10d, BYTE PTR [rsi+30]
mov BYTE PTR [r9+30], r10b
movzx r10d, BYTE PTR [rsi+31]
mov BYTE PTR [r9+31], r10b
movzx r10d, BYTE PTR [rsi+32]
mov BYTE PTR [r9+32], r10b
movzx r10d, BYTE PTR [rsi+33]
mov BYTE PTR [r9+33], r10b
movzx r10d, BYTE PTR [rsi+34]
mov BYTE PTR [r9+34], r10b
movzx r10d, BYTE PTR [rsi+35]
mov BYTE PTR [r9+35], r10b
movzx r10d, BYTE PTR [rsi+36]
mov BYTE PTR [r9+36], r10b
movzx r10d, BYTE PTR [rsi+37]
mov BYTE PTR [r9+37], r10b
movzx r10d, BYTE PTR [rsi+38]
mov BYTE PTR [r9+38], r10b
movzx r10d, BYTE PTR [rsi+39]
mov BYTE PTR [r9+39], r10b
movzx r10d, BYTE PTR [rsi+40]
mov BYTE PTR [r9+40], r10b
movzx r10d, BYTE PTR [rsi+41]
mov BYTE PTR [r9+41], r10b
movzx r10d, BYTE PTR [rsi+42]
mov BYTE PTR [r9+42], r10b
movzx r10d, BYTE PTR [rsi+43]
mov BYTE PTR [r9+43], r10b
movzx r10d, BYTE PTR [rsi+44]
mov BYTE PTR [r9+44], r10b
movzx r10d, BYTE PTR [rsi+45]
mov BYTE PTR [r9+45], r10b
movzx r10d, BYTE PTR [rsi+46]
mov BYTE PTR [r9+46], r10b
movzx r10d, BYTE PTR [rsi+47]
mov BYTE PTR [r9+47], r10b
jmp 21f
20:
xor r10d, r10d
mov BYTE PTR [r9], r10b
mov BYTE PTR [r9+1], r10b
mov BYTE PTR [r9+2], r10b
mov BYTE PTR [r9+3], r10b
mov BYTE PTR [r9+4], r10b
mov BYTE PTR [r9+5], r10b
mov BYTE PTR [r9+6], r10b
mov BYTE PTR [r9+7], r10b
mov BYTE PTR [r9+8], r10b
mov BYTE PTR [r9+9], r10b
mov BYTE PTR [r9+10], r10b
mov BYTE PTR [r9+11], r10b
mov BYTE PTR [r9+12], r10b
mov BYTE PTR [r9+13], r10b
mov BYTE PTR [r9+14], r10b
mov BYTE PTR [r9+15], r10b
mov BYTE PTR [r9+16], r10b
mov BYTE PTR [r9+17], r10b
mov BYTE PTR [r9+18], r10b
mov BYTE PTR [r9+19], r10b
mov BYTE PTR [r9+20], r10b
mov BYTE PTR [r9+21], r10b
mov BYTE PTR [r9+22], r10b
mov BYTE PTR [r9+23], r10b
mov BYTE PTR [r9+24], r10b
mov BYTE PTR [r9+25], r10b
mov BYTE PTR [r9+26], r10b
mov BYTE PTR [r9+27], r10b
mov BYTE PTR [r9+28], r10b
mov BYTE PTR [r9+29], r10b
mov BYTE PTR [r9+30], r10b
mov BYTE PTR [r9+31], r10b
mov BYTE PTR [r9+32], r10b
mov BYTE PTR [r9+33], r10b
mov BYTE PTR [r9+34], r10b
mov BYTE PTR [r9+35], r10b
mov BYTE PTR [r9+36], r10b
mov BYTE PTR [r9+37], r10b
mov BYTE PTR [r9+38], r10b
mov BYTE PTR [r9+39], r10b
mov BYTE PTR [r9+40], r10b
mov BYTE PTR [r9+41], r10b
mov BYTE PTR [r9+42], r10b
mov BYTE PTR [r9+43], r10b
mov BYTE PTR [r9+44], r10b
mov BYTE PTR [r9+45], r10b
mov BYTE PTR [r9+46], r10b
mov BYTE PTR [r9+47], r10b
mov BYTE PTR [r9+48], r10b
mov BYTE PTR [r9+49], r10b
mov BYTE PTR [r9+50], r10b
mov BYTE PTR [r9+51], r10b
mov BYTE PTR [r9+52], r10b
mov BYTE PTR [r9+53], r10b
mov BYTE PTR [r9+54], r10b
mov BYTE PTR [r9+55], r10b
mov BYTE PTR [r9+56], r10b
mov BYTE PTR [r9+57], r10b
mov BYTE PTR [r9+58], r10b
mov BYTE PTR [r9+59], r10b
mov BYTE PTR [r9+60], r10b
mov BYTE PTR [r9+61], r10b
mov BYTE PTR [r9+62], r10b
mov BYTE PTR [r9+63], r10b
mov BYTE PTR [r9+64], r10b
mov BYTE PTR [r9+65], r10b
mov BYTE PTR [r9+66], r10b
mov BYTE PTR [r9+67], r10b
mov BYTE PTR [r9+68], r10b
mov BYTE PTR [r9+69], r10b
mov BYTE PTR [r9+70], r10b
mov BYTE PTR [r9+71], r10b
mov r11, r9
add r11, 48
sub r11, rdx
test rdx, rdx
je 22f
23:
movzx r10d, BYTE PTR [rsi]
mov BYTE PTR [r11], r10b
add rsi, 1
add r11, 1
sub rdx, 1
jne 23b
22:
21:
mov rsi, r9
mov rdx, rcx
mov rcx, r8
mov r8, rcx
mov r9, rdi
mov rcx, rdx
mov r10, rdx
add r10, 48
mov rdx, rdi
add rdx, 1
call vg_p384_setup
mov rax, QWORD PTR [r10+40]
bswap rax
mov QWORD PTR [rdi+1504], rax
mov rax, QWORD PTR [r10+32]
bswap rax
mov QWORD PTR [rdi+1512], rax
mov rax, QWORD PTR [r10+24]
bswap rax
mov QWORD PTR [rdi+1520], rax
mov rax, QWORD PTR [r10+16]
bswap rax
mov QWORD PTR [rdi+1528], rax
mov rax, QWORD PTR [r10+8]
bswap rax
mov QWORD PTR [rdi+1536], rax
mov rax, QWORD PTR [r10]
bswap rax
mov QWORD PTR [rdi+1544], rax
call vg_p384_peer
call vg_p384_check_point_adx
call vg_ecdsa_p384_verify_scalars_adx
mov rax, QWORD PTR [rdi+112]
mov QWORD PTR [rdi+880], rax
mov rax, QWORD PTR [rdi+120]
mov QWORD PTR [rdi+888], rax
mov rax, QWORD PTR [rdi+128]
mov QWORD PTR [rdi+896], rax
mov rax, QWORD PTR [rdi+136]
mov QWORD PTR [rdi+904], rax
mov rax, QWORD PTR [rdi+144]
mov QWORD PTR [rdi+912], rax
mov rax, QWORD PTR [rdi+152]
mov QWORD PTR [rdi+920], rax
mov rax, QWORD PTR [rdi+1840]
mov QWORD PTR [rdi+928], rax
mov rax, QWORD PTR [rdi+1848]
mov QWORD PTR [rdi+936], rax
mov rax, QWORD PTR [rdi+1856]
mov QWORD PTR [rdi+944], rax
mov rax, QWORD PTR [rdi+1864]
mov QWORD PTR [rdi+952], rax
mov rax, QWORD PTR [rdi+1872]
mov QWORD PTR [rdi+960], rax
mov rax, QWORD PTR [rdi+1880]
mov QWORD PTR [rdi+968], rax
movabs rax, 7986114184663260229
mov QWORD PTR [rdi+4048], rax
movabs rax, -8603390074742768039
mov QWORD PTR [rdi+1504], rax
movabs rax, 8257649165167855453
mov QWORD PTR [rdi+1512], rax
movabs rax, -7845375356762332948
mov QWORD PTR [rdi+1520], rax
movabs rax, 1742953473180835428
mov QWORD PTR [rdi+1528], rax
movabs rax, 7658576042069995000
mov QWORD PTR [rdi+1536], rax
movabs rax, -9017383750916067680
mov QWORD PTR [rdi+1544], rax
call vg_inv6
call vg_ecdsa_p384_verify_uv_adx
mov r8, QWORD PTR [rdi+1696]
mov r9, QWORD PTR [rdi+1704]
mov r10, QWORD PTR [rdi+1712]
mov r11, QWORD PTR [rdi+1720]
mov r12, QWORD PTR [rdi+1728]
mov r13, QWORD PTR [rdi+1736]
xor r14d, r14d
xor ebx, ebx
xor eax, eax
mov QWORD PTR [rdi+6400], rax
mov QWORD PTR [rdi+6408], rax
mov QWORD PTR [rdi+6416], rax
mov QWORD PTR [rdi+6424], rax
mov QWORD PTR [rdi+6432], rax
mov QWORD PTR [rdi+6440], rax
mov QWORD PTR [rdi+6448], rax
mov QWORD PTR [rdi+6456], rax
mov QWORD PTR [rdi+6464], rax
mov QWORD PTR [rdi+6472], rax
mov QWORD PTR [rdi+6480], rax
mov QWORD PTR [rdi+6488], rax
mov QWORD PTR [rdi+6496], rax
mov QWORD PTR [rdi+6504], rax
mov QWORD PTR [rdi+6512], rax
mov QWORD PTR [rdi+6520], rax
mov QWORD PTR [rdi+6528], rax
mov QWORD PTR [rdi+6536], rax
mov QWORD PTR [rdi+6544], rax
mov QWORD PTR [rdi+6552], rax
mov QWORD PTR [rdi+6560], rax
mov QWORD PTR [rdi+6568], rax
mov QWORD PTR [rdi+6576], rax
mov QWORD PTR [rdi+6584], rax
mov QWORD PTR [rdi+6592], rax
mov QWORD PTR [rdi+6600], rax
mov QWORD PTR [rdi+6608], rax
mov QWORD PTR [rdi+6616], rax
mov QWORD PTR [rdi+6624], rax
mov QWORD PTR [rdi+6632], rax
mov QWORD PTR [rdi+6640], rax
mov QWORD PTR [rdi+6648], rax
mov QWORD PTR [rdi+6656], rax
mov QWORD PTR [rdi+6664], rax
mov QWORD PTR [rdi+6672], rax
mov QWORD PTR [rdi+6680], rax
mov QWORD PTR [rdi+6688], rax
mov QWORD PTR [rdi+6696], rax
mov QWORD PTR [rdi+6704], rax
mov QWORD PTR [rdi+6712], rax
mov QWORD PTR [rdi+6720], rax
mov QWORD PTR [rdi+6728], rax
mov QWORD PTR [rdi+6736], rax
mov QWORD PTR [rdi+6744], rax
mov QWORD PTR [rdi+6752], rax
mov QWORD PTR [rdi+6760], rax
mov QWORD PTR [rdi+6768], rax
mov QWORD PTR [rdi+6776], rax
mov QWORD PTR [rdi+6784], rax
mov QWORD PTR [rdi+6792], rax
mov QWORD PTR [rdi+6800], rax
mov QWORD PTR [rdi+6808], rax
mov QWORD PTR [rdi+6816], rax
mov QWORD PTR [rdi+6824], rax
mov QWORD PTR [rdi+6832], rax
mov QWORD PTR [rdi+6840], rax
mov QWORD PTR [rdi+6848], rax
mov QWORD PTR [rdi+6856], rax
mov QWORD PTR [rdi+6864], rax
mov QWORD PTR [rdi+6872], rax
mov QWORD PTR [rdi+6880], rax
mov QWORD PTR [rdi+6888], rax
mov QWORD PTR [rdi+6896], rax
mov QWORD PTR [rdi+6904], rax
mov QWORD PTR [rdi+6912], rax
mov QWORD PTR [rdi+6920], rax
mov QWORD PTR [rdi+6928], rax
mov QWORD PTR [rdi+6936], rax
mov QWORD PTR [rdi+6944], rax
mov QWORD PTR [rdi+6952], rax
mov QWORD PTR [rdi+6960], rax
mov QWORD PTR [rdi+6968], rax
mov QWORD PTR [rdi+6976], rax
mov QWORD PTR [rdi+6984], rax
mov QWORD PTR [rdi+6992], rax
mov QWORD PTR [rdi+7000], rax
mov QWORD PTR [rdi+7008], rax
mov QWORD PTR [rdi+7016], rax
mov QWORD PTR [rdi+7024], rax
mov QWORD PTR [rdi+7032], rax
mov QWORD PTR [rdi+7040], rax
mov QWORD PTR [rdi+7048], rax
mov QWORD PTR [rdi+7056], rax
mov QWORD PTR [rdi+7064], rax
mov QWORD PTR [rdi+7072], rax
mov QWORD PTR [rdi+7080], rax
mov QWORD PTR [rdi+7088], rax
mov QWORD PTR [rdi+7096], rax
mov QWORD PTR [rdi+7104], rax
mov QWORD PTR [rdi+7112], rax
mov QWORD PTR [rdi+7120], rax
mov QWORD PTR [rdi+7128], rax
mov QWORD PTR [rdi+7136], rax
mov QWORD PTR [rdi+7144], rax
mov QWORD PTR [rdi+7152], rax
mov QWORD PTR [rdi+7160], rax
mov QWORD PTR [rdi+7168], rax
24:
mov rcx, r8
and rcx, 1
test rcx, rcx
je 25f
mov rcx, r8
and rcx, 511
cmp rcx, 256
jb 27f
sub rcx, 512
27:
mov rax, rcx
shr rax, 63
xor edx, edx
sub rdx, rax
sub r8, rcx
sbb r9, rdx
sbb r10, rdx
sbb r11, rdx
sbb r12, rdx
sbb r13, rdx
sbb r14, rdx
mov WORD PTR [rdi+rbx*2+6400], cx
shr r8, 9
mov rax, r9
shl rax, 55
or r8, rax
shr r9, 9
mov rax, r10
shl rax, 55
or r9, rax
shr r10, 9
mov rax, r11
shl rax, 55
or r10, rax
shr r11, 9
mov rax, r12
shl rax, 55
or r11, rax
shr r12, 9
mov rax, r13
shl rax, 55
or r12, rax
shr r13, 9
mov rax, r14
shl rax, 55
or r13, rax
shr r14, 9
add rbx, 9
jmp 26f
25:
shr r8, 1
mov rax, r9
shl rax, 63
or r8, rax
shr r9, 1
mov rax, r10
shl rax, 63
or r9, rax
shr r10, 1
mov rax, r11
shl rax, 63
or r10, rax
shr r11, 1
mov rax, r12
shl rax, 63
or r11, rax
shr r12, 1
mov rax, r13
shl rax, 63
or r12, rax
shr r13, 1
mov rax, r14
shl rax, 63
or r13, rax
shr r14, 1
add rbx, 1
26:
cmp rbx, 385
jb 24b
mov r8, QWORD PTR [rdi+1744]
mov r9, QWORD PTR [rdi+1752]
mov r10, QWORD PTR [rdi+1760]
mov r11, QWORD PTR [rdi+1768]
mov r12, QWORD PTR [rdi+1776]
mov r13, QWORD PTR [rdi+1784]
xor r14d, r14d
xor ebx, ebx
xor eax, eax
mov QWORD PTR [rdi+3568], rax
mov QWORD PTR [rdi+3576], rax
mov QWORD PTR [rdi+3584], rax
mov QWORD PTR [rdi+3592], rax
mov QWORD PTR [rdi+3600], rax
mov QWORD PTR [rdi+3608], rax
mov QWORD PTR [rdi+3616], rax
mov QWORD PTR [rdi+3624], rax
mov QWORD PTR [rdi+3632], rax
mov QWORD PTR [rdi+3640], rax
mov QWORD PTR [rdi+3648], rax
mov QWORD PTR [rdi+3656], rax
mov QWORD PTR [rdi+3664], rax
mov QWORD PTR [rdi+3672], rax
mov QWORD PTR [rdi+3680], rax
mov QWORD PTR [rdi+3688], rax
mov QWORD PTR [rdi+3696], rax
mov QWORD PTR [rdi+3704], rax
mov QWORD PTR [rdi+3712], rax
mov QWORD PTR [rdi+3720], rax
mov QWORD PTR [rdi+3728], rax
mov QWORD PTR [rdi+3736], rax
mov QWORD PTR [rdi+3744], rax
mov QWORD PTR [rdi+3752], rax
mov QWORD PTR [rdi+3760], rax
mov QWORD PTR [rdi+3768], rax
mov QWORD PTR [rdi+3776], rax
mov QWORD PTR [rdi+3784], rax
mov QWORD PTR [rdi+3792], rax
mov QWORD PTR [rdi+3800], rax
mov QWORD PTR [rdi+3808], rax
mov QWORD PTR [rdi+3816], rax
mov QWORD PTR [rdi+3824], rax
mov QWORD PTR [rdi+3832], rax
mov QWORD PTR [rdi+3840], rax
mov QWORD PTR [rdi+3848], rax
mov QWORD PTR [rdi+3856], rax
mov QWORD PTR [rdi+3864], rax
mov QWORD PTR [rdi+3872], rax
mov QWORD PTR [rdi+3880], rax
mov QWORD PTR [rdi+3888], rax
mov QWORD PTR [rdi+3896], rax
mov QWORD PTR [rdi+3904], rax
mov QWORD PTR [rdi+3912], rax
mov QWORD PTR [rdi+3920], rax
mov QWORD PTR [rdi+3928], rax
mov QWORD PTR [rdi+3936], rax
mov QWORD PTR [rdi+3944], rax
mov QWORD PTR [rdi+3952], rax
28:
mov rcx, r8
and rcx, 1
test rcx, rcx
je 29f
mov rcx, r8
and rcx, 31
cmp rcx, 16
jb 211f
sub rcx, 32
211:
mov rax, rcx
shr rax, 63
xor edx, edx
sub rdx, rax
sub r8, rcx
sbb r9, rdx
sbb r10, rdx
sbb r11, rdx
sbb r12, rdx
sbb r13, rdx
sbb r14, rdx
mov BYTE PTR [rdi+rbx*1+3568], cl
shr r8, 5
mov rax, r9
shl rax, 59
or r8, rax
shr r9, 5
mov rax, r10
shl rax, 59
or r9, rax
shr r10, 5
mov rax, r11
shl rax, 59
or r10, rax
shr r11, 5
mov rax, r12
shl rax, 59
or r11, rax
shr r12, 5
mov rax, r13
shl rax, 59
or r12, rax
shr r13, 5
mov rax, r14
shl rax, 59
or r13, rax
shr r14, 5
add rbx, 5
jmp 210f
29:
shr r8, 1
mov rax, r9
shl rax, 63
or r8, rax
shr r9, 1
mov rax, r10
shl rax, 63
or r9, rax
shr r10, 1
mov rax, r11
shl rax, 63
or r10, rax
shr r11, 1
mov rax, r12
shl rax, 63
or r11, rax
shr r12, 1
mov rax, r13
shl rax, 63
or r12, rax
shr r13, 1
mov rax, r14
shl rax, 63
or r13, rax
shr r14, 1
add rbx, 1
210:
cmp rbx, 385
jb 28b
call vg_p384_joint_adx
call vg_ecdsa_p384_verify_tail_adx
lea rsp, [rsp+88]
ret
.p2align 6
.globl vg_p384_consts_avx2
vg_p384_consts_avx2:
movabs rax, 281474976710655
mov QWORD PTR [rdi+3296], rax
mov QWORD PTR [rdi+3304], rax
mov QWORD PTR [rdi+3312], rax
mov QWORD PTR [rdi+3320], rax
mov eax, 16777215
mov QWORD PTR [rdi+3328], rax
mov QWORD PTR [rdi+3336], rax
mov QWORD PTR [rdi+3344], rax
mov QWORD PTR [rdi+3352], rax
movabs rax, 4611756387171549184
mov QWORD PTR [rdi+3360], rax
mov QWORD PTR [rdi+3368], rax
mov QWORD PTR [rdi+3376], rax
mov QWORD PTR [rdi+3384], rax
movabs rax, 4611686018427371520
mov QWORD PTR [rdi+3392], rax
mov QWORD PTR [rdi+3400], rax
mov QWORD PTR [rdi+3408], rax
mov QWORD PTR [rdi+3416], rax
movabs rax, 4611615649683177472
mov QWORD PTR [rdi+3424], rax
mov QWORD PTR [rdi+3432], rax
mov QWORD PTR [rdi+3440], rax
mov QWORD PTR [rdi+3448], rax
movabs rax, 4611686018427387904
mov QWORD PTR [rdi+3456], rax
mov QWORD PTR [rdi+3464], rax
mov QWORD PTR [rdi+3472], rax
mov QWORD PTR [rdi+3480], rax
movabs rax, 70368744177664
mov QWORD PTR [rdi+3488], rax
mov QWORD PTR [rdi+3496], rax
mov QWORD PTR [rdi+3504], rax
mov QWORD PTR [rdi+3512], rax
ret
.p2align 6
.globl vg_p384_sqr4_avx2
vg_p384_sqr4_avx2:
vmovdqu ymm15, YMMWORD PTR [r10+32]
vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
vpsrlq ymm8, ymm7, 48
vpsllq ymm9, ymm8, 32
vpaddq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm8
vpaddq ymm2, ymm2, ymm9
vpsrlq ymm12, ymm7, 24
vpand ymm13, ymm7, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm6, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1440], ymm10
vpsllq ymm9, ymm10, 1
vmovdqu YMMWORD PTR [rdi+1184], ymm9
vmovdqu YMMWORD PTR [rdi+1472], ymm11
vpsllq ymm9, ymm11, 1
vmovdqu YMMWORD PTR [rdi+1216], ymm9
vpsrlq ymm12, ymm6, 24
vpand ymm13, ymm6, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm5, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1376], ymm10
vpsllq ymm9, ymm10, 1
vmovdqu YMMWORD PTR [rdi+1120], ymm9
vmovdqu YMMWORD PTR [rdi+1408], ymm11
vpsllq ymm9, ymm11, 1
vmovdqu YMMWORD PTR [rdi+1152], ymm9
vpsrlq ymm12, ymm5, 24
vpand ymm13, ymm5, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm4, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1312], ymm10
vpsllq ymm9, ymm10, 1
vmovdqu YMMWORD PTR [rdi+1056], ymm9
vmovdqu YMMWORD PTR [rdi+1344], ymm11
vpsllq ymm9, ymm11, 1
vmovdqu YMMWORD PTR [rdi+1088], ymm9
vpsrlq ymm12, ymm4, 24
vpand ymm13, ymm4, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm3, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1248], ymm10
vpsllq ymm9, ymm10, 1
vmovdqu YMMWORD PTR [rdi+992], ymm9
vmovdqu YMMWORD PTR [rdi+1280], ymm11
vpsllq ymm9, ymm11, 1
vmovdqu YMMWORD PTR [rdi+1024], ymm9
vpsrlq ymm12, ymm3, 24
vpand ymm13, ymm3, ymm15
vpand ymm7, ymm12, ymm15
vpsrlq ymm14, ymm2, 48
vpaddq ymm6, ymm13, ymm14
vpsllq ymm9, ymm6, 1
vmovdqu YMMWORD PTR [rdi+928], ymm9
vpsllq ymm9, ymm7, 1
vmovdqu YMMWORD PTR [rdi+960], ymm9
vpsrlq ymm12, ymm2, 24
vpand ymm13, ymm2, ymm15
vpand ymm5, ymm12, ymm15
vpsrlq ymm14, ymm1, 48
vpaddq ymm4, ymm13, ymm14
vpsllq ymm9, ymm4, 1
vmovdqu YMMWORD PTR [rdi+864], ymm9
vpsllq ymm9, ymm5, 1
vmovdqu YMMWORD PTR [rdi+896], ymm9
vpsrlq ymm12, ymm1, 24
vpand ymm13, ymm1, ymm15
vpand ymm3, ymm12, ymm15
vpsrlq ymm14, ymm0, 48
vpaddq ymm2, ymm13, ymm14
vpsllq ymm9, ymm2, 1
vmovdqu YMMWORD PTR [rdi+704], ymm9
vpsllq ymm9, ymm3, 1
vmovdqu YMMWORD PTR [rdi+832], ymm9
vpsrlq ymm12, ymm0, 24
vpand ymm13, ymm0, ymm15
vpand ymm1, ymm12, ymm15
vmovdqa ymm0, ymm13
vpsllq ymm9, ymm1, 1
vmovdqu YMMWORD PTR [rdi+672], ymm9
vpmuludq ymm8, ymm0, ymm0
vmovdqa ymm10, ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+8096], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
vpmuludq ymm9, ymm1, ymm1
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm12, ymm10, ymm9
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, ymm2
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+896]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm13, ymm10, ymm9
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+928]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, ymm3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+960]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm14, ymm10, ymm9
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+992]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, ymm4
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1504], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1792], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, ymm5
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1824], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1856], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, ymm6
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1952], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+2048], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, ymm7
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+2080], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+3264], ymm8
vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+3968], ymm8
vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+4000], ymm8
vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+7936], ymm8
vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+7968], ymm8
vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+8000], ymm8
vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+8032], ymm8
vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
vmovdqu YMMWORD PTR [rdi+8064], ymm8
vmovdqu ymm0, YMMWORD PTR [rdi+1248]
vmovdqu ymm1, YMMWORD PTR [rdi+1280]
vmovdqu ymm2, YMMWORD PTR [rdi+1312]
vmovdqu ymm3, YMMWORD PTR [rdi+1344]
vmovdqu ymm4, YMMWORD PTR [rdi+1376]
vmovdqu ymm5, YMMWORD PTR [rdi+1408]
vmovdqu ymm6, YMMWORD PTR [rdi+1440]
vmovdqu ymm7, YMMWORD PTR [rdi+1472]
vmovdqu ymm8, YMMWORD PTR [rdi+1504]
vpaddq ymm10, ymm8, ymm11
vmovdqu ymm8, YMMWORD PTR [rdi+1792]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1792], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+1824]
vpaddq ymm10, ymm8, ymm11
vmovdqu ymm8, YMMWORD PTR [rdi+1856]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1856], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+1952]
vpaddq ymm10, ymm8, ymm11
vmovdqu ymm8, YMMWORD PTR [rdi+2048]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+2048], ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+2080]
vpaddq ymm10, ymm8, ymm11
vmovdqu ymm8, YMMWORD PTR [rdi+3264]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+3264], ymm10
vpmuludq ymm8, ymm0, ymm0
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+3968]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+4000]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+4000], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
vpmuludq ymm9, ymm1, ymm1
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7936]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7968]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+7968], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, ymm2
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8000]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8032]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+8032], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, ymm3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8064]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1248], ymm10
vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, ymm4
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1280], ymm10
vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, ymm5
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1312], ymm10
vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm6, ymm6
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1344], ymm10
vpmuludq ymm8, ymm7, ymm7
vpaddq ymm10, ymm8, ymm11
vmovdqu YMMWORD PTR [rdi+1376], ymm10
vmovdqu YMMWORD PTR [rdi+1408], ymm12
vmovdqu YMMWORD PTR [rdi+1440], ymm13
vmovdqu YMMWORD PTR [rdi+1472], ymm14
vmovdqu ymm15, YMMWORD PTR [r10]
vmovdqu ymm8, YMMWORD PTR [rdi+4000]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm0, ymm9, YMMWORD PTR [rdi+8096]
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+7968]
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm1, ymm9, YMMWORD PTR [rdi+1408]
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+8032]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm2, ymm9, YMMWORD PTR [rdi+1440]
vpaddq ymm2, ymm2, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+1248]
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm3, ymm9, YMMWORD PTR [rdi+1472]
vpaddq ymm3, ymm3, ymm11
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+1280]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm4, ymm9, YMMWORD PTR [rdi+1792]
vpaddq ymm4, ymm4, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+1312]
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm5, ymm9, YMMWORD PTR [rdi+1856]
vpaddq ymm5, ymm5, ymm11
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+1344]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm6, ymm9, YMMWORD PTR [rdi+2048]
vpaddq ymm6, ymm6, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+1376]
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm7, ymm9, YMMWORD PTR [rdi+3264]
vpaddq ymm7, ymm7, ymm11
vmovdqa ymm11, ymm13
vpsrlq ymm12, ymm12, 16
vpsubq ymm10, ymm10, ymm12
vpaddq ymm13, ymm10, YMMWORD PTR [r10+160]
vpsllq ymm9, ymm13, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm0, ymm0, ymm10
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm10
vpaddq ymm2, ymm2, ymm9
vpsrlq ymm13, ymm13, 16
vmovdqu ymm8, YMMWORD PTR [r10+192]
vpsubq ymm13, ymm13, ymm8
vpsllq ymm9, ymm11, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm9, ymm9, ymm13
vpaddq ymm1, ymm1, ymm11
vpsubq ymm1, ymm1, ymm9
vpaddq ymm3, ymm3, ymm11
vpaddq ymm3, ymm3, ymm9
vpsrlq ymm13, ymm11, 16
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm9, ymm9, ymm13
vpaddq ymm2, ymm2, ymm12
vpsubq ymm2, ymm2, ymm9
vpaddq ymm4, ymm4, ymm12
vpaddq ymm4, ymm4, ymm9
vpsrlq ymm13, ymm12, 16
vpsubq ymm3, ymm3, ymm13
vpaddq ymm5, ymm5, ymm13
ret
.p2align 6
.globl vg_p384_mul4_avx2
vg_p384_mul4_avx2:
vmovdqu ymm15, YMMWORD PTR [r10+32]
vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
vpsrlq ymm8, ymm7, 48
vpsllq ymm9, ymm8, 32
vpaddq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm8
vpaddq ymm2, ymm2, ymm9
vpsrlq ymm12, ymm7, 24
vpand ymm13, ymm7, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm6, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1440], ymm10
vmovdqu YMMWORD PTR [rdi+1472], ymm11
vpsrlq ymm12, ymm6, 24
vpand ymm13, ymm6, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm5, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1376], ymm10
vmovdqu YMMWORD PTR [rdi+1408], ymm11
vpsrlq ymm12, ymm5, 24
vpand ymm13, ymm5, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm4, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1312], ymm10
vmovdqu YMMWORD PTR [rdi+1344], ymm11
vpsrlq ymm12, ymm4, 24
vpand ymm13, ymm4, ymm15
vpand ymm11, ymm12, ymm15
vpsrlq ymm14, ymm3, 48
vpaddq ymm10, ymm13, ymm14
vmovdqu YMMWORD PTR [rdi+1248], ymm10
vmovdqu YMMWORD PTR [rdi+1280], ymm11
vpsrlq ymm12, ymm3, 24
vpand ymm13, ymm3, ymm15
vpand ymm7, ymm12, ymm15
vpsrlq ymm14, ymm2, 48
vpaddq ymm6, ymm13, ymm14
vpsrlq ymm12, ymm2, 24
vpand ymm13, ymm2, ymm15
vpand ymm5, ymm12, ymm15
vpsrlq ymm14, ymm1, 48
vpaddq ymm4, ymm13, ymm14
vpsrlq ymm12, ymm1, 24
vpand ymm13, ymm1, ymm15
vpand ymm3, ymm12, ymm15
vpsrlq ymm14, ymm0, 48
vpaddq ymm2, ymm13, ymm14
vpsrlq ymm12, ymm0, 24
vpand ymm13, ymm0, ymm15
vpand ymm1, ymm12, ymm15
vmovdqa ymm0, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+1216]
vpaddq ymm8, ymm8, YMMWORD PTR [r10+96]
vmovdqu YMMWORD PTR [rdi+1216], ymm8
vpsrlq ymm8, ymm8, 48
vpsllq ymm9, ymm8, 32
vmovdqu ymm10, YMMWORD PTR [rdi+992]
vpaddq ymm10, ymm10, YMMWORD PTR [r10+64]
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm8
vpand ymm12, ymm10, ymm15
vpsrlq ymm13, ymm10, 24
vpand ymm13, ymm13, ymm15
vmovdqu YMMWORD PTR [rdi+640], ymm12
vmovdqu YMMWORD PTR [rdi+672], ymm13
vpsrlq ymm10, ymm10, 48
vmovdqu ymm11, YMMWORD PTR [rdi+1024]
vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
vpand ymm12, ymm11, ymm15
vpsrlq ymm13, ymm11, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm10
vmovdqu YMMWORD PTR [rdi+704], ymm12
vmovdqu YMMWORD PTR [rdi+832], ymm13
vpsrlq ymm11, ymm11, 48
vmovdqu ymm10, YMMWORD PTR [rdi+1056]
vpaddq ymm10, ymm10, YMMWORD PTR [r10+128]
vpaddq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm8
vpand ymm12, ymm10, ymm15
vpsrlq ymm13, ymm10, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+864], ymm12
vmovdqu YMMWORD PTR [rdi+896], ymm13
vpsrlq ymm10, ymm10, 48
vmovdqu ymm11, YMMWORD PTR [rdi+1088]
vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
vpand ymm12, ymm11, ymm15
vpsrlq ymm13, ymm11, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm10
vmovdqu YMMWORD PTR [rdi+928], ymm12
vmovdqu YMMWORD PTR [rdi+960], ymm13
vpsrlq ymm11, ymm11, 48
vmovdqu ymm10, YMMWORD PTR [rdi+1120]
vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
vpand ymm12, ymm10, ymm15
vpsrlq ymm13, ymm10, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+992], ymm12
vmovdqu YMMWORD PTR [rdi+1024], ymm13
vpsrlq ymm10, ymm10, 48
vmovdqu ymm11, YMMWORD PTR [rdi+1152]
vpaddq ymm11, ymm11, YMMWORD PTR [r10+96]
vpand ymm12, ymm11, ymm15
vpsrlq ymm13, ymm11, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm10
vmovdqu YMMWORD PTR [rdi+1056], ymm12
vmovdqu YMMWORD PTR [rdi+1088], ymm13
vpsrlq ymm11, ymm11, 48
vmovdqu ymm10, YMMWORD PTR [rdi+1184]
vpaddq ymm10, ymm10, YMMWORD PTR [r10+96]
vpand ymm12, ymm10, ymm15
vpsrlq ymm13, ymm10, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+1120], ymm12
vmovdqu YMMWORD PTR [rdi+1152], ymm13
vpsrlq ymm10, ymm10, 48
vmovdqu ymm11, YMMWORD PTR [rdi+1216]
vpand ymm12, ymm11, ymm15
vpsrlq ymm13, ymm11, 24
vpand ymm13, ymm13, ymm15
vpaddq ymm12, ymm12, ymm10
vmovdqu YMMWORD PTR [rdi+1184], ymm12
vmovdqu YMMWORD PTR [rdi+1216], ymm13
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+640]
vmovdqa ymm10, ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+8096], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm12, ymm10, ymm9
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+896]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm13, ymm10, ymm9
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+928]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+960]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm14, ymm10, ymm9
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+992]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1504], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1792], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1824], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1856], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+1952], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+2048], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+2080], ymm8
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+3264], ymm8
vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+3968], ymm8
vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+4000], ymm8
vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+7936], ymm8
vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+7968], ymm8
vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+8000], ymm8
vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vmovdqu YMMWORD PTR [rdi+8032], ymm8
vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
vmovdqu YMMWORD PTR [rdi+8064], ymm8
vmovdqu ymm0, YMMWORD PTR [rdi+1248]
vmovdqu ymm1, YMMWORD PTR [rdi+1280]
vmovdqu ymm2, YMMWORD PTR [rdi+1312]
vmovdqu ymm3, YMMWORD PTR [rdi+1344]
vmovdqu ymm4, YMMWORD PTR [rdi+1376]
vmovdqu ymm5, YMMWORD PTR [rdi+1408]
vmovdqu ymm6, YMMWORD PTR [rdi+1440]
vmovdqu ymm7, YMMWORD PTR [rdi+1472]
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1504]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+672]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1792]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1792], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+704]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1824]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+832]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1856]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1856], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+864]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+1952]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+896]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+2048]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+2048], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+928]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+2080]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+960]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+640]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+3264]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+3264], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+992]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+672]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+3968]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1024]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+704]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+4000]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+4000], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1056]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+832]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7936]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1088]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+864]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+7968]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+7968], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1120]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+896]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8000]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1152]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+928]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8032]
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+8032], ymm10
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1184]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+960]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, YMMWORD PTR [rdi+8064]
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm0, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm1, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+992]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1248], ymm10
vpmuludq ymm8, ymm1, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm2, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1024]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm2, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm3, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1056]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1280], ymm10
vpmuludq ymm8, ymm3, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm4, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1088]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm4, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm5, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1120]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1312], ymm10
vpmuludq ymm8, ymm5, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm6, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1152]
vpaddq ymm8, ymm8, ymm9
vpaddq ymm10, ymm8, ymm11
vpmuludq ymm8, ymm6, YMMWORD PTR [rdi+1216]
vpmuludq ymm9, ymm7, YMMWORD PTR [rdi+1184]
vpaddq ymm8, ymm8, ymm9
vpand ymm9, ymm8, ymm15
vpsrlq ymm11, ymm8, 24
vpsllq ymm9, ymm9, 24
vpaddq ymm10, ymm10, ymm9
vmovdqu YMMWORD PTR [rdi+1344], ymm10
vpmuludq ymm8, ymm7, YMMWORD PTR [rdi+1216]
vpaddq ymm10, ymm8, ymm11
vmovdqu YMMWORD PTR [rdi+1376], ymm10
vmovdqu YMMWORD PTR [rdi+1408], ymm12
vmovdqu YMMWORD PTR [rdi+1440], ymm13
vmovdqu YMMWORD PTR [rdi+1472], ymm14
vmovdqu ymm15, YMMWORD PTR [r10]
vmovdqu ymm8, YMMWORD PTR [rdi+4000]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm0, ymm9, YMMWORD PTR [rdi+8096]
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+7968]
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm1, ymm9, YMMWORD PTR [rdi+1408]
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+8032]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm2, ymm9, YMMWORD PTR [rdi+1440]
vpaddq ymm2, ymm2, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+1248]
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm3, ymm9, YMMWORD PTR [rdi+1472]
vpaddq ymm3, ymm3, ymm11
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+1280]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm4, ymm9, YMMWORD PTR [rdi+1792]
vpaddq ymm4, ymm4, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+1312]
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm5, ymm9, YMMWORD PTR [rdi+1856]
vpaddq ymm5, ymm5, ymm11
vmovdqa ymm11, ymm13
vmovdqu ymm8, YMMWORD PTR [rdi+1344]
vpsllq ymm9, ymm8, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm12, ymm12, 16
vpaddq ymm9, ymm9, ymm12
vpaddq ymm13, ymm8, ymm9
vpsubq ymm9, ymm8, ymm9
vpaddq ymm6, ymm9, YMMWORD PTR [rdi+2048]
vpaddq ymm6, ymm6, ymm10
vmovdqa ymm10, ymm13
vmovdqu ymm12, YMMWORD PTR [rdi+1376]
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpsrlq ymm8, ymm8, 16
vpaddq ymm9, ymm9, ymm8
vpaddq ymm13, ymm12, ymm9
vpsubq ymm9, ymm12, ymm9
vpaddq ymm7, ymm9, YMMWORD PTR [rdi+3264]
vpaddq ymm7, ymm7, ymm11
vmovdqa ymm11, ymm13
vpsrlq ymm12, ymm12, 16
vpsubq ymm10, ymm10, ymm12
vpaddq ymm13, ymm10, YMMWORD PTR [r10+160]
vpsllq ymm9, ymm13, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm0, ymm0, ymm10
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm10
vpaddq ymm2, ymm2, ymm9
vpsrlq ymm13, ymm13, 16
vmovdqu ymm8, YMMWORD PTR [r10+192]
vpsubq ymm13, ymm13, ymm8
vpsllq ymm9, ymm11, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm9, ymm9, ymm13
vpaddq ymm1, ymm1, ymm11
vpsubq ymm1, ymm1, ymm9
vpaddq ymm3, ymm3, ymm11
vpaddq ymm3, ymm3, ymm9
vpsrlq ymm13, ymm11, 16
vpsllq ymm9, ymm12, 32
vpand ymm9, ymm9, ymm15
vpaddq ymm9, ymm9, ymm13
vpaddq ymm2, ymm2, ymm12
vpsubq ymm2, ymm2, ymm9
vpaddq ymm4, ymm4, ymm12
vpaddq ymm4, ymm4, ymm9
vpsrlq ymm13, ymm12, 16
vpsubq ymm3, ymm3, ymm13
vpaddq ymm5, ymm5, ymm13
ret
.p2align 6
.globl vg_p384_add_avx2
vg_p384_add_avx2:
test r15, r15
je 20f
vpxor ymm15, ymm15, ymm15
vmovdqu ymm9, YMMWORD PTR [rdi+2752]
vpermq ymm10, ymm9, 221
vmovdqu ymm11, YMMWORD PTR [rdi+2496]
vpsubq ymm0, ymm10, ymm9
vpermq ymm11, ymm11, 255
vmovdqu ymm8, YMMWORD PTR [rdi+2240]
vpblendd ymm0, ymm0, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3008], ymm0
vmovdqu YMMWORD PTR [rdi+992], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2784]
vpermq ymm10, ymm9, 221
vmovdqu ymm11, YMMWORD PTR [rdi+2528]
vpsubq ymm1, ymm10, ymm9
vpermq ymm11, ymm11, 255
vmovdqu ymm8, YMMWORD PTR [rdi+2272]
vpblendd ymm1, ymm1, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3040], ymm1
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2816]
vpermq ymm10, ymm9, 221
vmovdqu ymm11, YMMWORD PTR [rdi+2560]
vpsubq ymm2, ymm10, ymm9
vpermq ymm11, ymm11, 255
vmovdqu ymm8, YMMWORD PTR [rdi+2304]
vpblendd ymm2, ymm2, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3072], ymm2
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2848]
vpermq ymm10, ymm9, 221
vmovdqu ymm11, YMMWORD PTR [rdi+2592]
vpsubq ymm3, ymm10, ymm9
vpermq ymm11, ymm11, 255
vmovdqu ymm8, YMMWORD PTR [rdi+2336]
vpblendd ymm3, ymm3, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3104], ymm3
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2880]
vpermq ymm10, ymm9, 221
vmovdqu ymm11, YMMWORD PTR [rdi+2624]
vpsubq ymm4, ymm10, ymm9
vpermq ymm11, ymm11, 255
vmovdqu ymm8, YMMWORD PTR [rdi+2368]
vpblendd ymm4, ymm4, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3136], ymm4
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2912]
vpermq ymm10, ymm9, 221
vmovdqu ymm11, YMMWORD PTR [rdi+2656]
vpsubq ymm5, ymm10, ymm9
vpermq ymm11, ymm11, 255
vmovdqu ymm8, YMMWORD PTR [rdi+2400]
vpblendd ymm5, ymm5, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3168], ymm5
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2944]
vpermq ymm10, ymm9, 221
vmovdqu ymm11, YMMWORD PTR [rdi+2688]
vpsubq ymm6, ymm10, ymm9
vpermq ymm11, ymm11, 255
vmovdqu ymm8, YMMWORD PTR [rdi+2432]
vpblendd ymm6, ymm6, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3200], ymm6
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2976]
vpermq ymm10, ymm9, 221
vmovdqu ymm11, YMMWORD PTR [rdi+2720]
vpsubq ymm7, ymm10, ymm9
vpermq ymm11, ymm11, 255
vmovdqu ymm8, YMMWORD PTR [rdi+2464]
vpblendd ymm7, ymm7, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3232], ymm7
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vmovdqu ymm9, YMMWORD PTR [rdi+2496]
vpermq ymm9, ymm9, 170
vpermq ymm10, ymm0, 0
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3008]
vmovdqu YMMWORD PTR [rdi+3008], ymm9
vpaddq ymm10, ymm9, ymm9
vpermq ymm12, ymm0, 85
vpermq ymm13, ymm11, 85
vmovdqa ymm8, ymm10
vpblendd ymm8, ymm8, ymm11, 3
vmovdqa ymm0, ymm10
vpblendd ymm0, ymm0, ymm12, 3
vpblendd ymm0, ymm0, ymm13, 48
vmovdqu YMMWORD PTR [rdi+992], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2528]
vpermq ymm9, ymm9, 170
vpermq ymm10, ymm1, 0
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3040]
vmovdqu YMMWORD PTR [rdi+3040], ymm9
vpaddq ymm10, ymm9, ymm9
vpermq ymm12, ymm1, 85
vpermq ymm13, ymm11, 85
vmovdqa ymm8, ymm10
vpblendd ymm8, ymm8, ymm11, 3
vmovdqa ymm1, ymm10
vpblendd ymm1, ymm1, ymm12, 3
vpblendd ymm1, ymm1, ymm13, 48
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2560]
vpermq ymm9, ymm9, 170
vpermq ymm10, ymm2, 0
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3072]
vmovdqu YMMWORD PTR [rdi+3072], ymm9
vpaddq ymm10, ymm9, ymm9
vpermq ymm12, ymm2, 85
vpermq ymm13, ymm11, 85
vmovdqa ymm8, ymm10
vpblendd ymm8, ymm8, ymm11, 3
vmovdqa ymm2, ymm10
vpblendd ymm2, ymm2, ymm12, 3
vpblendd ymm2, ymm2, ymm13, 48
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2592]
vpermq ymm9, ymm9, 170
vpermq ymm10, ymm3, 0
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3104]
vmovdqu YMMWORD PTR [rdi+3104], ymm9
vpaddq ymm10, ymm9, ymm9
vpermq ymm12, ymm3, 85
vpermq ymm13, ymm11, 85
vmovdqa ymm8, ymm10
vpblendd ymm8, ymm8, ymm11, 3
vmovdqa ymm3, ymm10
vpblendd ymm3, ymm3, ymm12, 3
vpblendd ymm3, ymm3, ymm13, 48
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2624]
vpermq ymm9, ymm9, 170
vpermq ymm10, ymm4, 0
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3136]
vmovdqu YMMWORD PTR [rdi+3136], ymm9
vpaddq ymm10, ymm9, ymm9
vpermq ymm12, ymm4, 85
vpermq ymm13, ymm11, 85
vmovdqa ymm8, ymm10
vpblendd ymm8, ymm8, ymm11, 3
vmovdqa ymm4, ymm10
vpblendd ymm4, ymm4, ymm12, 3
vpblendd ymm4, ymm4, ymm13, 48
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2656]
vpermq ymm9, ymm9, 170
vpermq ymm10, ymm5, 0
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3168]
vmovdqu YMMWORD PTR [rdi+3168], ymm9
vpaddq ymm10, ymm9, ymm9
vpermq ymm12, ymm5, 85
vpermq ymm13, ymm11, 85
vmovdqa ymm8, ymm10
vpblendd ymm8, ymm8, ymm11, 3
vmovdqa ymm5, ymm10
vpblendd ymm5, ymm5, ymm12, 3
vpblendd ymm5, ymm5, ymm13, 48
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2688]
vpermq ymm9, ymm9, 170
vpermq ymm10, ymm6, 0
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3200]
vmovdqu YMMWORD PTR [rdi+3200], ymm9
vpaddq ymm10, ymm9, ymm9
vpermq ymm12, ymm6, 85
vpermq ymm13, ymm11, 85
vmovdqa ymm8, ymm10
vpblendd ymm8, ymm8, ymm11, 3
vmovdqa ymm6, ymm10
vpblendd ymm6, ymm6, ymm12, 3
vpblendd ymm6, ymm6, ymm13, 48
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2720]
vpermq ymm9, ymm9, 170
vpermq ymm10, ymm7, 0
vpaddq ymm9, ymm9, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3232]
vmovdqu YMMWORD PTR [rdi+3232], ymm9
vpaddq ymm10, ymm9, ymm9
vpermq ymm12, ymm7, 85
vpermq ymm13, ymm11, 85
vmovdqa ymm8, ymm10
vpblendd ymm8, ymm8, ymm11, 3
vmovdqa ymm7, ymm10
vpblendd ymm7, ymm7, ymm12, 3
vpblendd ymm7, ymm7, ymm13, 48
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vpaddq ymm9, ymm0, ymm0
vmovdqu ymm10, YMMWORD PTR [rdi+2752]
vpermq ymm10, ymm10, 85
vpsubq ymm9, ymm9, ymm10
vpermq ymm11, ymm0, 170
vpermq ymm8, ymm0, 85
vpblendd ymm11, ymm11, ymm9, 3
vmovdqu ymm13, YMMWORD PTR [rdi+2496]
vpxor ymm14, ymm14, ymm14
vmovdqu ymm0, YMMWORD PTR [rdi+3008]
vpsubq ymm13, ymm14, ymm13
vmovdqu YMMWORD PTR [rdi+3008], ymm11
vpblendd ymm0, ymm0, ymm9, 3
vpblendd ymm0, ymm0, ymm13, 48
vpblendd ymm0, ymm0, ymm11, 192
vpblendd ymm8, ymm8, ymm9, 3
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+992], ymm8
vpaddq ymm9, ymm1, ymm1
vmovdqu ymm10, YMMWORD PTR [rdi+2784]
vpermq ymm10, ymm10, 85
vpsubq ymm9, ymm9, ymm10
vpermq ymm11, ymm1, 170
vpermq ymm8, ymm1, 85
vpblendd ymm11, ymm11, ymm9, 3
vmovdqu ymm13, YMMWORD PTR [rdi+2528]
vpxor ymm14, ymm14, ymm14
vmovdqu ymm1, YMMWORD PTR [rdi+3040]
vpsubq ymm13, ymm14, ymm13
vmovdqu YMMWORD PTR [rdi+3040], ymm11
vpblendd ymm1, ymm1, ymm9, 3
vpblendd ymm1, ymm1, ymm13, 48
vpblendd ymm1, ymm1, ymm11, 192
vpblendd ymm8, ymm8, ymm9, 3
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vpaddq ymm9, ymm2, ymm2
vmovdqu ymm10, YMMWORD PTR [rdi+2816]
vpermq ymm10, ymm10, 85
vpsubq ymm9, ymm9, ymm10
vpermq ymm11, ymm2, 170
vpermq ymm8, ymm2, 85
vpblendd ymm11, ymm11, ymm9, 3
vmovdqu ymm13, YMMWORD PTR [rdi+2560]
vpxor ymm14, ymm14, ymm14
vmovdqu ymm2, YMMWORD PTR [rdi+3072]
vpsubq ymm13, ymm14, ymm13
vmovdqu YMMWORD PTR [rdi+3072], ymm11
vpblendd ymm2, ymm2, ymm9, 3
vpblendd ymm2, ymm2, ymm13, 48
vpblendd ymm2, ymm2, ymm11, 192
vpblendd ymm8, ymm8, ymm9, 3
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vpaddq ymm9, ymm3, ymm3
vmovdqu ymm10, YMMWORD PTR [rdi+2848]
vpermq ymm10, ymm10, 85
vpsubq ymm9, ymm9, ymm10
vpermq ymm11, ymm3, 170
vpermq ymm8, ymm3, 85
vpblendd ymm11, ymm11, ymm9, 3
vmovdqu ymm13, YMMWORD PTR [rdi+2592]
vpxor ymm14, ymm14, ymm14
vmovdqu ymm3, YMMWORD PTR [rdi+3104]
vpsubq ymm13, ymm14, ymm13
vmovdqu YMMWORD PTR [rdi+3104], ymm11
vpblendd ymm3, ymm3, ymm9, 3
vpblendd ymm3, ymm3, ymm13, 48
vpblendd ymm3, ymm3, ymm11, 192
vpblendd ymm8, ymm8, ymm9, 3
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vpaddq ymm9, ymm4, ymm4
vmovdqu ymm10, YMMWORD PTR [rdi+2880]
vpermq ymm10, ymm10, 85
vpsubq ymm9, ymm9, ymm10
vpermq ymm11, ymm4, 170
vpermq ymm8, ymm4, 85
vpblendd ymm11, ymm11, ymm9, 3
vmovdqu ymm13, YMMWORD PTR [rdi+2624]
vpxor ymm14, ymm14, ymm14
vmovdqu ymm4, YMMWORD PTR [rdi+3136]
vpsubq ymm13, ymm14, ymm13
vmovdqu YMMWORD PTR [rdi+3136], ymm11
vpblendd ymm4, ymm4, ymm9, 3
vpblendd ymm4, ymm4, ymm13, 48
vpblendd ymm4, ymm4, ymm11, 192
vpblendd ymm8, ymm8, ymm9, 3
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vpaddq ymm9, ymm5, ymm5
vmovdqu ymm10, YMMWORD PTR [rdi+2912]
vpermq ymm10, ymm10, 85
vpsubq ymm9, ymm9, ymm10
vpermq ymm11, ymm5, 170
vpermq ymm8, ymm5, 85
vpblendd ymm11, ymm11, ymm9, 3
vmovdqu ymm13, YMMWORD PTR [rdi+2656]
vpxor ymm14, ymm14, ymm14
vmovdqu ymm5, YMMWORD PTR [rdi+3168]
vpsubq ymm13, ymm14, ymm13
vmovdqu YMMWORD PTR [rdi+3168], ymm11
vpblendd ymm5, ymm5, ymm9, 3
vpblendd ymm5, ymm5, ymm13, 48
vpblendd ymm5, ymm5, ymm11, 192
vpblendd ymm8, ymm8, ymm9, 3
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vpaddq ymm9, ymm6, ymm6
vmovdqu ymm10, YMMWORD PTR [rdi+2944]
vpermq ymm10, ymm10, 85
vpsubq ymm9, ymm9, ymm10
vpermq ymm11, ymm6, 170
vpermq ymm8, ymm6, 85
vpblendd ymm11, ymm11, ymm9, 3
vmovdqu ymm13, YMMWORD PTR [rdi+2688]
vpxor ymm14, ymm14, ymm14
vmovdqu ymm6, YMMWORD PTR [rdi+3200]
vpsubq ymm13, ymm14, ymm13
vmovdqu YMMWORD PTR [rdi+3200], ymm11
vpblendd ymm6, ymm6, ymm9, 3
vpblendd ymm6, ymm6, ymm13, 48
vpblendd ymm6, ymm6, ymm11, 192
vpblendd ymm8, ymm8, ymm9, 3
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vpaddq ymm9, ymm7, ymm7
vmovdqu ymm10, YMMWORD PTR [rdi+2976]
vpermq ymm10, ymm10, 85
vpsubq ymm9, ymm9, ymm10
vpermq ymm11, ymm7, 170
vpermq ymm8, ymm7, 85
vpblendd ymm11, ymm11, ymm9, 3
vmovdqu ymm13, YMMWORD PTR [rdi+2720]
vpxor ymm14, ymm14, ymm14
vmovdqu ymm7, YMMWORD PTR [rdi+3232]
vpsubq ymm13, ymm14, ymm13
vmovdqu YMMWORD PTR [rdi+3232], ymm11
vpblendd ymm7, ymm7, ymm9, 3
vpblendd ymm7, ymm7, ymm13, 48
vpblendd ymm7, ymm7, ymm11, 192
vpblendd ymm8, ymm8, ymm9, 3
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vpermq ymm9, ymm0, 85
vpsubq ymm10, ymm0, ymm9
vpermq ymm11, ymm0, 170
vpaddq ymm12, ymm11, ymm11
vpsubq ymm10, ymm10, ymm12
vpermq ymm10, ymm10, 0
vpermq ymm13, ymm0, 255
vpxor ymm12, ymm12, ymm12
vpsubq ymm12, ymm12, ymm10
vpblendd ymm12, ymm12, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2496], ymm12
vpsubq ymm12, ymm11, ymm10
vpsubq ymm0, ymm10, ymm13
vpaddq ymm8, ymm10, ymm13
vpblendd ymm8, ymm8, ymm9, 12
vpblendd ymm8, ymm8, ymm12, 3
vpblendd ymm8, ymm8, ymm10, 192
vmovdqu ymm11, YMMWORD PTR [rdi+2752]
vmovdqu ymm13, YMMWORD PTR [rdi+3008]
vpblendd ymm0, ymm0, ymm13, 3
vpblendd ymm0, ymm0, ymm11, 12
vpblendd ymm0, ymm0, ymm10, 192
vmovdqu YMMWORD PTR [rdi+992], ymm8
vpermq ymm9, ymm1, 85
vpsubq ymm10, ymm1, ymm9
vpermq ymm11, ymm1, 170
vpaddq ymm12, ymm11, ymm11
vpsubq ymm10, ymm10, ymm12
vpermq ymm10, ymm10, 0
vpermq ymm13, ymm1, 255
vpxor ymm12, ymm12, ymm12
vpsubq ymm12, ymm12, ymm10
vpblendd ymm12, ymm12, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2528], ymm12
vpsubq ymm12, ymm11, ymm10
vpsubq ymm1, ymm10, ymm13
vpaddq ymm8, ymm10, ymm13
vpblendd ymm8, ymm8, ymm9, 12
vpblendd ymm8, ymm8, ymm12, 3
vpblendd ymm8, ymm8, ymm10, 192
vmovdqu ymm11, YMMWORD PTR [rdi+2784]
vmovdqu ymm13, YMMWORD PTR [rdi+3040]
vpblendd ymm1, ymm1, ymm13, 3
vpblendd ymm1, ymm1, ymm11, 12
vpblendd ymm1, ymm1, ymm10, 192
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vpermq ymm9, ymm2, 85
vpsubq ymm10, ymm2, ymm9
vpermq ymm11, ymm2, 170
vpaddq ymm12, ymm11, ymm11
vpsubq ymm10, ymm10, ymm12
vpermq ymm10, ymm10, 0
vpermq ymm13, ymm2, 255
vpxor ymm12, ymm12, ymm12
vpsubq ymm12, ymm12, ymm10
vpblendd ymm12, ymm12, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2560], ymm12
vpsubq ymm12, ymm11, ymm10
vpsubq ymm2, ymm10, ymm13
vpaddq ymm8, ymm10, ymm13
vpblendd ymm8, ymm8, ymm9, 12
vpblendd ymm8, ymm8, ymm12, 3
vpblendd ymm8, ymm8, ymm10, 192
vmovdqu ymm11, YMMWORD PTR [rdi+2816]
vmovdqu ymm13, YMMWORD PTR [rdi+3072]
vpblendd ymm2, ymm2, ymm13, 3
vpblendd ymm2, ymm2, ymm11, 12
vpblendd ymm2, ymm2, ymm10, 192
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vpermq ymm9, ymm3, 85
vpsubq ymm10, ymm3, ymm9
vpermq ymm11, ymm3, 170
vpaddq ymm12, ymm11, ymm11
vpsubq ymm10, ymm10, ymm12
vpermq ymm10, ymm10, 0
vpermq ymm13, ymm3, 255
vpxor ymm12, ymm12, ymm12
vpsubq ymm12, ymm12, ymm10
vpblendd ymm12, ymm12, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2592], ymm12
vpsubq ymm12, ymm11, ymm10
vpsubq ymm3, ymm10, ymm13
vpaddq ymm8, ymm10, ymm13
vpblendd ymm8, ymm8, ymm9, 12
vpblendd ymm8, ymm8, ymm12, 3
vpblendd ymm8, ymm8, ymm10, 192
vmovdqu ymm11, YMMWORD PTR [rdi+2848]
vmovdqu ymm13, YMMWORD PTR [rdi+3104]
vpblendd ymm3, ymm3, ymm13, 3
vpblendd ymm3, ymm3, ymm11, 12
vpblendd ymm3, ymm3, ymm10, 192
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vpermq ymm9, ymm4, 85
vpsubq ymm10, ymm4, ymm9
vpermq ymm11, ymm4, 170
vpaddq ymm12, ymm11, ymm11
vpsubq ymm10, ymm10, ymm12
vpermq ymm10, ymm10, 0
vpermq ymm13, ymm4, 255
vpxor ymm12, ymm12, ymm12
vpsubq ymm12, ymm12, ymm10
vpblendd ymm12, ymm12, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2624], ymm12
vpsubq ymm12, ymm11, ymm10
vpsubq ymm4, ymm10, ymm13
vpaddq ymm8, ymm10, ymm13
vpblendd ymm8, ymm8, ymm9, 12
vpblendd ymm8, ymm8, ymm12, 3
vpblendd ymm8, ymm8, ymm10, 192
vmovdqu ymm11, YMMWORD PTR [rdi+2880]
vmovdqu ymm13, YMMWORD PTR [rdi+3136]
vpblendd ymm4, ymm4, ymm13, 3
vpblendd ymm4, ymm4, ymm11, 12
vpblendd ymm4, ymm4, ymm10, 192
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vpermq ymm9, ymm5, 85
vpsubq ymm10, ymm5, ymm9
vpermq ymm11, ymm5, 170
vpaddq ymm12, ymm11, ymm11
vpsubq ymm10, ymm10, ymm12
vpermq ymm10, ymm10, 0
vpermq ymm13, ymm5, 255
vpxor ymm12, ymm12, ymm12
vpsubq ymm12, ymm12, ymm10
vpblendd ymm12, ymm12, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2656], ymm12
vpsubq ymm12, ymm11, ymm10
vpsubq ymm5, ymm10, ymm13
vpaddq ymm8, ymm10, ymm13
vpblendd ymm8, ymm8, ymm9, 12
vpblendd ymm8, ymm8, ymm12, 3
vpblendd ymm8, ymm8, ymm10, 192
vmovdqu ymm11, YMMWORD PTR [rdi+2912]
vmovdqu ymm13, YMMWORD PTR [rdi+3168]
vpblendd ymm5, ymm5, ymm13, 3
vpblendd ymm5, ymm5, ymm11, 12
vpblendd ymm5, ymm5, ymm10, 192
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vpermq ymm9, ymm6, 85
vpsubq ymm10, ymm6, ymm9
vpermq ymm11, ymm6, 170
vpaddq ymm12, ymm11, ymm11
vpsubq ymm10, ymm10, ymm12
vpermq ymm10, ymm10, 0
vpermq ymm13, ymm6, 255
vpxor ymm12, ymm12, ymm12
vpsubq ymm12, ymm12, ymm10
vpblendd ymm12, ymm12, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2688], ymm12
vpsubq ymm12, ymm11, ymm10
vpsubq ymm6, ymm10, ymm13
vpaddq ymm8, ymm10, ymm13
vpblendd ymm8, ymm8, ymm9, 12
vpblendd ymm8, ymm8, ymm12, 3
vpblendd ymm8, ymm8, ymm10, 192
vmovdqu ymm11, YMMWORD PTR [rdi+2944]
vmovdqu ymm13, YMMWORD PTR [rdi+3200]
vpblendd ymm6, ymm6, ymm13, 3
vpblendd ymm6, ymm6, ymm11, 12
vpblendd ymm6, ymm6, ymm10, 192
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vpermq ymm9, ymm7, 85
vpsubq ymm10, ymm7, ymm9
vpermq ymm11, ymm7, 170
vpaddq ymm12, ymm11, ymm11
vpsubq ymm10, ymm10, ymm12
vpermq ymm10, ymm10, 0
vpermq ymm13, ymm7, 255
vpxor ymm12, ymm12, ymm12
vpsubq ymm12, ymm12, ymm10
vpblendd ymm12, ymm12, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2720], ymm12
vpsubq ymm12, ymm11, ymm10
vpsubq ymm7, ymm10, ymm13
vpaddq ymm8, ymm10, ymm13
vpblendd ymm8, ymm8, ymm9, 12
vpblendd ymm8, ymm8, ymm12, 3
vpblendd ymm8, ymm8, ymm10, 192
vmovdqu ymm11, YMMWORD PTR [rdi+2976]
vmovdqu ymm13, YMMWORD PTR [rdi+3232]
vpblendd ymm7, ymm7, ymm13, 3
vpblendd ymm7, ymm7, ymm11, 12
vpblendd ymm7, ymm7, ymm10, 192
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vpermq ymm9, ymm0, 255
vpermq ymm10, ymm0, 85
vpsubq ymm10, ymm0, ymm10
vpermq ymm10, ymm10, 0
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3008]
vpblendd ymm11, ymm15, ymm11, 192
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm0, 170
vpaddq ymm13, ymm12, ymm12
vpaddq ymm12, ymm12, ymm13
vpaddq ymm12, ymm12, ymm12
vpblendd ymm10, ymm10, ymm12, 3
vmovdqa ymm0, ymm10
vpblendd ymm10, ymm10, ymm9, 48
vmovdqu YMMWORD PTR [rdi+2752], ymm10
vpermq ymm9, ymm1, 255
vpermq ymm10, ymm1, 85
vpsubq ymm10, ymm1, ymm10
vpermq ymm10, ymm10, 0
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3040]
vpblendd ymm11, ymm15, ymm11, 192
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm1, 170
vpaddq ymm13, ymm12, ymm12
vpaddq ymm12, ymm12, ymm13
vpaddq ymm12, ymm12, ymm12
vpblendd ymm10, ymm10, ymm12, 3
vmovdqa ymm1, ymm10
vpblendd ymm10, ymm10, ymm9, 48
vmovdqu YMMWORD PTR [rdi+2784], ymm10
vpermq ymm9, ymm2, 255
vpermq ymm10, ymm2, 85
vpsubq ymm10, ymm2, ymm10
vpermq ymm10, ymm10, 0
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3072]
vpblendd ymm11, ymm15, ymm11, 192
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm2, 170
vpaddq ymm13, ymm12, ymm12
vpaddq ymm12, ymm12, ymm13
vpaddq ymm12, ymm12, ymm12
vpblendd ymm10, ymm10, ymm12, 3
vmovdqa ymm2, ymm10
vpblendd ymm10, ymm10, ymm9, 48
vmovdqu YMMWORD PTR [rdi+2816], ymm10
vpermq ymm9, ymm3, 255
vpermq ymm10, ymm3, 85
vpsubq ymm10, ymm3, ymm10
vpermq ymm10, ymm10, 0
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3104]
vpblendd ymm11, ymm15, ymm11, 192
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm3, 170
vpaddq ymm13, ymm12, ymm12
vpaddq ymm12, ymm12, ymm13
vpaddq ymm12, ymm12, ymm12
vpblendd ymm10, ymm10, ymm12, 3
vmovdqa ymm3, ymm10
vpblendd ymm10, ymm10, ymm9, 48
vmovdqu YMMWORD PTR [rdi+2848], ymm10
vpermq ymm9, ymm4, 255
vpermq ymm10, ymm4, 85
vpsubq ymm10, ymm4, ymm10
vpermq ymm10, ymm10, 0
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3136]
vpblendd ymm11, ymm15, ymm11, 192
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm4, 170
vpaddq ymm13, ymm12, ymm12
vpaddq ymm12, ymm12, ymm13
vpaddq ymm12, ymm12, ymm12
vpblendd ymm10, ymm10, ymm12, 3
vmovdqa ymm4, ymm10
vpblendd ymm10, ymm10, ymm9, 48
vmovdqu YMMWORD PTR [rdi+2880], ymm10
vpermq ymm9, ymm5, 255
vpermq ymm10, ymm5, 85
vpsubq ymm10, ymm5, ymm10
vpermq ymm10, ymm10, 0
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3168]
vpblendd ymm11, ymm15, ymm11, 192
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm5, 170
vpaddq ymm13, ymm12, ymm12
vpaddq ymm12, ymm12, ymm13
vpaddq ymm12, ymm12, ymm12
vpblendd ymm10, ymm10, ymm12, 3
vmovdqa ymm5, ymm10
vpblendd ymm10, ymm10, ymm9, 48
vmovdqu YMMWORD PTR [rdi+2912], ymm10
vpermq ymm9, ymm6, 255
vpermq ymm10, ymm6, 85
vpsubq ymm10, ymm6, ymm10
vpermq ymm10, ymm10, 0
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3200]
vpblendd ymm11, ymm15, ymm11, 192
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm6, 170
vpaddq ymm13, ymm12, ymm12
vpaddq ymm12, ymm12, ymm13
vpaddq ymm12, ymm12, ymm12
vpblendd ymm10, ymm10, ymm12, 3
vmovdqa ymm6, ymm10
vpblendd ymm10, ymm10, ymm9, 48
vmovdqu YMMWORD PTR [rdi+2944], ymm10
vpermq ymm9, ymm7, 255
vpermq ymm10, ymm7, 85
vpsubq ymm10, ymm7, ymm10
vpermq ymm10, ymm10, 0
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+3232]
vpblendd ymm11, ymm15, ymm11, 192
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm7, 170
vpaddq ymm13, ymm12, ymm12
vpaddq ymm12, ymm12, ymm13
vpaddq ymm12, ymm12, ymm12
vpblendd ymm10, ymm10, ymm12, 3
vmovdqa ymm7, ymm10
vpblendd ymm10, ymm10, ymm9, 48
vmovdqu YMMWORD PTR [rdi+2976], ymm10
jmp 21f
20:
xor eax, eax
mov QWORD PTR [rdi+2296], rax
mov QWORD PTR [rdi+2328], rax
mov QWORD PTR [rdi+2360], rax
mov QWORD PTR [rdi+2392], rax
mov QWORD PTR [rdi+2424], rax
mov QWORD PTR [rdi+2456], rax
mov QWORD PTR [rdi+2488], rax
mov eax, 1
mov QWORD PTR [rdi+2264], rax
vmovdqu ymm0, YMMWORD PTR [rdi+2240]
vmovdqu ymm1, YMMWORD PTR [rdi+2272]
vmovdqu ymm2, YMMWORD PTR [rdi+2304]
vmovdqu ymm3, YMMWORD PTR [rdi+2336]
vmovdqu ymm4, YMMWORD PTR [rdi+2368]
vmovdqu ymm5, YMMWORD PTR [rdi+2400]
vmovdqu ymm6, YMMWORD PTR [rdi+2432]
vmovdqu ymm7, YMMWORD PTR [rdi+2464]
call vg_p384_sqr4_avx2
vpxor ymm15, ymm15, ymm15
vmovdqu ymm9, YMMWORD PTR [rdi+2240]
vpermq ymm10, ymm9, 0
vpxor ymm11, ymm11, ymm11
vpsubq ymm10, ymm11, ymm10
vpermq ymm12, ymm9, 255
vpblendd ymm10, ymm10, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2496], ymm10
vpermq ymm13, ymm0, 0
vpsubq ymm11, ymm13, ymm12
vpaddq ymm10, ymm11, ymm11
vpaddq ymm11, ymm11, ymm10
vpaddq ymm11, ymm11, ymm11
vpermq ymm10, ymm9, 85
vpaddq ymm10, ymm10, ymm10
vpaddq ymm9, ymm10, ymm12
vpblendd ymm11, ymm11, ymm10, 12
vpblendd ymm11, ymm11, ymm13, 48
vpblendd ymm11, ymm11, ymm9, 192
vmovdqu YMMWORD PTR [rdi+2752], ymm11
vmovdqu ymm9, YMMWORD PTR [rdi+2272]
vpermq ymm10, ymm9, 0
vpxor ymm11, ymm11, ymm11
vpsubq ymm10, ymm11, ymm10
vpermq ymm12, ymm9, 255
vpblendd ymm10, ymm10, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2528], ymm10
vpermq ymm13, ymm1, 0
vpsubq ymm11, ymm13, ymm12
vpaddq ymm10, ymm11, ymm11
vpaddq ymm11, ymm11, ymm10
vpaddq ymm11, ymm11, ymm11
vpermq ymm10, ymm9, 85
vpaddq ymm10, ymm10, ymm10
vpaddq ymm9, ymm10, ymm12
vpblendd ymm11, ymm11, ymm10, 12
vpblendd ymm11, ymm11, ymm13, 48
vpblendd ymm11, ymm11, ymm9, 192
vmovdqu YMMWORD PTR [rdi+2784], ymm11
vmovdqu ymm9, YMMWORD PTR [rdi+2304]
vpermq ymm10, ymm9, 0
vpxor ymm11, ymm11, ymm11
vpsubq ymm10, ymm11, ymm10
vpermq ymm12, ymm9, 255
vpblendd ymm10, ymm10, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2560], ymm10
vpermq ymm13, ymm2, 0
vpsubq ymm11, ymm13, ymm12
vpaddq ymm10, ymm11, ymm11
vpaddq ymm11, ymm11, ymm10
vpaddq ymm11, ymm11, ymm11
vpermq ymm10, ymm9, 85
vpaddq ymm10, ymm10, ymm10
vpaddq ymm9, ymm10, ymm12
vpblendd ymm11, ymm11, ymm10, 12
vpblendd ymm11, ymm11, ymm13, 48
vpblendd ymm11, ymm11, ymm9, 192
vmovdqu YMMWORD PTR [rdi+2816], ymm11
vmovdqu ymm9, YMMWORD PTR [rdi+2336]
vpermq ymm10, ymm9, 0
vpxor ymm11, ymm11, ymm11
vpsubq ymm10, ymm11, ymm10
vpermq ymm12, ymm9, 255
vpblendd ymm10, ymm10, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2592], ymm10
vpermq ymm13, ymm3, 0
vpsubq ymm11, ymm13, ymm12
vpaddq ymm10, ymm11, ymm11
vpaddq ymm11, ymm11, ymm10
vpaddq ymm11, ymm11, ymm11
vpermq ymm10, ymm9, 85
vpaddq ymm10, ymm10, ymm10
vpaddq ymm9, ymm10, ymm12
vpblendd ymm11, ymm11, ymm10, 12
vpblendd ymm11, ymm11, ymm13, 48
vpblendd ymm11, ymm11, ymm9, 192
vmovdqu YMMWORD PTR [rdi+2848], ymm11
vmovdqu ymm9, YMMWORD PTR [rdi+2368]
vpermq ymm10, ymm9, 0
vpxor ymm11, ymm11, ymm11
vpsubq ymm10, ymm11, ymm10
vpermq ymm12, ymm9, 255
vpblendd ymm10, ymm10, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2624], ymm10
vpermq ymm13, ymm4, 0
vpsubq ymm11, ymm13, ymm12
vpaddq ymm10, ymm11, ymm11
vpaddq ymm11, ymm11, ymm10
vpaddq ymm11, ymm11, ymm11
vpermq ymm10, ymm9, 85
vpaddq ymm10, ymm10, ymm10
vpaddq ymm9, ymm10, ymm12
vpblendd ymm11, ymm11, ymm10, 12
vpblendd ymm11, ymm11, ymm13, 48
vpblendd ymm11, ymm11, ymm9, 192
vmovdqu YMMWORD PTR [rdi+2880], ymm11
vmovdqu ymm9, YMMWORD PTR [rdi+2400]
vpermq ymm10, ymm9, 0
vpxor ymm11, ymm11, ymm11
vpsubq ymm10, ymm11, ymm10
vpermq ymm12, ymm9, 255
vpblendd ymm10, ymm10, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2656], ymm10
vpermq ymm13, ymm5, 0
vpsubq ymm11, ymm13, ymm12
vpaddq ymm10, ymm11, ymm11
vpaddq ymm11, ymm11, ymm10
vpaddq ymm11, ymm11, ymm11
vpermq ymm10, ymm9, 85
vpaddq ymm10, ymm10, ymm10
vpaddq ymm9, ymm10, ymm12
vpblendd ymm11, ymm11, ymm10, 12
vpblendd ymm11, ymm11, ymm13, 48
vpblendd ymm11, ymm11, ymm9, 192
vmovdqu YMMWORD PTR [rdi+2912], ymm11
vmovdqu ymm9, YMMWORD PTR [rdi+2432]
vpermq ymm10, ymm9, 0
vpxor ymm11, ymm11, ymm11
vpsubq ymm10, ymm11, ymm10
vpermq ymm12, ymm9, 255
vpblendd ymm10, ymm10, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2688], ymm10
vpermq ymm13, ymm6, 0
vpsubq ymm11, ymm13, ymm12
vpaddq ymm10, ymm11, ymm11
vpaddq ymm11, ymm11, ymm10
vpaddq ymm11, ymm11, ymm11
vpermq ymm10, ymm9, 85
vpaddq ymm10, ymm10, ymm10
vpaddq ymm9, ymm10, ymm12
vpblendd ymm11, ymm11, ymm10, 12
vpblendd ymm11, ymm11, ymm13, 48
vpblendd ymm11, ymm11, ymm9, 192
vmovdqu YMMWORD PTR [rdi+2944], ymm11
vmovdqu ymm9, YMMWORD PTR [rdi+2464]
vpermq ymm10, ymm9, 0
vpxor ymm11, ymm11, ymm11
vpsubq ymm10, ymm11, ymm10
vpermq ymm12, ymm9, 255
vpblendd ymm10, ymm10, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2720], ymm10
vpermq ymm13, ymm7, 0
vpsubq ymm11, ymm13, ymm12
vpaddq ymm10, ymm11, ymm11
vpaddq ymm11, ymm11, ymm10
vpaddq ymm11, ymm11, ymm11
vpermq ymm10, ymm9, 85
vpaddq ymm10, ymm10, ymm10
vpaddq ymm9, ymm10, ymm12
vpblendd ymm11, ymm11, ymm10, 12
vpblendd ymm11, ymm11, ymm13, 48
vpblendd ymm11, ymm11, ymm9, 192
vmovdqu YMMWORD PTR [rdi+2976], ymm11
mov r15d, 1
21:
vmovdqu ymm0, YMMWORD PTR [rdi+2752]
vpermq ymm0, ymm0, 212
vmovdqu ymm1, YMMWORD PTR [rdi+2784]
vpermq ymm1, ymm1, 212
vmovdqu ymm2, YMMWORD PTR [rdi+2816]
vpermq ymm2, ymm2, 212
vmovdqu ymm3, YMMWORD PTR [rdi+2848]
vpermq ymm3, ymm3, 212
vmovdqu ymm4, YMMWORD PTR [rdi+2880]
vpermq ymm4, ymm4, 212
vmovdqu ymm5, YMMWORD PTR [rdi+2912]
vpermq ymm5, ymm5, 212
vmovdqu ymm6, YMMWORD PTR [rdi+2944]
vpermq ymm6, ymm6, 212
vmovdqu ymm7, YMMWORD PTR [rdi+2976]
vpermq ymm7, ymm7, 212
ret
.p2align 6
.globl v1
v1:
lea rsp, [rsp-88]
mov r9, rsp
add r9, 8
cmp rdx, 48
jb 20f
movzx r10d, BYTE PTR [rsi]
mov BYTE PTR [r9], r10b
movzx r10d, BYTE PTR [rsi+1]
mov BYTE PTR [r9+1], r10b
movzx r10d, BYTE PTR [rsi+2]
mov BYTE PTR [r9+2], r10b
movzx r10d, BYTE PTR [rsi+3]
mov BYTE PTR [r9+3], r10b
movzx r10d, BYTE PTR [rsi+4]
mov BYTE PTR [r9+4], r10b
movzx r10d, BYTE PTR [rsi+5]
mov BYTE PTR [r9+5], r10b
movzx r10d, BYTE PTR [rsi+6]
mov BYTE PTR [r9+6], r10b
movzx r10d, BYTE PTR [rsi+7]
mov BYTE PTR [r9+7], r10b
movzx r10d, BYTE PTR [rsi+8]
mov BYTE PTR [r9+8], r10b
movzx r10d, BYTE PTR [rsi+9]
mov BYTE PTR [r9+9], r10b
movzx r10d, BYTE PTR [rsi+10]
mov BYTE PTR [r9+10], r10b
movzx r10d, BYTE PTR [rsi+11]
mov BYTE PTR [r9+11], r10b
movzx r10d, BYTE PTR [rsi+12]
mov BYTE PTR [r9+12], r10b
movzx r10d, BYTE PTR [rsi+13]
mov BYTE PTR [r9+13], r10b
movzx r10d, BYTE PTR [rsi+14]
mov BYTE PTR [r9+14], r10b
movzx r10d, BYTE PTR [rsi+15]
mov BYTE PTR [r9+15], r10b
movzx r10d, BYTE PTR [rsi+16]
mov BYTE PTR [r9+16], r10b
movzx r10d, BYTE PTR [rsi+17]
mov BYTE PTR [r9+17], r10b
movzx r10d, BYTE PTR [rsi+18]
mov BYTE PTR [r9+18], r10b
movzx r10d, BYTE PTR [rsi+19]
mov BYTE PTR [r9+19], r10b
movzx r10d, BYTE PTR [rsi+20]
mov BYTE PTR [r9+20], r10b
movzx r10d, BYTE PTR [rsi+21]
mov BYTE PTR [r9+21], r10b
movzx r10d, BYTE PTR [rsi+22]
mov BYTE PTR [r9+22], r10b
movzx r10d, BYTE PTR [rsi+23]
mov BYTE PTR [r9+23], r10b
movzx r10d, BYTE PTR [rsi+24]
mov BYTE PTR [r9+24], r10b
movzx r10d, BYTE PTR [rsi+25]
mov BYTE PTR [r9+25], r10b
movzx r10d, BYTE PTR [rsi+26]
mov BYTE PTR [r9+26], r10b
movzx r10d, BYTE PTR [rsi+27]
mov BYTE PTR [r9+27], r10b
movzx r10d, BYTE PTR [rsi+28]
mov BYTE PTR [r9+28], r10b
movzx r10d, BYTE PTR [rsi+29]
mov BYTE PTR [r9+29], r10b
movzx r10d, BYTE PTR [rsi+30]
mov BYTE PTR [r9+30], r10b
movzx r10d, BYTE PTR [rsi+31]
mov BYTE PTR [r9+31], r10b
movzx r10d, BYTE PTR [rsi+32]
mov BYTE PTR [r9+32], r10b
movzx r10d, BYTE PTR [rsi+33]
mov BYTE PTR [r9+33], r10b
movzx r10d, BYTE PTR [rsi+34]
mov BYTE PTR [r9+34], r10b
movzx r10d, BYTE PTR [rsi+35]
mov BYTE PTR [r9+35], r10b
movzx r10d, BYTE PTR [rsi+36]
mov BYTE PTR [r9+36], r10b
movzx r10d, BYTE PTR [rsi+37]
mov BYTE PTR [r9+37], r10b
movzx r10d, BYTE PTR [rsi+38]
mov BYTE PTR [r9+38], r10b
movzx r10d, BYTE PTR [rsi+39]
mov BYTE PTR [r9+39], r10b
movzx r10d, BYTE PTR [rsi+40]
mov BYTE PTR [r9+40], r10b
movzx r10d, BYTE PTR [rsi+41]
mov BYTE PTR [r9+41], r10b
movzx r10d, BYTE PTR [rsi+42]
mov BYTE PTR [r9+42], r10b
movzx r10d, BYTE PTR [rsi+43]
mov BYTE PTR [r9+43], r10b
movzx r10d, BYTE PTR [rsi+44]
mov BYTE PTR [r9+44], r10b
movzx r10d, BYTE PTR [rsi+45]
mov BYTE PTR [r9+45], r10b
movzx r10d, BYTE PTR [rsi+46]
mov BYTE PTR [r9+46], r10b
movzx r10d, BYTE PTR [rsi+47]
mov BYTE PTR [r9+47], r10b
jmp 21f
20:
xor r10d, r10d
mov BYTE PTR [r9], r10b
mov BYTE PTR [r9+1], r10b
mov BYTE PTR [r9+2], r10b
mov BYTE PTR [r9+3], r10b
mov BYTE PTR [r9+4], r10b
mov BYTE PTR [r9+5], r10b
mov BYTE PTR [r9+6], r10b
mov BYTE PTR [r9+7], r10b
mov BYTE PTR [r9+8], r10b
mov BYTE PTR [r9+9], r10b
mov BYTE PTR [r9+10], r10b
mov BYTE PTR [r9+11], r10b
mov BYTE PTR [r9+12], r10b
mov BYTE PTR [r9+13], r10b
mov BYTE PTR [r9+14], r10b
mov BYTE PTR [r9+15], r10b
mov BYTE PTR [r9+16], r10b
mov BYTE PTR [r9+17], r10b
mov BYTE PTR [r9+18], r10b
mov BYTE PTR [r9+19], r10b
mov BYTE PTR [r9+20], r10b
mov BYTE PTR [r9+21], r10b
mov BYTE PTR [r9+22], r10b
mov BYTE PTR [r9+23], r10b
mov BYTE PTR [r9+24], r10b
mov BYTE PTR [r9+25], r10b
mov BYTE PTR [r9+26], r10b
mov BYTE PTR [r9+27], r10b
mov BYTE PTR [r9+28], r10b
mov BYTE PTR [r9+29], r10b
mov BYTE PTR [r9+30], r10b
mov BYTE PTR [r9+31], r10b
mov BYTE PTR [r9+32], r10b
mov BYTE PTR [r9+33], r10b
mov BYTE PTR [r9+34], r10b
mov BYTE PTR [r9+35], r10b
mov BYTE PTR [r9+36], r10b
mov BYTE PTR [r9+37], r10b
mov BYTE PTR [r9+38], r10b
mov BYTE PTR [r9+39], r10b
mov BYTE PTR [r9+40], r10b
mov BYTE PTR [r9+41], r10b
mov BYTE PTR [r9+42], r10b
mov BYTE PTR [r9+43], r10b
mov BYTE PTR [r9+44], r10b
mov BYTE PTR [r9+45], r10b
mov BYTE PTR [r9+46], r10b
mov BYTE PTR [r9+47], r10b
mov BYTE PTR [r9+48], r10b
mov BYTE PTR [r9+49], r10b
mov BYTE PTR [r9+50], r10b
mov BYTE PTR [r9+51], r10b
mov BYTE PTR [r9+52], r10b
mov BYTE PTR [r9+53], r10b
mov BYTE PTR [r9+54], r10b
mov BYTE PTR [r9+55], r10b
mov BYTE PTR [r9+56], r10b
mov BYTE PTR [r9+57], r10b
mov BYTE PTR [r9+58], r10b
mov BYTE PTR [r9+59], r10b
mov BYTE PTR [r9+60], r10b
mov BYTE PTR [r9+61], r10b
mov BYTE PTR [r9+62], r10b
mov BYTE PTR [r9+63], r10b
mov BYTE PTR [r9+64], r10b
mov BYTE PTR [r9+65], r10b
mov BYTE PTR [r9+66], r10b
mov BYTE PTR [r9+67], r10b
mov BYTE PTR [r9+68], r10b
mov BYTE PTR [r9+69], r10b
mov BYTE PTR [r9+70], r10b
mov BYTE PTR [r9+71], r10b
mov r11, r9
add r11, 48
sub r11, rdx
test rdx, rdx
je 22f
23:
movzx r10d, BYTE PTR [rsi]
mov BYTE PTR [r11], r10b
add rsi, 1
add r11, 1
sub rdx, 1
jne 23b
22:
21:
mov rsi, r9
mov rdx, rcx
mov rcx, r8
mov r8, rcx
mov r9, rdi
mov rcx, rdx
mov r10, rdx
add r10, 48
mov rdx, rdi
add rdx, 1
call vg_p384_setup
mov rax, QWORD PTR [r10+40]
bswap rax
mov QWORD PTR [rdi+1504], rax
mov rax, QWORD PTR [r10+32]
bswap rax
mov QWORD PTR [rdi+1512], rax
mov rax, QWORD PTR [r10+24]
bswap rax
mov QWORD PTR [rdi+1520], rax
mov rax, QWORD PTR [r10+16]
bswap rax
mov QWORD PTR [rdi+1528], rax
mov rax, QWORD PTR [r10+8]
bswap rax
mov QWORD PTR [rdi+1536], rax
mov rax, QWORD PTR [r10]
bswap rax
mov QWORD PTR [rdi+1544], rax
call vg_p384_peer
call vg_p384_check_point_adx
call vg_ecdsa_p384_verify_scalars_adx
mov rax, QWORD PTR [rdi+112]
mov QWORD PTR [rdi+880], rax
mov rax, QWORD PTR [rdi+120]
mov QWORD PTR [rdi+888], rax
mov rax, QWORD PTR [rdi+128]
mov QWORD PTR [rdi+896], rax
mov rax, QWORD PTR [rdi+136]
mov QWORD PTR [rdi+904], rax
mov rax, QWORD PTR [rdi+144]
mov QWORD PTR [rdi+912], rax
mov rax, QWORD PTR [rdi+152]
mov QWORD PTR [rdi+920], rax
mov rax, QWORD PTR [rdi+1840]
mov QWORD PTR [rdi+928], rax
mov rax, QWORD PTR [rdi+1848]
mov QWORD PTR [rdi+936], rax
mov rax, QWORD PTR [rdi+1856]
mov QWORD PTR [rdi+944], rax
mov rax, QWORD PTR [rdi+1864]
mov QWORD PTR [rdi+952], rax
mov rax, QWORD PTR [rdi+1872]
mov QWORD PTR [rdi+960], rax
mov rax, QWORD PTR [rdi+1880]
mov QWORD PTR [rdi+968], rax
movabs rax, 7986114184663260229
mov QWORD PTR [rdi+4048], rax
movabs rax, -8603390074742768039
mov QWORD PTR [rdi+1504], rax
movabs rax, 8257649165167855453
mov QWORD PTR [rdi+1512], rax
movabs rax, -7845375356762332948
mov QWORD PTR [rdi+1520], rax
movabs rax, 1742953473180835428
mov QWORD PTR [rdi+1528], rax
movabs rax, 7658576042069995000
mov QWORD PTR [rdi+1536], rax
movabs rax, -9017383750916067680
mov QWORD PTR [rdi+1544], rax
call vg_inv6
call vg_ecdsa_p384_verify_uv_adx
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
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r12, rsi
mov esi, 784
mov edx, 2128
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
call vg_p384_consts_avx2
mov r10, rdi
add r10, 3296
vpxor ymm0, ymm0, ymm0
vmovdqu YMMWORD PTR [rdi+2240], ymm0
vmovdqu YMMWORD PTR [rdi+2272], ymm0
vmovdqu YMMWORD PTR [rdi+2304], ymm0
vmovdqu YMMWORD PTR [rdi+2336], ymm0
vmovdqu YMMWORD PTR [rdi+2368], ymm0
vmovdqu YMMWORD PTR [rdi+2400], ymm0
vmovdqu YMMWORD PTR [rdi+2432], ymm0
vmovdqu YMMWORD PTR [rdi+2464], ymm0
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
vmovdqu ymm0, YMMWORD PTR [rdi+2240]
vmovdqu ymm1, YMMWORD PTR [rdi+2272]
vmovdqu ymm2, YMMWORD PTR [rdi+2304]
vmovdqu ymm3, YMMWORD PTR [rdi+2336]
vmovdqu ymm4, YMMWORD PTR [rdi+2368]
vmovdqu ymm5, YMMWORD PTR [rdi+2400]
vmovdqu ymm6, YMMWORD PTR [rdi+2432]
vmovdqu ymm7, YMMWORD PTR [rdi+2464]
call vg_p384_sqr4_avx2
vpxor ymm15, ymm15, ymm15
vmovdqu ymm9, YMMWORD PTR [rdi+2240]
vpermq ymm10, ymm0, 0
vpermq ymm11, ymm9, 255
vpsubq ymm10, ymm10, ymm11
vpaddq ymm11, ymm10, ymm10
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm0, 85
vmovdqa ymm8, ymm12
vpblendd ymm8, ymm8, ymm10, 48
vpblendd ymm12, ymm12, ymm9, 3
vpblendd ymm12, ymm12, ymm10, 48
vmovdqa ymm0, ymm12
vmovdqu YMMWORD PTR [rdi+3008], ymm10
vmovdqu YMMWORD PTR [rdi+992], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2272]
vpermq ymm10, ymm1, 0
vpermq ymm11, ymm9, 255
vpsubq ymm10, ymm10, ymm11
vpaddq ymm11, ymm10, ymm10
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm1, 85
vmovdqa ymm8, ymm12
vpblendd ymm8, ymm8, ymm10, 48
vpblendd ymm12, ymm12, ymm9, 3
vpblendd ymm12, ymm12, ymm10, 48
vmovdqa ymm1, ymm12
vmovdqu YMMWORD PTR [rdi+3040], ymm10
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2304]
vpermq ymm10, ymm2, 0
vpermq ymm11, ymm9, 255
vpsubq ymm10, ymm10, ymm11
vpaddq ymm11, ymm10, ymm10
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm2, 85
vmovdqa ymm8, ymm12
vpblendd ymm8, ymm8, ymm10, 48
vpblendd ymm12, ymm12, ymm9, 3
vpblendd ymm12, ymm12, ymm10, 48
vmovdqa ymm2, ymm12
vmovdqu YMMWORD PTR [rdi+3072], ymm10
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2336]
vpermq ymm10, ymm3, 0
vpermq ymm11, ymm9, 255
vpsubq ymm10, ymm10, ymm11
vpaddq ymm11, ymm10, ymm10
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm3, 85
vmovdqa ymm8, ymm12
vpblendd ymm8, ymm8, ymm10, 48
vpblendd ymm12, ymm12, ymm9, 3
vpblendd ymm12, ymm12, ymm10, 48
vmovdqa ymm3, ymm12
vmovdqu YMMWORD PTR [rdi+3104], ymm10
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2368]
vpermq ymm10, ymm4, 0
vpermq ymm11, ymm9, 255
vpsubq ymm10, ymm10, ymm11
vpaddq ymm11, ymm10, ymm10
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm4, 85
vmovdqa ymm8, ymm12
vpblendd ymm8, ymm8, ymm10, 48
vpblendd ymm12, ymm12, ymm9, 3
vpblendd ymm12, ymm12, ymm10, 48
vmovdqa ymm4, ymm12
vmovdqu YMMWORD PTR [rdi+3136], ymm10
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2400]
vpermq ymm10, ymm5, 0
vpermq ymm11, ymm9, 255
vpsubq ymm10, ymm10, ymm11
vpaddq ymm11, ymm10, ymm10
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm5, 85
vmovdqa ymm8, ymm12
vpblendd ymm8, ymm8, ymm10, 48
vpblendd ymm12, ymm12, ymm9, 3
vpblendd ymm12, ymm12, ymm10, 48
vmovdqa ymm5, ymm12
vmovdqu YMMWORD PTR [rdi+3168], ymm10
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2432]
vpermq ymm10, ymm6, 0
vpermq ymm11, ymm9, 255
vpsubq ymm10, ymm10, ymm11
vpaddq ymm11, ymm10, ymm10
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm6, 85
vmovdqa ymm8, ymm12
vpblendd ymm8, ymm8, ymm10, 48
vpblendd ymm12, ymm12, ymm9, 3
vpblendd ymm12, ymm12, ymm10, 48
vmovdqa ymm6, ymm12
vmovdqu YMMWORD PTR [rdi+3200], ymm10
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2464]
vpermq ymm10, ymm7, 0
vpermq ymm11, ymm9, 255
vpsubq ymm10, ymm10, ymm11
vpaddq ymm11, ymm10, ymm10
vpaddq ymm10, ymm10, ymm11
vpermq ymm12, ymm7, 85
vmovdqa ymm8, ymm12
vpblendd ymm8, ymm8, ymm10, 48
vpblendd ymm12, ymm12, ymm9, 3
vpblendd ymm12, ymm12, ymm10, 48
vmovdqa ymm7, ymm12
vmovdqu YMMWORD PTR [rdi+3232], ymm10
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vpermq ymm9, ymm0, 0
vpsllq ymm10, ymm9, 2
vpermq ymm11, ymm0, 170
vpsubq ymm11, ymm11, ymm10
vpsubq ymm11, ymm11, ymm10
vpsubq ymm12, ymm11, ymm10
vpermq ymm13, ymm0, 85
vmovdqa ymm8, ymm12
vmovdqu ymm14, YMMWORD PTR [rdi+3008]
vpblendd ymm12, ymm12, ymm14, 3
vmovdqa ymm0, ymm12
vpsllq ymm13, ymm13, 3
vpblendd ymm13, ymm13, ymm11, 12
vpblendd ymm13, ymm13, ymm8, 48
vmovdqu YMMWORD PTR [rdi+2496], ymm13
vmovdqu YMMWORD PTR [rdi+992], ymm8
vpermq ymm9, ymm1, 0
vpsllq ymm10, ymm9, 2
vpermq ymm11, ymm1, 170
vpsubq ymm11, ymm11, ymm10
vpsubq ymm11, ymm11, ymm10
vpsubq ymm12, ymm11, ymm10
vpermq ymm13, ymm1, 85
vmovdqa ymm8, ymm12
vmovdqu ymm14, YMMWORD PTR [rdi+3040]
vpblendd ymm12, ymm12, ymm14, 3
vmovdqa ymm1, ymm12
vpsllq ymm13, ymm13, 3
vpblendd ymm13, ymm13, ymm11, 12
vpblendd ymm13, ymm13, ymm8, 48
vmovdqu YMMWORD PTR [rdi+2528], ymm13
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vpermq ymm9, ymm2, 0
vpsllq ymm10, ymm9, 2
vpermq ymm11, ymm2, 170
vpsubq ymm11, ymm11, ymm10
vpsubq ymm11, ymm11, ymm10
vpsubq ymm12, ymm11, ymm10
vpermq ymm13, ymm2, 85
vmovdqa ymm8, ymm12
vmovdqu ymm14, YMMWORD PTR [rdi+3072]
vpblendd ymm12, ymm12, ymm14, 3
vmovdqa ymm2, ymm12
vpsllq ymm13, ymm13, 3
vpblendd ymm13, ymm13, ymm11, 12
vpblendd ymm13, ymm13, ymm8, 48
vmovdqu YMMWORD PTR [rdi+2560], ymm13
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vpermq ymm9, ymm3, 0
vpsllq ymm10, ymm9, 2
vpermq ymm11, ymm3, 170
vpsubq ymm11, ymm11, ymm10
vpsubq ymm11, ymm11, ymm10
vpsubq ymm12, ymm11, ymm10
vpermq ymm13, ymm3, 85
vmovdqa ymm8, ymm12
vmovdqu ymm14, YMMWORD PTR [rdi+3104]
vpblendd ymm12, ymm12, ymm14, 3
vmovdqa ymm3, ymm12
vpsllq ymm13, ymm13, 3
vpblendd ymm13, ymm13, ymm11, 12
vpblendd ymm13, ymm13, ymm8, 48
vmovdqu YMMWORD PTR [rdi+2592], ymm13
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vpermq ymm9, ymm4, 0
vpsllq ymm10, ymm9, 2
vpermq ymm11, ymm4, 170
vpsubq ymm11, ymm11, ymm10
vpsubq ymm11, ymm11, ymm10
vpsubq ymm12, ymm11, ymm10
vpermq ymm13, ymm4, 85
vmovdqa ymm8, ymm12
vmovdqu ymm14, YMMWORD PTR [rdi+3136]
vpblendd ymm12, ymm12, ymm14, 3
vmovdqa ymm4, ymm12
vpsllq ymm13, ymm13, 3
vpblendd ymm13, ymm13, ymm11, 12
vpblendd ymm13, ymm13, ymm8, 48
vmovdqu YMMWORD PTR [rdi+2624], ymm13
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vpermq ymm9, ymm5, 0
vpsllq ymm10, ymm9, 2
vpermq ymm11, ymm5, 170
vpsubq ymm11, ymm11, ymm10
vpsubq ymm11, ymm11, ymm10
vpsubq ymm12, ymm11, ymm10
vpermq ymm13, ymm5, 85
vmovdqa ymm8, ymm12
vmovdqu ymm14, YMMWORD PTR [rdi+3168]
vpblendd ymm12, ymm12, ymm14, 3
vmovdqa ymm5, ymm12
vpsllq ymm13, ymm13, 3
vpblendd ymm13, ymm13, ymm11, 12
vpblendd ymm13, ymm13, ymm8, 48
vmovdqu YMMWORD PTR [rdi+2656], ymm13
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vpermq ymm9, ymm6, 0
vpsllq ymm10, ymm9, 2
vpermq ymm11, ymm6, 170
vpsubq ymm11, ymm11, ymm10
vpsubq ymm11, ymm11, ymm10
vpsubq ymm12, ymm11, ymm10
vpermq ymm13, ymm6, 85
vmovdqa ymm8, ymm12
vmovdqu ymm14, YMMWORD PTR [rdi+3200]
vpblendd ymm12, ymm12, ymm14, 3
vmovdqa ymm6, ymm12
vpsllq ymm13, ymm13, 3
vpblendd ymm13, ymm13, ymm11, 12
vpblendd ymm13, ymm13, ymm8, 48
vmovdqu YMMWORD PTR [rdi+2688], ymm13
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vpermq ymm9, ymm7, 0
vpsllq ymm10, ymm9, 2
vpermq ymm11, ymm7, 170
vpsubq ymm11, ymm11, ymm10
vpsubq ymm11, ymm11, ymm10
vpsubq ymm12, ymm11, ymm10
vpermq ymm13, ymm7, 85
vmovdqa ymm8, ymm12
vmovdqu ymm14, YMMWORD PTR [rdi+3232]
vpblendd ymm12, ymm12, ymm14, 3
vmovdqa ymm7, ymm12
vpsllq ymm13, ymm13, 3
vpblendd ymm13, ymm13, ymm11, 12
vpblendd ymm13, ymm13, ymm8, 48
vmovdqu YMMWORD PTR [rdi+2720], ymm13
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vmovdqu ymm9, YMMWORD PTR [rdi+2496]
vpermq ymm10, ymm0, 0
vpermq ymm11, ymm9, 0
vpaddq ymm12, ymm10, ymm11
vpxor ymm8, ymm8, ymm8
vpsubq ymm12, ymm8, ymm12
vpsubq ymm8, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+2752], ymm12
vmovdqu ymm13, YMMWORD PTR [rdi+2240]
vpermq ymm13, ymm13, 85
vpaddq ymm13, ymm13, ymm13
vpermq ymm10, ymm0, 85
vpermq ymm11, ymm9, 170
vpblendd ymm9, ymm9, ymm8, 3
vpblendd ymm9, ymm9, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2496], ymm9
vmovdqa ymm0, ymm9
vpblendd ymm8, ymm8, ymm10, 60
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+992], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2528]
vpermq ymm10, ymm1, 0
vpermq ymm11, ymm9, 0
vpaddq ymm12, ymm10, ymm11
vpxor ymm8, ymm8, ymm8
vpsubq ymm12, ymm8, ymm12
vpsubq ymm8, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+2784], ymm12
vmovdqu ymm13, YMMWORD PTR [rdi+2272]
vpermq ymm13, ymm13, 85
vpaddq ymm13, ymm13, ymm13
vpermq ymm10, ymm1, 85
vpermq ymm11, ymm9, 170
vpblendd ymm9, ymm9, ymm8, 3
vpblendd ymm9, ymm9, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2528], ymm9
vmovdqa ymm1, ymm9
vpblendd ymm8, ymm8, ymm10, 60
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2560]
vpermq ymm10, ymm2, 0
vpermq ymm11, ymm9, 0
vpaddq ymm12, ymm10, ymm11
vpxor ymm8, ymm8, ymm8
vpsubq ymm12, ymm8, ymm12
vpsubq ymm8, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+2816], ymm12
vmovdqu ymm13, YMMWORD PTR [rdi+2304]
vpermq ymm13, ymm13, 85
vpaddq ymm13, ymm13, ymm13
vpermq ymm10, ymm2, 85
vpermq ymm11, ymm9, 170
vpblendd ymm9, ymm9, ymm8, 3
vpblendd ymm9, ymm9, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2560], ymm9
vmovdqa ymm2, ymm9
vpblendd ymm8, ymm8, ymm10, 60
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2592]
vpermq ymm10, ymm3, 0
vpermq ymm11, ymm9, 0
vpaddq ymm12, ymm10, ymm11
vpxor ymm8, ymm8, ymm8
vpsubq ymm12, ymm8, ymm12
vpsubq ymm8, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+2848], ymm12
vmovdqu ymm13, YMMWORD PTR [rdi+2336]
vpermq ymm13, ymm13, 85
vpaddq ymm13, ymm13, ymm13
vpermq ymm10, ymm3, 85
vpermq ymm11, ymm9, 170
vpblendd ymm9, ymm9, ymm8, 3
vpblendd ymm9, ymm9, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2592], ymm9
vmovdqa ymm3, ymm9
vpblendd ymm8, ymm8, ymm10, 60
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2624]
vpermq ymm10, ymm4, 0
vpermq ymm11, ymm9, 0
vpaddq ymm12, ymm10, ymm11
vpxor ymm8, ymm8, ymm8
vpsubq ymm12, ymm8, ymm12
vpsubq ymm8, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+2880], ymm12
vmovdqu ymm13, YMMWORD PTR [rdi+2368]
vpermq ymm13, ymm13, 85
vpaddq ymm13, ymm13, ymm13
vpermq ymm10, ymm4, 85
vpermq ymm11, ymm9, 170
vpblendd ymm9, ymm9, ymm8, 3
vpblendd ymm9, ymm9, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2624], ymm9
vmovdqa ymm4, ymm9
vpblendd ymm8, ymm8, ymm10, 60
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2656]
vpermq ymm10, ymm5, 0
vpermq ymm11, ymm9, 0
vpaddq ymm12, ymm10, ymm11
vpxor ymm8, ymm8, ymm8
vpsubq ymm12, ymm8, ymm12
vpsubq ymm8, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+2912], ymm12
vmovdqu ymm13, YMMWORD PTR [rdi+2400]
vpermq ymm13, ymm13, 85
vpaddq ymm13, ymm13, ymm13
vpermq ymm10, ymm5, 85
vpermq ymm11, ymm9, 170
vpblendd ymm9, ymm9, ymm8, 3
vpblendd ymm9, ymm9, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2656], ymm9
vmovdqa ymm5, ymm9
vpblendd ymm8, ymm8, ymm10, 60
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2688]
vpermq ymm10, ymm6, 0
vpermq ymm11, ymm9, 0
vpaddq ymm12, ymm10, ymm11
vpxor ymm8, ymm8, ymm8
vpsubq ymm12, ymm8, ymm12
vpsubq ymm8, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+2944], ymm12
vmovdqu ymm13, YMMWORD PTR [rdi+2432]
vpermq ymm13, ymm13, 85
vpaddq ymm13, ymm13, ymm13
vpermq ymm10, ymm6, 85
vpermq ymm11, ymm9, 170
vpblendd ymm9, ymm9, ymm8, 3
vpblendd ymm9, ymm9, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2688], ymm9
vmovdqa ymm6, ymm9
vpblendd ymm8, ymm8, ymm10, 60
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vmovdqu ymm9, YMMWORD PTR [rdi+2720]
vpermq ymm10, ymm7, 0
vpermq ymm11, ymm9, 0
vpaddq ymm12, ymm10, ymm11
vpxor ymm8, ymm8, ymm8
vpsubq ymm12, ymm8, ymm12
vpsubq ymm8, ymm12, ymm11
vmovdqu YMMWORD PTR [rdi+2976], ymm12
vmovdqu ymm13, YMMWORD PTR [rdi+2464]
vpermq ymm13, ymm13, 85
vpaddq ymm13, ymm13, ymm13
vpermq ymm10, ymm7, 85
vpermq ymm11, ymm9, 170
vpblendd ymm9, ymm9, ymm8, 3
vpblendd ymm9, ymm9, ymm13, 192
vmovdqu YMMWORD PTR [rdi+2720], ymm9
vmovdqa ymm7, ymm9
vpblendd ymm8, ymm8, ymm10, 60
vpblendd ymm8, ymm8, ymm11, 192
vmovdqu YMMWORD PTR [rdi+1216], ymm8
xor ebx, ebx
24:
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vpermq ymm9, ymm0, 85
vpermq ymm10, ymm0, 170
vpermq ymm11, ymm0, 0
vpsubq ymm11, ymm11, ymm9
vpsubq ymm11, ymm11, ymm9
vpaddq ymm11, ymm11, ymm10
vpsubq ymm8, ymm9, ymm11
vpblendd ymm0, ymm0, ymm8, 48
vmovdqu ymm12, YMMWORD PTR [rdi+2496]
vmovdqu YMMWORD PTR [rdi+2496], ymm0
vpermq ymm0, ymm12, 0
vmovdqu ymm13, YMMWORD PTR [rdi+2752]
vpblendd ymm0, ymm0, ymm13, 3
vpblendd ymm0, ymm0, ymm8, 48
vpblendd ymm8, ymm8, ymm10, 3
vpblendd ymm12, ymm12, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3008], ymm12
vmovdqu YMMWORD PTR [rdi+992], ymm8
vpermq ymm9, ymm1, 85
vpermq ymm10, ymm1, 170
vpermq ymm11, ymm1, 0
vpsubq ymm11, ymm11, ymm9
vpsubq ymm11, ymm11, ymm9
vpaddq ymm11, ymm11, ymm10
vpsubq ymm8, ymm9, ymm11
vpblendd ymm1, ymm1, ymm8, 48
vmovdqu ymm12, YMMWORD PTR [rdi+2528]
vmovdqu YMMWORD PTR [rdi+2528], ymm1
vpermq ymm1, ymm12, 0
vmovdqu ymm13, YMMWORD PTR [rdi+2784]
vpblendd ymm1, ymm1, ymm13, 3
vpblendd ymm1, ymm1, ymm8, 48
vpblendd ymm8, ymm8, ymm10, 3
vpblendd ymm12, ymm12, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3040], ymm12
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vpermq ymm9, ymm2, 85
vpermq ymm10, ymm2, 170
vpermq ymm11, ymm2, 0
vpsubq ymm11, ymm11, ymm9
vpsubq ymm11, ymm11, ymm9
vpaddq ymm11, ymm11, ymm10
vpsubq ymm8, ymm9, ymm11
vpblendd ymm2, ymm2, ymm8, 48
vmovdqu ymm12, YMMWORD PTR [rdi+2560]
vmovdqu YMMWORD PTR [rdi+2560], ymm2
vpermq ymm2, ymm12, 0
vmovdqu ymm13, YMMWORD PTR [rdi+2816]
vpblendd ymm2, ymm2, ymm13, 3
vpblendd ymm2, ymm2, ymm8, 48
vpblendd ymm8, ymm8, ymm10, 3
vpblendd ymm12, ymm12, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3072], ymm12
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vpermq ymm9, ymm3, 85
vpermq ymm10, ymm3, 170
vpermq ymm11, ymm3, 0
vpsubq ymm11, ymm11, ymm9
vpsubq ymm11, ymm11, ymm9
vpaddq ymm11, ymm11, ymm10
vpsubq ymm8, ymm9, ymm11
vpblendd ymm3, ymm3, ymm8, 48
vmovdqu ymm12, YMMWORD PTR [rdi+2592]
vmovdqu YMMWORD PTR [rdi+2592], ymm3
vpermq ymm3, ymm12, 0
vmovdqu ymm13, YMMWORD PTR [rdi+2848]
vpblendd ymm3, ymm3, ymm13, 3
vpblendd ymm3, ymm3, ymm8, 48
vpblendd ymm8, ymm8, ymm10, 3
vpblendd ymm12, ymm12, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3104], ymm12
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vpermq ymm9, ymm4, 85
vpermq ymm10, ymm4, 170
vpermq ymm11, ymm4, 0
vpsubq ymm11, ymm11, ymm9
vpsubq ymm11, ymm11, ymm9
vpaddq ymm11, ymm11, ymm10
vpsubq ymm8, ymm9, ymm11
vpblendd ymm4, ymm4, ymm8, 48
vmovdqu ymm12, YMMWORD PTR [rdi+2624]
vmovdqu YMMWORD PTR [rdi+2624], ymm4
vpermq ymm4, ymm12, 0
vmovdqu ymm13, YMMWORD PTR [rdi+2880]
vpblendd ymm4, ymm4, ymm13, 3
vpblendd ymm4, ymm4, ymm8, 48
vpblendd ymm8, ymm8, ymm10, 3
vpblendd ymm12, ymm12, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3136], ymm12
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vpermq ymm9, ymm5, 85
vpermq ymm10, ymm5, 170
vpermq ymm11, ymm5, 0
vpsubq ymm11, ymm11, ymm9
vpsubq ymm11, ymm11, ymm9
vpaddq ymm11, ymm11, ymm10
vpsubq ymm8, ymm9, ymm11
vpblendd ymm5, ymm5, ymm8, 48
vmovdqu ymm12, YMMWORD PTR [rdi+2656]
vmovdqu YMMWORD PTR [rdi+2656], ymm5
vpermq ymm5, ymm12, 0
vmovdqu ymm13, YMMWORD PTR [rdi+2912]
vpblendd ymm5, ymm5, ymm13, 3
vpblendd ymm5, ymm5, ymm8, 48
vpblendd ymm8, ymm8, ymm10, 3
vpblendd ymm12, ymm12, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3168], ymm12
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vpermq ymm9, ymm6, 85
vpermq ymm10, ymm6, 170
vpermq ymm11, ymm6, 0
vpsubq ymm11, ymm11, ymm9
vpsubq ymm11, ymm11, ymm9
vpaddq ymm11, ymm11, ymm10
vpsubq ymm8, ymm9, ymm11
vpblendd ymm6, ymm6, ymm8, 48
vmovdqu ymm12, YMMWORD PTR [rdi+2688]
vmovdqu YMMWORD PTR [rdi+2688], ymm6
vpermq ymm6, ymm12, 0
vmovdqu ymm13, YMMWORD PTR [rdi+2944]
vpblendd ymm6, ymm6, ymm13, 3
vpblendd ymm6, ymm6, ymm8, 48
vpblendd ymm8, ymm8, ymm10, 3
vpblendd ymm12, ymm12, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3200], ymm12
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vpermq ymm9, ymm7, 85
vpermq ymm10, ymm7, 170
vpermq ymm11, ymm7, 0
vpsubq ymm11, ymm11, ymm9
vpsubq ymm11, ymm11, ymm9
vpaddq ymm11, ymm11, ymm10
vpsubq ymm8, ymm9, ymm11
vpblendd ymm7, ymm7, ymm8, 48
vmovdqu ymm12, YMMWORD PTR [rdi+2720]
vmovdqu YMMWORD PTR [rdi+2720], ymm7
vpermq ymm7, ymm12, 0
vmovdqu ymm13, YMMWORD PTR [rdi+2976]
vpblendd ymm7, ymm7, ymm13, 3
vpblendd ymm7, ymm7, ymm8, 48
vpblendd ymm8, ymm8, ymm10, 3
vpblendd ymm12, ymm12, ymm11, 3
vmovdqu YMMWORD PTR [rdi+3232], ymm12
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vpermq ymm9, ymm0, 0
vpermq ymm10, ymm0, 85
vpermq ymm8, ymm0, 170
vpsubq ymm10, ymm10, ymm9
vpsubq ymm11, ymm9, ymm10
vmovdqu ymm12, YMMWORD PTR [rdi+3008]
vpblendd ymm12, ymm12, ymm10, 12
vmovdqu YMMWORD PTR [rdi+3008], ymm12
vmovdqu ymm0, YMMWORD PTR [rdi+2496]
vpblendd ymm0, ymm0, ymm11, 3
vmovdqu YMMWORD PTR [rdi+2496], ymm0
vpermq ymm12, ymm0, 170
vpblendd ymm8, ymm8, ymm11, 3
vpblendd ymm8, ymm8, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2752], ymm9
vmovdqu YMMWORD PTR [rdi+992], ymm8
vpermq ymm9, ymm1, 0
vpermq ymm10, ymm1, 85
vpermq ymm8, ymm1, 170
vpsubq ymm10, ymm10, ymm9
vpsubq ymm11, ymm9, ymm10
vmovdqu ymm12, YMMWORD PTR [rdi+3040]
vpblendd ymm12, ymm12, ymm10, 12
vmovdqu YMMWORD PTR [rdi+3040], ymm12
vmovdqu ymm1, YMMWORD PTR [rdi+2528]
vpblendd ymm1, ymm1, ymm11, 3
vmovdqu YMMWORD PTR [rdi+2528], ymm1
vpermq ymm12, ymm1, 170
vpblendd ymm8, ymm8, ymm11, 3
vpblendd ymm8, ymm8, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2784], ymm9
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vpermq ymm9, ymm2, 0
vpermq ymm10, ymm2, 85
vpermq ymm8, ymm2, 170
vpsubq ymm10, ymm10, ymm9
vpsubq ymm11, ymm9, ymm10
vmovdqu ymm12, YMMWORD PTR [rdi+3072]
vpblendd ymm12, ymm12, ymm10, 12
vmovdqu YMMWORD PTR [rdi+3072], ymm12
vmovdqu ymm2, YMMWORD PTR [rdi+2560]
vpblendd ymm2, ymm2, ymm11, 3
vmovdqu YMMWORD PTR [rdi+2560], ymm2
vpermq ymm12, ymm2, 170
vpblendd ymm8, ymm8, ymm11, 3
vpblendd ymm8, ymm8, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2816], ymm9
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vpermq ymm9, ymm3, 0
vpermq ymm10, ymm3, 85
vpermq ymm8, ymm3, 170
vpsubq ymm10, ymm10, ymm9
vpsubq ymm11, ymm9, ymm10
vmovdqu ymm12, YMMWORD PTR [rdi+3104]
vpblendd ymm12, ymm12, ymm10, 12
vmovdqu YMMWORD PTR [rdi+3104], ymm12
vmovdqu ymm3, YMMWORD PTR [rdi+2592]
vpblendd ymm3, ymm3, ymm11, 3
vmovdqu YMMWORD PTR [rdi+2592], ymm3
vpermq ymm12, ymm3, 170
vpblendd ymm8, ymm8, ymm11, 3
vpblendd ymm8, ymm8, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2848], ymm9
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vpermq ymm9, ymm4, 0
vpermq ymm10, ymm4, 85
vpermq ymm8, ymm4, 170
vpsubq ymm10, ymm10, ymm9
vpsubq ymm11, ymm9, ymm10
vmovdqu ymm12, YMMWORD PTR [rdi+3136]
vpblendd ymm12, ymm12, ymm10, 12
vmovdqu YMMWORD PTR [rdi+3136], ymm12
vmovdqu ymm4, YMMWORD PTR [rdi+2624]
vpblendd ymm4, ymm4, ymm11, 3
vmovdqu YMMWORD PTR [rdi+2624], ymm4
vpermq ymm12, ymm4, 170
vpblendd ymm8, ymm8, ymm11, 3
vpblendd ymm8, ymm8, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2880], ymm9
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vpermq ymm9, ymm5, 0
vpermq ymm10, ymm5, 85
vpermq ymm8, ymm5, 170
vpsubq ymm10, ymm10, ymm9
vpsubq ymm11, ymm9, ymm10
vmovdqu ymm12, YMMWORD PTR [rdi+3168]
vpblendd ymm12, ymm12, ymm10, 12
vmovdqu YMMWORD PTR [rdi+3168], ymm12
vmovdqu ymm5, YMMWORD PTR [rdi+2656]
vpblendd ymm5, ymm5, ymm11, 3
vmovdqu YMMWORD PTR [rdi+2656], ymm5
vpermq ymm12, ymm5, 170
vpblendd ymm8, ymm8, ymm11, 3
vpblendd ymm8, ymm8, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2912], ymm9
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vpermq ymm9, ymm6, 0
vpermq ymm10, ymm6, 85
vpermq ymm8, ymm6, 170
vpsubq ymm10, ymm10, ymm9
vpsubq ymm11, ymm9, ymm10
vmovdqu ymm12, YMMWORD PTR [rdi+3200]
vpblendd ymm12, ymm12, ymm10, 12
vmovdqu YMMWORD PTR [rdi+3200], ymm12
vmovdqu ymm6, YMMWORD PTR [rdi+2688]
vpblendd ymm6, ymm6, ymm11, 3
vmovdqu YMMWORD PTR [rdi+2688], ymm6
vpermq ymm12, ymm6, 170
vpblendd ymm8, ymm8, ymm11, 3
vpblendd ymm8, ymm8, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2944], ymm9
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vpermq ymm9, ymm7, 0
vpermq ymm10, ymm7, 85
vpermq ymm8, ymm7, 170
vpsubq ymm10, ymm10, ymm9
vpsubq ymm11, ymm9, ymm10
vmovdqu ymm12, YMMWORD PTR [rdi+3232]
vpblendd ymm12, ymm12, ymm10, 12
vmovdqu YMMWORD PTR [rdi+3232], ymm12
vmovdqu ymm7, YMMWORD PTR [rdi+2720]
vpblendd ymm7, ymm7, ymm11, 3
vmovdqu YMMWORD PTR [rdi+2720], ymm7
vpermq ymm12, ymm7, 170
vpblendd ymm8, ymm8, ymm11, 3
vpblendd ymm8, ymm8, ymm12, 192
vmovdqu YMMWORD PTR [rdi+2976], ymm9
vmovdqu YMMWORD PTR [rdi+1216], ymm8
mov rdx, rbx
shl rdx, 8
add rdx, rdi
add rdx, 4096
vmovdqu ymm15, YMMWORD PTR [rdi+3008]
vmovdqu YMMWORD PTR [rdx], ymm15
vmovdqu ymm15, YMMWORD PTR [rdi+3040]
vmovdqu YMMWORD PTR [rdx+32], ymm15
vmovdqu ymm15, YMMWORD PTR [rdi+3072]
vmovdqu YMMWORD PTR [rdx+64], ymm15
vmovdqu ymm15, YMMWORD PTR [rdi+3104]
vmovdqu YMMWORD PTR [rdx+96], ymm15
vmovdqu ymm15, YMMWORD PTR [rdi+3136]
vmovdqu YMMWORD PTR [rdx+128], ymm15
vmovdqu ymm15, YMMWORD PTR [rdi+3168]
vmovdqu YMMWORD PTR [rdx+160], ymm15
vmovdqu ymm15, YMMWORD PTR [rdi+3200]
vmovdqu YMMWORD PTR [rdx+192], ymm15
vmovdqu ymm15, YMMWORD PTR [rdi+3232]
vmovdqu YMMWORD PTR [rdx+224], ymm15
add rbx, 1
cmp rbx, 7
jne 24b
vmovdqu ymm0, YMMWORD PTR [rdi+2496]
vpermq ymm0, ymm0, 255
vmovdqu ymm1, YMMWORD PTR [rdi+2528]
vpermq ymm1, ymm1, 255
vmovdqu ymm2, YMMWORD PTR [rdi+2560]
vpermq ymm2, ymm2, 255
vmovdqu ymm3, YMMWORD PTR [rdi+2592]
vpermq ymm3, ymm3, 255
vmovdqu ymm4, YMMWORD PTR [rdi+2624]
vpermq ymm4, ymm4, 255
vmovdqu ymm5, YMMWORD PTR [rdi+2656]
vpermq ymm5, ymm5, 255
vmovdqu ymm6, YMMWORD PTR [rdi+2688]
vpermq ymm6, ymm6, 255
vmovdqu ymm7, YMMWORD PTR [rdi+2720]
vpermq ymm7, ymm7, 255
vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
vpsrlq ymm8, ymm7, 48
vpsllq ymm9, ymm8, 32
vpaddq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm8
vpaddq ymm2, ymm2, ymm9
vmovdqu ymm15, YMMWORD PTR [r10]
vpand ymm7, ymm7, ymm15
vpsrlq ymm10, ymm6, 48
vpaddq ymm7, ymm7, ymm10
vpand ymm6, ymm6, ymm15
vpsrlq ymm10, ymm5, 48
vpaddq ymm6, ymm6, ymm10
vpand ymm5, ymm5, ymm15
vpsrlq ymm10, ymm4, 48
vpaddq ymm5, ymm5, ymm10
vpand ymm4, ymm4, ymm15
vpsrlq ymm10, ymm3, 48
vpaddq ymm4, ymm4, ymm10
vpand ymm3, ymm3, ymm15
vpsrlq ymm10, ymm2, 48
vpaddq ymm3, ymm3, ymm10
vpand ymm2, ymm2, ymm15
vpsrlq ymm10, ymm1, 48
vpaddq ymm2, ymm2, ymm10
vpand ymm1, ymm1, ymm15
vpsrlq ymm10, ymm0, 48
vpaddq ymm1, ymm1, ymm10
vpand ymm0, ymm0, ymm15
vmovdqu YMMWORD PTR [rdi+3008], ymm0
vmovdqu YMMWORD PTR [rdi+3040], ymm1
vmovdqu YMMWORD PTR [rdi+3072], ymm2
vmovdqu YMMWORD PTR [rdi+3104], ymm3
vmovdqu YMMWORD PTR [rdi+3136], ymm4
vmovdqu YMMWORD PTR [rdi+3168], ymm5
vmovdqu YMMWORD PTR [rdi+3200], ymm6
vmovdqu YMMWORD PTR [rdi+3232], ymm7
vzeroupper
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
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], rax
mov QWORD PTR [rdi+848], r9
mov QWORD PTR [rdi+856], r10
mov QWORD PTR [rdi+864], rdx
mov QWORD PTR [rdi+872], r11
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], r9
mov QWORD PTR [rdi+848], r10
mov QWORD PTR [rdi+856], r11
mov QWORD PTR [rdi+864], r12
mov QWORD PTR [rdi+872], r13
mov rax, QWORD PTR [rdi+3568]
mov QWORD PTR [rdi+3008], rax
mov rax, QWORD PTR [rdi+3576]
mov QWORD PTR [rdi+3016], rax
mov rax, QWORD PTR [rdi+3584]
mov QWORD PTR [rdi+3024], rax
mov rax, QWORD PTR [rdi+3592]
mov QWORD PTR [rdi+3032], rax
mov rax, QWORD PTR [rdi+3600]
mov QWORD PTR [rdi+3040], rax
mov rax, QWORD PTR [rdi+3608]
mov QWORD PTR [rdi+3048], rax
mov rax, QWORD PTR [rdi+3616]
mov QWORD PTR [rdi+3056], rax
mov rax, QWORD PTR [rdi+3624]
mov QWORD PTR [rdi+3064], rax
mov rax, QWORD PTR [rdi+3632]
mov QWORD PTR [rdi+3072], rax
mov rax, QWORD PTR [rdi+3640]
mov QWORD PTR [rdi+3080], rax
mov rax, QWORD PTR [rdi+3648]
mov QWORD PTR [rdi+3088], rax
mov rax, QWORD PTR [rdi+3656]
mov QWORD PTR [rdi+3096], rax
mov rax, QWORD PTR [rdi+3664]
mov QWORD PTR [rdi+3104], rax
mov rax, QWORD PTR [rdi+3672]
mov QWORD PTR [rdi+3112], rax
mov rax, QWORD PTR [rdi+3680]
mov QWORD PTR [rdi+3120], rax
mov rax, QWORD PTR [rdi+3688]
mov QWORD PTR [rdi+3128], rax
mov rax, QWORD PTR [rdi+3696]
mov QWORD PTR [rdi+3136], rax
mov rax, QWORD PTR [rdi+3704]
mov QWORD PTR [rdi+3144], rax
mov rax, QWORD PTR [rdi+3712]
mov QWORD PTR [rdi+3152], rax
mov rax, QWORD PTR [rdi+3720]
mov QWORD PTR [rdi+3160], rax
mov rax, QWORD PTR [rdi+3728]
mov QWORD PTR [rdi+3168], rax
mov rax, QWORD PTR [rdi+3736]
mov QWORD PTR [rdi+3176], rax
mov rax, QWORD PTR [rdi+3744]
mov QWORD PTR [rdi+3184], rax
mov rax, QWORD PTR [rdi+3752]
mov QWORD PTR [rdi+3192], rax
mov rax, QWORD PTR [rdi+3760]
mov QWORD PTR [rdi+3200], rax
mov rax, QWORD PTR [rdi+3768]
mov QWORD PTR [rdi+3208], rax
mov rax, QWORD PTR [rdi+3776]
mov QWORD PTR [rdi+3216], rax
mov rax, QWORD PTR [rdi+3784]
mov QWORD PTR [rdi+3224], rax
mov rax, QWORD PTR [rdi+3792]
mov QWORD PTR [rdi+3232], rax
mov rax, QWORD PTR [rdi+3800]
mov QWORD PTR [rdi+3240], rax
mov rax, QWORD PTR [rdi+3808]
mov QWORD PTR [rdi+3248], rax
mov rax, QWORD PTR [rdi+3816]
mov QWORD PTR [rdi+3256], rax
mov rax, QWORD PTR [rdi+3824]
mov QWORD PTR [rdi+3264], rax
mov rax, QWORD PTR [rdi+3832]
mov QWORD PTR [rdi+3272], rax
mov rax, QWORD PTR [rdi+3840]
mov QWORD PTR [rdi+3280], rax
mov rax, QWORD PTR [rdi+1504]
mov QWORD PTR [rdi+3288], rax
mov rax, QWORD PTR [rdi+1512]
mov QWORD PTR [rdi+3296], rax
mov rax, QWORD PTR [rdi+1520]
mov QWORD PTR [rdi+3304], rax
mov rax, QWORD PTR [rdi+1528]
mov QWORD PTR [rdi+3312], rax
mov rax, QWORD PTR [rdi+1536]
mov QWORD PTR [rdi+3320], rax
mov rax, QWORD PTR [rdi+1544]
mov QWORD PTR [rdi+3328], rax
mov rax, QWORD PTR [rdi+64]
mov QWORD PTR [rdi+880], rax
mov rax, QWORD PTR [rdi+72]
mov QWORD PTR [rdi+888], rax
mov rax, QWORD PTR [rdi+80]
mov QWORD PTR [rdi+896], rax
mov rax, QWORD PTR [rdi+88]
mov QWORD PTR [rdi+904], rax
mov rax, QWORD PTR [rdi+96]
mov QWORD PTR [rdi+912], rax
mov rax, QWORD PTR [rdi+104]
mov QWORD PTR [rdi+920], rax
mov rax, QWORD PTR [rdi+832]
mov QWORD PTR [rdi+928], rax
mov rax, QWORD PTR [rdi+840]
mov QWORD PTR [rdi+936], rax
mov rax, QWORD PTR [rdi+848]
mov QWORD PTR [rdi+944], rax
mov rax, QWORD PTR [rdi+856]
mov QWORD PTR [rdi+952], rax
mov rax, QWORD PTR [rdi+864]
mov QWORD PTR [rdi+960], rax
mov rax, QWORD PTR [rdi+872]
mov QWORD PTR [rdi+968], rax
movabs rax, 4294967297
mov QWORD PTR [rdi+4048], rax
xor eax, eax
mov QWORD PTR [rdi+1504], rax
movabs rax, -17592186042368
mov QWORD PTR [rdi+1512], rax
movabs rax, 17592186046463
mov QWORD PTR [rdi+1520], rax
movabs rax, -17592186044416
mov QWORD PTR [rdi+1528], rax
movabs rax, 17592186046463
mov QWORD PTR [rdi+1536], rax
mov eax, 2048
mov QWORD PTR [rdi+1544], rax
call vg_inv6
mov rax, QWORD PTR [rdi+1456]
mov QWORD PTR [rdi+7936], rax
mov rax, QWORD PTR [rdi+1464]
mov QWORD PTR [rdi+7944], rax
mov rax, QWORD PTR [rdi+1472]
mov QWORD PTR [rdi+7952], rax
mov rax, QWORD PTR [rdi+1480]
mov QWORD PTR [rdi+7960], rax
mov rax, QWORD PTR [rdi+1488]
mov QWORD PTR [rdi+7968], rax
mov rax, QWORD PTR [rdi+1496]
mov QWORD PTR [rdi+7976], rax
mov rax, QWORD PTR [rdi+3288]
mov QWORD PTR [rdi+1504], rax
mov rax, QWORD PTR [rdi+3296]
mov QWORD PTR [rdi+1512], rax
mov rax, QWORD PTR [rdi+3304]
mov QWORD PTR [rdi+1520], rax
mov rax, QWORD PTR [rdi+3312]
mov QWORD PTR [rdi+1528], rax
mov rax, QWORD PTR [rdi+3320]
mov QWORD PTR [rdi+1536], rax
mov rax, QWORD PTR [rdi+3328]
mov QWORD PTR [rdi+1544], rax
mov rax, QWORD PTR [rdi+3008]
mov QWORD PTR [rdi+3568], rax
mov rax, QWORD PTR [rdi+3016]
mov QWORD PTR [rdi+3576], rax
mov rax, QWORD PTR [rdi+3024]
mov QWORD PTR [rdi+3584], rax
mov rax, QWORD PTR [rdi+3032]
mov QWORD PTR [rdi+3592], rax
mov rax, QWORD PTR [rdi+3040]
mov QWORD PTR [rdi+3600], rax
mov rax, QWORD PTR [rdi+3048]
mov QWORD PTR [rdi+3608], rax
mov rax, QWORD PTR [rdi+3056]
mov QWORD PTR [rdi+3616], rax
mov rax, QWORD PTR [rdi+3064]
mov QWORD PTR [rdi+3624], rax
mov rax, QWORD PTR [rdi+3072]
mov QWORD PTR [rdi+3632], rax
mov rax, QWORD PTR [rdi+3080]
mov QWORD PTR [rdi+3640], rax
mov rax, QWORD PTR [rdi+3088]
mov QWORD PTR [rdi+3648], rax
mov rax, QWORD PTR [rdi+3096]
mov QWORD PTR [rdi+3656], rax
mov rax, QWORD PTR [rdi+3104]
mov QWORD PTR [rdi+3664], rax
mov rax, QWORD PTR [rdi+3112]
mov QWORD PTR [rdi+3672], rax
mov rax, QWORD PTR [rdi+3120]
mov QWORD PTR [rdi+3680], rax
mov rax, QWORD PTR [rdi+3128]
mov QWORD PTR [rdi+3688], rax
mov rax, QWORD PTR [rdi+3136]
mov QWORD PTR [rdi+3696], rax
mov rax, QWORD PTR [rdi+3144]
mov QWORD PTR [rdi+3704], rax
mov rax, QWORD PTR [rdi+3152]
mov QWORD PTR [rdi+3712], rax
mov rax, QWORD PTR [rdi+3160]
mov QWORD PTR [rdi+3720], rax
mov rax, QWORD PTR [rdi+3168]
mov QWORD PTR [rdi+3728], rax
mov rax, QWORD PTR [rdi+3176]
mov QWORD PTR [rdi+3736], rax
mov rax, QWORD PTR [rdi+3184]
mov QWORD PTR [rdi+3744], rax
mov rax, QWORD PTR [rdi+3192]
mov QWORD PTR [rdi+3752], rax
mov rax, QWORD PTR [rdi+3200]
mov QWORD PTR [rdi+3760], rax
mov rax, QWORD PTR [rdi+3208]
mov QWORD PTR [rdi+3768], rax
mov rax, QWORD PTR [rdi+3216]
mov QWORD PTR [rdi+3776], rax
mov rax, QWORD PTR [rdi+3224]
mov QWORD PTR [rdi+3784], rax
mov rax, QWORD PTR [rdi+3232]
mov QWORD PTR [rdi+3792], rax
mov rax, QWORD PTR [rdi+3240]
mov QWORD PTR [rdi+3800], rax
mov rax, QWORD PTR [rdi+3248]
mov QWORD PTR [rdi+3808], rax
mov rax, QWORD PTR [rdi+3256]
mov QWORD PTR [rdi+3816], rax
mov rax, QWORD PTR [rdi+3264]
mov QWORD PTR [rdi+3824], rax
mov rax, QWORD PTR [rdi+3272]
mov QWORD PTR [rdi+3832], rax
mov rax, QWORD PTR [rdi+3280]
mov QWORD PTR [rdi+3840], rax
movabs rax, -133143986170
mov QWORD PTR [rdi+928], rax
movabs rax, -85899345960
mov QWORD PTR [rdi+936], rax
movabs rax, -17179869187
mov QWORD PTR [rdi+944], rax
movabs rax, -12884901894
mov QWORD PTR [rdi+952], rax
movabs rax, 51539607554
mov QWORD PTR [rdi+960], rax
movabs rax, 85899345940
mov QWORD PTR [rdi+968], rax
mov r12, rsi
mov esi, 7936
mov edx, 7936
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
call vg_p384_consts_avx2
mov r9, -1
shr r9, 16
mov rax, QWORD PTR [rdi+7936]
mov rcx, QWORD PTR [rdi+7944]
mov rdx, QWORD PTR [rdi+7952]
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
mov rax, QWORD PTR [rdi+7960]
mov rcx, QWORD PTR [rdi+7968]
mov rdx, QWORD PTR [rdi+7976]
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
mov ebx, 7
25:
sub rbx, 1
mov r10, rdi
add r10, 3296
mov rdx, rbx
shl rdx, 8
add rdx, rdi
add rdx, 4096
vmovdqu ymm15, YMMWORD PTR [rdx]
vmovdqu YMMWORD PTR [rdi+3008], ymm15
vmovdqu ymm15, YMMWORD PTR [rdx+32]
vmovdqu YMMWORD PTR [rdi+3040], ymm15
vmovdqu ymm15, YMMWORD PTR [rdx+64]
vmovdqu YMMWORD PTR [rdi+3072], ymm15
vmovdqu ymm15, YMMWORD PTR [rdx+96]
vmovdqu YMMWORD PTR [rdi+3104], ymm15
vmovdqu ymm15, YMMWORD PTR [rdx+128]
vmovdqu YMMWORD PTR [rdi+3136], ymm15
vmovdqu ymm15, YMMWORD PTR [rdx+160]
vmovdqu YMMWORD PTR [rdi+3168], ymm15
vmovdqu ymm15, YMMWORD PTR [rdx+192]
vmovdqu YMMWORD PTR [rdi+3200], ymm15
vmovdqu ymm15, YMMWORD PTR [rdx+224]
vmovdqu YMMWORD PTR [rdi+3232], ymm15
vpxor ymm15, ymm15, ymm15
vmovdqu ymm0, YMMWORD PTR [rdi+2240]
vpermq ymm0, ymm0, 0
vmovdqu ymm8, YMMWORD PTR [rdi+3008]
vpblendd ymm8, ymm8, ymm0, 3
vmovdqu YMMWORD PTR [rdi+992], ymm8
vmovdqu ymm1, YMMWORD PTR [rdi+2272]
vpermq ymm1, ymm1, 0
vmovdqu ymm8, YMMWORD PTR [rdi+3040]
vpblendd ymm8, ymm8, ymm1, 3
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vmovdqu ymm2, YMMWORD PTR [rdi+2304]
vpermq ymm2, ymm2, 0
vmovdqu ymm8, YMMWORD PTR [rdi+3072]
vpblendd ymm8, ymm8, ymm2, 3
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vmovdqu ymm3, YMMWORD PTR [rdi+2336]
vpermq ymm3, ymm3, 0
vmovdqu ymm8, YMMWORD PTR [rdi+3104]
vpblendd ymm8, ymm8, ymm3, 3
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vmovdqu ymm4, YMMWORD PTR [rdi+2368]
vpermq ymm4, ymm4, 0
vmovdqu ymm8, YMMWORD PTR [rdi+3136]
vpblendd ymm8, ymm8, ymm4, 3
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vmovdqu ymm5, YMMWORD PTR [rdi+2400]
vpermq ymm5, ymm5, 0
vmovdqu ymm8, YMMWORD PTR [rdi+3168]
vpblendd ymm8, ymm8, ymm5, 3
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vmovdqu ymm6, YMMWORD PTR [rdi+2432]
vpermq ymm6, ymm6, 0
vmovdqu ymm8, YMMWORD PTR [rdi+3200]
vpblendd ymm8, ymm8, ymm6, 3
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vmovdqu ymm7, YMMWORD PTR [rdi+2464]
vpermq ymm7, ymm7, 0
vmovdqu ymm8, YMMWORD PTR [rdi+3232]
vpblendd ymm8, ymm8, ymm7, 3
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpxor ymm15, ymm15, ymm15
vpermq ymm9, ymm0, 170
vmovdqu YMMWORD PTR [rdi+2240], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+3008]
vpermq ymm8, ymm0, 0
vpblendd ymm0, ymm0, ymm10, 3
vmovdqu YMMWORD PTR [rdi+992], ymm8
vpermq ymm9, ymm1, 170
vmovdqu YMMWORD PTR [rdi+2272], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+3040]
vpermq ymm8, ymm1, 0
vpblendd ymm1, ymm1, ymm10, 3
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vpermq ymm9, ymm2, 170
vmovdqu YMMWORD PTR [rdi+2304], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+3072]
vpermq ymm8, ymm2, 0
vpblendd ymm2, ymm2, ymm10, 3
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vpermq ymm9, ymm3, 170
vmovdqu YMMWORD PTR [rdi+2336], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+3104]
vpermq ymm8, ymm3, 0
vpblendd ymm3, ymm3, ymm10, 3
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vpermq ymm9, ymm4, 170
vmovdqu YMMWORD PTR [rdi+2368], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+3136]
vpermq ymm8, ymm4, 0
vpblendd ymm4, ymm4, ymm10, 3
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vpermq ymm9, ymm5, 170
vmovdqu YMMWORD PTR [rdi+2400], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+3168]
vpermq ymm8, ymm5, 0
vpblendd ymm5, ymm5, ymm10, 3
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vpermq ymm9, ymm6, 170
vmovdqu YMMWORD PTR [rdi+2432], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+3200]
vpermq ymm8, ymm6, 0
vpblendd ymm6, ymm6, ymm10, 3
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vpermq ymm9, ymm7, 170
vmovdqu YMMWORD PTR [rdi+2464], ymm9
vmovdqu ymm10, YMMWORD PTR [rdi+3232]
vpermq ymm8, ymm7, 0
vpblendd ymm7, ymm7, ymm10, 3
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
vpsrlq ymm8, ymm7, 48
vpsllq ymm9, ymm8, 32
vpaddq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm8
vpaddq ymm2, ymm2, ymm9
vmovdqu ymm15, YMMWORD PTR [r10]
vpand ymm7, ymm7, ymm15
vpsrlq ymm10, ymm6, 48
vpaddq ymm7, ymm7, ymm10
vpand ymm6, ymm6, ymm15
vpsrlq ymm10, ymm5, 48
vpaddq ymm6, ymm6, ymm10
vpand ymm5, ymm5, ymm15
vpsrlq ymm10, ymm4, 48
vpaddq ymm5, ymm5, ymm10
vpand ymm4, ymm4, ymm15
vpsrlq ymm10, ymm3, 48
vpaddq ymm4, ymm4, ymm10
vpand ymm3, ymm3, ymm15
vpsrlq ymm10, ymm2, 48
vpaddq ymm3, ymm3, ymm10
vpand ymm2, ymm2, ymm15
vpsrlq ymm10, ymm1, 48
vpaddq ymm2, ymm2, ymm10
vpand ymm1, ymm1, ymm15
vpsrlq ymm10, ymm0, 48
vpaddq ymm1, ymm1, ymm10
vpand ymm0, ymm0, ymm15
vmovdqu YMMWORD PTR [rdi+3008], ymm0
vmovdqu YMMWORD PTR [rdi+3040], ymm1
vmovdqu YMMWORD PTR [rdi+3072], ymm2
vmovdqu YMMWORD PTR [rdi+3104], ymm3
vmovdqu YMMWORD PTR [rdi+3136], ymm4
vmovdqu YMMWORD PTR [rdi+3168], ymm5
vmovdqu YMMWORD PTR [rdi+3200], ymm6
vmovdqu YMMWORD PTR [rdi+3232], ymm7
vzeroupper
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
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], rax
mov QWORD PTR [rdi+896], r9
mov QWORD PTR [rdi+904], r10
mov QWORD PTR [rdi+912], rdx
mov QWORD PTR [rdi+920], r11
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
add r8, QWORD PTR [rdi+880]
adc r9, QWORD PTR [rdi+888]
adc r10, QWORD PTR [rdi+896]
adc r11, QWORD PTR [rdi+904]
adc r12, QWORD PTR [rdi+912]
adc r13, QWORD PTR [rdi+920]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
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
mov QWORD PTR [rdi+928], r8
mov QWORD PTR [rdi+936], rax
mov QWORD PTR [rdi+944], r9
mov QWORD PTR [rdi+952], r10
mov QWORD PTR [rdi+960], rdx
mov QWORD PTR [rdi+968], r11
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
add r8, QWORD PTR [rdi+928]
adc r9, QWORD PTR [rdi+936]
adc r10, QWORD PTR [rdi+944]
adc r11, QWORD PTR [rdi+952]
adc r12, QWORD PTR [rdi+960]
adc r13, QWORD PTR [rdi+968]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+928], r8
mov QWORD PTR [rdi+936], r9
mov QWORD PTR [rdi+944], r10
mov QWORD PTR [rdi+952], r11
mov QWORD PTR [rdi+960], r12
mov QWORD PTR [rdi+968], r13
mov rdx, rbx
shl rdx, 8
mov rax, rbx
shl rax, 4
sub rdx, rax
add rdx, rdi
add rdx, 4336
mov rax, QWORD PTR [rdi+880]
mov QWORD PTR [rdx], rax
mov rax, QWORD PTR [rdi+888]
mov QWORD PTR [rdx+8], rax
mov rax, QWORD PTR [rdi+896]
mov QWORD PTR [rdx+16], rax
mov rax, QWORD PTR [rdi+904]
mov QWORD PTR [rdx+24], rax
mov rax, QWORD PTR [rdi+912]
mov QWORD PTR [rdx+32], rax
mov rax, QWORD PTR [rdi+920]
mov QWORD PTR [rdx+40], rax
mov rax, QWORD PTR [rdi+928]
mov QWORD PTR [rdx+48], rax
mov rax, QWORD PTR [rdi+936]
mov QWORD PTR [rdx+56], rax
mov rax, QWORD PTR [rdi+944]
mov QWORD PTR [rdx+64], rax
mov rax, QWORD PTR [rdi+952]
mov QWORD PTR [rdx+72], rax
mov rax, QWORD PTR [rdi+960]
mov QWORD PTR [rdx+80], rax
mov rax, QWORD PTR [rdi+968]
mov QWORD PTR [rdx+88], rax
test rbx, rbx
jne 25b
mov rax, QWORD PTR [rdi+736]
mov QWORD PTR [rdi+4096], rax
mov rax, QWORD PTR [rdi+744]
mov QWORD PTR [rdi+4104], rax
mov rax, QWORD PTR [rdi+752]
mov QWORD PTR [rdi+4112], rax
mov rax, QWORD PTR [rdi+760]
mov QWORD PTR [rdi+4120], rax
mov rax, QWORD PTR [rdi+768]
mov QWORD PTR [rdi+4128], rax
mov rax, QWORD PTR [rdi+776]
mov QWORD PTR [rdi+4136], rax
mov rax, QWORD PTR [rdi+784]
mov QWORD PTR [rdi+4144], rax
mov rax, QWORD PTR [rdi+792]
mov QWORD PTR [rdi+4152], rax
mov rax, QWORD PTR [rdi+800]
mov QWORD PTR [rdi+4160], rax
mov rax, QWORD PTR [rdi+808]
mov QWORD PTR [rdi+4168], rax
mov rax, QWORD PTR [rdi+816]
mov QWORD PTR [rdi+4176], rax
mov rax, QWORD PTR [rdi+824]
mov QWORD PTR [rdi+4184], rax
mov r8, QWORD PTR [rdi+1696]
mov r9, QWORD PTR [rdi+1704]
mov r10, QWORD PTR [rdi+1712]
mov r11, QWORD PTR [rdi+1720]
mov r12, QWORD PTR [rdi+1728]
mov r13, QWORD PTR [rdi+1736]
xor r14d, r14d
xor ebx, ebx
xor eax, eax
mov QWORD PTR [rdi+6400], rax
mov QWORD PTR [rdi+6408], rax
mov QWORD PTR [rdi+6416], rax
mov QWORD PTR [rdi+6424], rax
mov QWORD PTR [rdi+6432], rax
mov QWORD PTR [rdi+6440], rax
mov QWORD PTR [rdi+6448], rax
mov QWORD PTR [rdi+6456], rax
mov QWORD PTR [rdi+6464], rax
mov QWORD PTR [rdi+6472], rax
mov QWORD PTR [rdi+6480], rax
mov QWORD PTR [rdi+6488], rax
mov QWORD PTR [rdi+6496], rax
mov QWORD PTR [rdi+6504], rax
mov QWORD PTR [rdi+6512], rax
mov QWORD PTR [rdi+6520], rax
mov QWORD PTR [rdi+6528], rax
mov QWORD PTR [rdi+6536], rax
mov QWORD PTR [rdi+6544], rax
mov QWORD PTR [rdi+6552], rax
mov QWORD PTR [rdi+6560], rax
mov QWORD PTR [rdi+6568], rax
mov QWORD PTR [rdi+6576], rax
mov QWORD PTR [rdi+6584], rax
mov QWORD PTR [rdi+6592], rax
mov QWORD PTR [rdi+6600], rax
mov QWORD PTR [rdi+6608], rax
mov QWORD PTR [rdi+6616], rax
mov QWORD PTR [rdi+6624], rax
mov QWORD PTR [rdi+6632], rax
mov QWORD PTR [rdi+6640], rax
mov QWORD PTR [rdi+6648], rax
mov QWORD PTR [rdi+6656], rax
mov QWORD PTR [rdi+6664], rax
mov QWORD PTR [rdi+6672], rax
mov QWORD PTR [rdi+6680], rax
mov QWORD PTR [rdi+6688], rax
mov QWORD PTR [rdi+6696], rax
mov QWORD PTR [rdi+6704], rax
mov QWORD PTR [rdi+6712], rax
mov QWORD PTR [rdi+6720], rax
mov QWORD PTR [rdi+6728], rax
mov QWORD PTR [rdi+6736], rax
mov QWORD PTR [rdi+6744], rax
mov QWORD PTR [rdi+6752], rax
mov QWORD PTR [rdi+6760], rax
mov QWORD PTR [rdi+6768], rax
mov QWORD PTR [rdi+6776], rax
mov QWORD PTR [rdi+6784], rax
mov QWORD PTR [rdi+6792], rax
mov QWORD PTR [rdi+6800], rax
mov QWORD PTR [rdi+6808], rax
mov QWORD PTR [rdi+6816], rax
mov QWORD PTR [rdi+6824], rax
mov QWORD PTR [rdi+6832], rax
mov QWORD PTR [rdi+6840], rax
mov QWORD PTR [rdi+6848], rax
mov QWORD PTR [rdi+6856], rax
mov QWORD PTR [rdi+6864], rax
mov QWORD PTR [rdi+6872], rax
mov QWORD PTR [rdi+6880], rax
mov QWORD PTR [rdi+6888], rax
mov QWORD PTR [rdi+6896], rax
mov QWORD PTR [rdi+6904], rax
mov QWORD PTR [rdi+6912], rax
mov QWORD PTR [rdi+6920], rax
mov QWORD PTR [rdi+6928], rax
mov QWORD PTR [rdi+6936], rax
mov QWORD PTR [rdi+6944], rax
mov QWORD PTR [rdi+6952], rax
mov QWORD PTR [rdi+6960], rax
mov QWORD PTR [rdi+6968], rax
mov QWORD PTR [rdi+6976], rax
mov QWORD PTR [rdi+6984], rax
mov QWORD PTR [rdi+6992], rax
mov QWORD PTR [rdi+7000], rax
mov QWORD PTR [rdi+7008], rax
mov QWORD PTR [rdi+7016], rax
mov QWORD PTR [rdi+7024], rax
mov QWORD PTR [rdi+7032], rax
mov QWORD PTR [rdi+7040], rax
mov QWORD PTR [rdi+7048], rax
mov QWORD PTR [rdi+7056], rax
mov QWORD PTR [rdi+7064], rax
mov QWORD PTR [rdi+7072], rax
mov QWORD PTR [rdi+7080], rax
mov QWORD PTR [rdi+7088], rax
mov QWORD PTR [rdi+7096], rax
mov QWORD PTR [rdi+7104], rax
mov QWORD PTR [rdi+7112], rax
mov QWORD PTR [rdi+7120], rax
mov QWORD PTR [rdi+7128], rax
mov QWORD PTR [rdi+7136], rax
mov QWORD PTR [rdi+7144], rax
mov QWORD PTR [rdi+7152], rax
mov QWORD PTR [rdi+7160], rax
mov QWORD PTR [rdi+7168], rax
26:
mov rcx, r8
and rcx, 1
test rcx, rcx
je 27f
mov rcx, r8
and rcx, 511
cmp rcx, 256
jb 29f
sub rcx, 512
29:
mov rax, rcx
shr rax, 63
xor edx, edx
sub rdx, rax
sub r8, rcx
sbb r9, rdx
sbb r10, rdx
sbb r11, rdx
sbb r12, rdx
sbb r13, rdx
sbb r14, rdx
mov WORD PTR [rdi+rbx*2+6400], cx
shr r8, 9
mov rax, r9
shl rax, 55
or r8, rax
shr r9, 9
mov rax, r10
shl rax, 55
or r9, rax
shr r10, 9
mov rax, r11
shl rax, 55
or r10, rax
shr r11, 9
mov rax, r12
shl rax, 55
or r11, rax
shr r12, 9
mov rax, r13
shl rax, 55
or r12, rax
shr r13, 9
mov rax, r14
shl rax, 55
or r13, rax
shr r14, 9
add rbx, 9
jmp 28f
27:
shr r8, 1
mov rax, r9
shl rax, 63
or r8, rax
shr r9, 1
mov rax, r10
shl rax, 63
or r9, rax
shr r10, 1
mov rax, r11
shl rax, 63
or r10, rax
shr r11, 1
mov rax, r12
shl rax, 63
or r11, rax
shr r12, 1
mov rax, r13
shl rax, 63
or r12, rax
shr r13, 1
mov rax, r14
shl rax, 63
or r13, rax
shr r14, 1
add rbx, 1
28:
cmp rbx, 385
jb 26b
mov r8, QWORD PTR [rdi+1744]
mov r9, QWORD PTR [rdi+1752]
mov r10, QWORD PTR [rdi+1760]
mov r11, QWORD PTR [rdi+1768]
mov r12, QWORD PTR [rdi+1776]
mov r13, QWORD PTR [rdi+1784]
xor r14d, r14d
xor ebx, ebx
xor eax, eax
mov QWORD PTR [rdi+3568], rax
mov QWORD PTR [rdi+3576], rax
mov QWORD PTR [rdi+3584], rax
mov QWORD PTR [rdi+3592], rax
mov QWORD PTR [rdi+3600], rax
mov QWORD PTR [rdi+3608], rax
mov QWORD PTR [rdi+3616], rax
mov QWORD PTR [rdi+3624], rax
mov QWORD PTR [rdi+3632], rax
mov QWORD PTR [rdi+3640], rax
mov QWORD PTR [rdi+3648], rax
mov QWORD PTR [rdi+3656], rax
mov QWORD PTR [rdi+3664], rax
mov QWORD PTR [rdi+3672], rax
mov QWORD PTR [rdi+3680], rax
mov QWORD PTR [rdi+3688], rax
mov QWORD PTR [rdi+3696], rax
mov QWORD PTR [rdi+3704], rax
mov QWORD PTR [rdi+3712], rax
mov QWORD PTR [rdi+3720], rax
mov QWORD PTR [rdi+3728], rax
mov QWORD PTR [rdi+3736], rax
mov QWORD PTR [rdi+3744], rax
mov QWORD PTR [rdi+3752], rax
mov QWORD PTR [rdi+3760], rax
mov QWORD PTR [rdi+3768], rax
mov QWORD PTR [rdi+3776], rax
mov QWORD PTR [rdi+3784], rax
mov QWORD PTR [rdi+3792], rax
mov QWORD PTR [rdi+3800], rax
mov QWORD PTR [rdi+3808], rax
mov QWORD PTR [rdi+3816], rax
mov QWORD PTR [rdi+3824], rax
mov QWORD PTR [rdi+3832], rax
mov QWORD PTR [rdi+3840], rax
mov QWORD PTR [rdi+3848], rax
mov QWORD PTR [rdi+3856], rax
mov QWORD PTR [rdi+3864], rax
mov QWORD PTR [rdi+3872], rax
mov QWORD PTR [rdi+3880], rax
mov QWORD PTR [rdi+3888], rax
mov QWORD PTR [rdi+3896], rax
mov QWORD PTR [rdi+3904], rax
mov QWORD PTR [rdi+3912], rax
mov QWORD PTR [rdi+3920], rax
mov QWORD PTR [rdi+3928], rax
mov QWORD PTR [rdi+3936], rax
mov QWORD PTR [rdi+3944], rax
mov QWORD PTR [rdi+3952], rax
210:
mov rcx, r8
and rcx, 1
test rcx, rcx
je 211f
mov rcx, r8
and rcx, 31
cmp rcx, 16
jb 213f
sub rcx, 32
213:
mov rax, rcx
shr rax, 63
xor edx, edx
sub rdx, rax
sub r8, rcx
sbb r9, rdx
sbb r10, rdx
sbb r11, rdx
sbb r12, rdx
sbb r13, rdx
sbb r14, rdx
mov BYTE PTR [rdi+rbx*1+3568], cl
shr r8, 5
mov rax, r9
shl rax, 59
or r8, rax
shr r9, 5
mov rax, r10
shl rax, 59
or r9, rax
shr r10, 5
mov rax, r11
shl rax, 59
or r10, rax
shr r11, 5
mov rax, r12
shl rax, 59
or r11, rax
shr r12, 5
mov rax, r13
shl rax, 59
or r12, rax
shr r13, 5
mov rax, r14
shl rax, 59
or r13, rax
shr r14, 5
add rbx, 5
jmp 212f
211:
shr r8, 1
mov rax, r9
shl rax, 63
or r8, rax
shr r9, 1
mov rax, r10
shl rax, 63
or r9, rax
shr r10, 1
mov rax, r11
shl rax, 63
or r10, rax
shr r11, 1
mov rax, r12
shl rax, 63
or r11, rax
shr r12, 1
mov rax, r13
shl rax, 63
or r12, rax
shr r13, 1
mov rax, r14
shl rax, 63
or r13, rax
shr r14, 1
add rbx, 1
212:
cmp rbx, 385
jb 210b
movabs rax, 281341832724486
mov QWORD PTR [rdi+6016], rax
movabs rax, 281474974154751
mov QWORD PTR [rdi+6024], rax
movabs rax, 281466386776043
mov QWORD PTR [rdi+6032], rax
movabs rax, 281474976448511
mov QWORD PTR [rdi+6040], rax
movabs rax, 281462091808762
mov QWORD PTR [rdi+6048], rax
mov eax, 196607
mov QWORD PTR [rdi+6056], rax
movabs rax, 85899345932
mov QWORD PTR [rdi+6064], rax
mov eax, 1310720
mov QWORD PTR [rdi+6072], rax
mov r10, rdi
add r10, 3296
vpxor ymm0, ymm0, ymm0
vmovdqu YMMWORD PTR [rdi+2496], ymm0
vmovdqu YMMWORD PTR [rdi+2528], ymm0
vmovdqu YMMWORD PTR [rdi+2560], ymm0
vmovdqu YMMWORD PTR [rdi+2592], ymm0
vmovdqu YMMWORD PTR [rdi+2624], ymm0
vmovdqu YMMWORD PTR [rdi+2656], ymm0
vmovdqu YMMWORD PTR [rdi+2688], ymm0
vmovdqu YMMWORD PTR [rdi+2720], ymm0
vmovdqu YMMWORD PTR [rdi+2752], ymm0
vmovdqu YMMWORD PTR [rdi+2784], ymm0
vmovdqu YMMWORD PTR [rdi+2816], ymm0
vmovdqu YMMWORD PTR [rdi+2848], ymm0
vmovdqu YMMWORD PTR [rdi+2880], ymm0
vmovdqu YMMWORD PTR [rdi+2912], ymm0
vmovdqu YMMWORD PTR [rdi+2944], ymm0
vmovdqu YMMWORD PTR [rdi+2976], ymm0
vmovdqu ymm0, YMMWORD PTR [rdi+2752]
vpermq ymm0, ymm0, 212
vmovdqu ymm1, YMMWORD PTR [rdi+2784]
vpermq ymm1, ymm1, 212
vmovdqu ymm2, YMMWORD PTR [rdi+2816]
vpermq ymm2, ymm2, 212
vmovdqu ymm3, YMMWORD PTR [rdi+2848]
vpermq ymm3, ymm3, 212
vmovdqu ymm4, YMMWORD PTR [rdi+2880]
vpermq ymm4, ymm4, 212
vmovdqu ymm5, YMMWORD PTR [rdi+2912]
vpermq ymm5, ymm5, 212
vmovdqu ymm6, YMMWORD PTR [rdi+2944]
vpermq ymm6, ymm6, 212
vmovdqu ymm7, YMMWORD PTR [rdi+2976]
vpermq ymm7, ymm7, 212
xor r15d, r15d
mov ebx, 385
214:
sub rbx, 1
call vg_p384_sqr4_avx2
vpxor ymm15, ymm15, ymm15
vpermq ymm8, ymm0, 85
vmovdqu ymm9, YMMWORD PTR [rdi+2496]
vmovdqu YMMWORD PTR [rdi+3008], ymm0
vpblendd ymm8, ymm15, ymm8, 192
vpblendd ymm9, ymm15, ymm9, 240
vpsubq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vmovdqu YMMWORD PTR [rdi+2496], ymm0
vpermq ymm8, ymm1, 85
vmovdqu ymm9, YMMWORD PTR [rdi+2528]
vmovdqu YMMWORD PTR [rdi+3040], ymm1
vpblendd ymm8, ymm15, ymm8, 192
vpblendd ymm9, ymm15, ymm9, 240
vpsubq ymm1, ymm1, ymm8
vpsubq ymm1, ymm1, ymm9
vmovdqu YMMWORD PTR [rdi+2528], ymm1
vpermq ymm8, ymm2, 85
vmovdqu ymm9, YMMWORD PTR [rdi+2560]
vmovdqu YMMWORD PTR [rdi+3072], ymm2
vpblendd ymm8, ymm15, ymm8, 192
vpblendd ymm9, ymm15, ymm9, 240
vpsubq ymm2, ymm2, ymm8
vpsubq ymm2, ymm2, ymm9
vmovdqu YMMWORD PTR [rdi+2560], ymm2
vpermq ymm8, ymm3, 85
vmovdqu ymm9, YMMWORD PTR [rdi+2592]
vmovdqu YMMWORD PTR [rdi+3104], ymm3
vpblendd ymm8, ymm15, ymm8, 192
vpblendd ymm9, ymm15, ymm9, 240
vpsubq ymm3, ymm3, ymm8
vpsubq ymm3, ymm3, ymm9
vmovdqu YMMWORD PTR [rdi+2592], ymm3
vpermq ymm8, ymm4, 85
vmovdqu ymm9, YMMWORD PTR [rdi+2624]
vmovdqu YMMWORD PTR [rdi+3136], ymm4
vpblendd ymm8, ymm15, ymm8, 192
vpblendd ymm9, ymm15, ymm9, 240
vpsubq ymm4, ymm4, ymm8
vpsubq ymm4, ymm4, ymm9
vmovdqu YMMWORD PTR [rdi+2624], ymm4
vpermq ymm8, ymm5, 85
vmovdqu ymm9, YMMWORD PTR [rdi+2656]
vmovdqu YMMWORD PTR [rdi+3168], ymm5
vpblendd ymm8, ymm15, ymm8, 192
vpblendd ymm9, ymm15, ymm9, 240
vpsubq ymm5, ymm5, ymm8
vpsubq ymm5, ymm5, ymm9
vmovdqu YMMWORD PTR [rdi+2656], ymm5
vpermq ymm8, ymm6, 85
vmovdqu ymm9, YMMWORD PTR [rdi+2688]
vmovdqu YMMWORD PTR [rdi+3200], ymm6
vpblendd ymm8, ymm15, ymm8, 192
vpblendd ymm9, ymm15, ymm9, 240
vpsubq ymm6, ymm6, ymm8
vpsubq ymm6, ymm6, ymm9
vmovdqu YMMWORD PTR [rdi+2688], ymm6
vpermq ymm8, ymm7, 85
vmovdqu ymm9, YMMWORD PTR [rdi+2720]
vmovdqu YMMWORD PTR [rdi+3232], ymm7
vpblendd ymm8, ymm15, ymm8, 192
vpblendd ymm9, ymm15, ymm9, 240
vpsubq ymm7, ymm7, ymm8
vpsubq ymm7, ymm7, ymm9
vmovdqu YMMWORD PTR [rdi+2720], ymm7
call vg_p384_sqr4_avx2
vpxor ymm15, ymm15, ymm15
vmovdqu ymm14, YMMWORD PTR [rdi+2752]
vpermq ymm10, ymm0, 85
vmovdqu ymm11, YMMWORD PTR [rdi+3008]
vpsubq ymm8, ymm0, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu ymm12, YMMWORD PTR [rdi+2496]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpblendd ymm12, ymm15, ymm12, 192
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu YMMWORD PTR [rdi+3008], ymm13
vpblendd ymm9, ymm15, ymm9, 15
vpsubq ymm8, ymm8, ymm11
vpblendd ymm14, ymm15, ymm14, 3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpblendd ymm8, ymm8, ymm0, 192
vmovdqa ymm0, ymm8
vmovdqu YMMWORD PTR [rdi+2496], ymm8
vmovdqu ymm14, YMMWORD PTR [rdi+2784]
vpermq ymm10, ymm1, 85
vmovdqu ymm11, YMMWORD PTR [rdi+3040]
vpsubq ymm8, ymm1, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu ymm12, YMMWORD PTR [rdi+2528]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpblendd ymm12, ymm15, ymm12, 192
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu YMMWORD PTR [rdi+3040], ymm13
vpblendd ymm9, ymm15, ymm9, 15
vpsubq ymm8, ymm8, ymm11
vpblendd ymm14, ymm15, ymm14, 3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpblendd ymm8, ymm8, ymm1, 192
vmovdqa ymm1, ymm8
vmovdqu YMMWORD PTR [rdi+2528], ymm8
vmovdqu ymm14, YMMWORD PTR [rdi+2816]
vpermq ymm10, ymm2, 85
vmovdqu ymm11, YMMWORD PTR [rdi+3072]
vpsubq ymm8, ymm2, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu ymm12, YMMWORD PTR [rdi+2560]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpblendd ymm12, ymm15, ymm12, 192
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu YMMWORD PTR [rdi+3072], ymm13
vpblendd ymm9, ymm15, ymm9, 15
vpsubq ymm8, ymm8, ymm11
vpblendd ymm14, ymm15, ymm14, 3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpblendd ymm8, ymm8, ymm2, 192
vmovdqa ymm2, ymm8
vmovdqu YMMWORD PTR [rdi+2560], ymm8
vmovdqu ymm14, YMMWORD PTR [rdi+2848]
vpermq ymm10, ymm3, 85
vmovdqu ymm11, YMMWORD PTR [rdi+3104]
vpsubq ymm8, ymm3, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu ymm12, YMMWORD PTR [rdi+2592]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpblendd ymm12, ymm15, ymm12, 192
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu YMMWORD PTR [rdi+3104], ymm13
vpblendd ymm9, ymm15, ymm9, 15
vpsubq ymm8, ymm8, ymm11
vpblendd ymm14, ymm15, ymm14, 3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpblendd ymm8, ymm8, ymm3, 192
vmovdqa ymm3, ymm8
vmovdqu YMMWORD PTR [rdi+2592], ymm8
vmovdqu ymm14, YMMWORD PTR [rdi+2880]
vpermq ymm10, ymm4, 85
vmovdqu ymm11, YMMWORD PTR [rdi+3136]
vpsubq ymm8, ymm4, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu ymm12, YMMWORD PTR [rdi+2624]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpblendd ymm12, ymm15, ymm12, 192
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu YMMWORD PTR [rdi+3136], ymm13
vpblendd ymm9, ymm15, ymm9, 15
vpsubq ymm8, ymm8, ymm11
vpblendd ymm14, ymm15, ymm14, 3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpblendd ymm8, ymm8, ymm4, 192
vmovdqa ymm4, ymm8
vmovdqu YMMWORD PTR [rdi+2624], ymm8
vmovdqu ymm14, YMMWORD PTR [rdi+2912]
vpermq ymm10, ymm5, 85
vmovdqu ymm11, YMMWORD PTR [rdi+3168]
vpsubq ymm8, ymm5, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu ymm12, YMMWORD PTR [rdi+2656]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpblendd ymm12, ymm15, ymm12, 192
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu YMMWORD PTR [rdi+3168], ymm13
vpblendd ymm9, ymm15, ymm9, 15
vpsubq ymm8, ymm8, ymm11
vpblendd ymm14, ymm15, ymm14, 3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpblendd ymm8, ymm8, ymm5, 192
vmovdqa ymm5, ymm8
vmovdqu YMMWORD PTR [rdi+2656], ymm8
vmovdqu ymm14, YMMWORD PTR [rdi+2944]
vpermq ymm10, ymm6, 85
vmovdqu ymm11, YMMWORD PTR [rdi+3200]
vpsubq ymm8, ymm6, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu ymm12, YMMWORD PTR [rdi+2688]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpblendd ymm12, ymm15, ymm12, 192
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu YMMWORD PTR [rdi+3200], ymm13
vpblendd ymm9, ymm15, ymm9, 15
vpsubq ymm8, ymm8, ymm11
vpblendd ymm14, ymm15, ymm14, 3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpblendd ymm8, ymm8, ymm6, 192
vmovdqa ymm6, ymm8
vmovdqu YMMWORD PTR [rdi+2688], ymm8
vmovdqu ymm14, YMMWORD PTR [rdi+2976]
vpermq ymm10, ymm7, 85
vmovdqu ymm11, YMMWORD PTR [rdi+3232]
vpsubq ymm8, ymm7, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu ymm12, YMMWORD PTR [rdi+2720]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpblendd ymm12, ymm15, ymm12, 192
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu YMMWORD PTR [rdi+3232], ymm13
vpblendd ymm9, ymm15, ymm9, 15
vpsubq ymm8, ymm8, ymm11
vpblendd ymm14, ymm15, ymm14, 3
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpblendd ymm8, ymm8, ymm7, 192
vmovdqa ymm7, ymm8
vmovdqu YMMWORD PTR [rdi+2720], ymm8
call vg_p384_sqr4_avx2
vpxor ymm15, ymm15, ymm15
vpermq ymm8, ymm0, 2
vpermq ymm9, ymm0, 87
vmovdqu ymm10, YMMWORD PTR [rdi+3008]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpblendd ymm11, ymm11, ymm10, 3
vpblendd ymm0, ymm0, ymm11, 207
vmovdqu YMMWORD PTR [rdi+2752], ymm0
vmovdqa ymm0, ymm11
vpermq ymm8, ymm1, 2
vpermq ymm9, ymm1, 87
vmovdqu ymm10, YMMWORD PTR [rdi+3040]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpblendd ymm11, ymm11, ymm10, 3
vpblendd ymm1, ymm1, ymm11, 207
vmovdqu YMMWORD PTR [rdi+2784], ymm1
vmovdqa ymm1, ymm11
vpermq ymm8, ymm2, 2
vpermq ymm9, ymm2, 87
vmovdqu ymm10, YMMWORD PTR [rdi+3072]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpblendd ymm11, ymm11, ymm10, 3
vpblendd ymm2, ymm2, ymm11, 207
vmovdqu YMMWORD PTR [rdi+2816], ymm2
vmovdqa ymm2, ymm11
vpermq ymm8, ymm3, 2
vpermq ymm9, ymm3, 87
vmovdqu ymm10, YMMWORD PTR [rdi+3104]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpblendd ymm11, ymm11, ymm10, 3
vpblendd ymm3, ymm3, ymm11, 207
vmovdqu YMMWORD PTR [rdi+2848], ymm3
vmovdqa ymm3, ymm11
vpermq ymm8, ymm4, 2
vpermq ymm9, ymm4, 87
vmovdqu ymm10, YMMWORD PTR [rdi+3136]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpblendd ymm11, ymm11, ymm10, 3
vpblendd ymm4, ymm4, ymm11, 207
vmovdqu YMMWORD PTR [rdi+2880], ymm4
vmovdqa ymm4, ymm11
vpermq ymm8, ymm5, 2
vpermq ymm9, ymm5, 87
vmovdqu ymm10, YMMWORD PTR [rdi+3168]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpblendd ymm11, ymm11, ymm10, 3
vpblendd ymm5, ymm5, ymm11, 207
vmovdqu YMMWORD PTR [rdi+2912], ymm5
vmovdqa ymm5, ymm11
vpermq ymm8, ymm6, 2
vpermq ymm9, ymm6, 87
vmovdqu ymm10, YMMWORD PTR [rdi+3200]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpblendd ymm11, ymm11, ymm10, 3
vpblendd ymm6, ymm6, ymm11, 207
vmovdqu YMMWORD PTR [rdi+2944], ymm6
vmovdqa ymm6, ymm11
vpermq ymm8, ymm7, 2
vpermq ymm9, ymm7, 87
vmovdqu ymm10, YMMWORD PTR [rdi+3232]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpblendd ymm11, ymm11, ymm10, 3
vpblendd ymm7, ymm7, ymm11, 207
vmovdqu YMMWORD PTR [rdi+2976], ymm7
vmovdqa ymm7, ymm11
movzx r8d, BYTE PTR [rdi+rbx*1+3568]
test r8, r8
je 215f
mov rax, r8
shr rax, 7
xor r9d, r9d
sub r9, rax
xor r8, r9
sub r8, r9
and r8, 255
mov rdx, r8
sub rdx, 1
shl rdx, 3
mov rcx, rdx
shl rdx, 4
sub rdx, rcx
add rdx, rdi
add rdx, 4096
vmovq xmm10, r9
vpermq ymm10, ymm10, 81
vpxor ymm11, ymm11, ymm11
vmovdqu ymm9, YMMWORD PTR [r10]
vpblendd ymm9, ymm9, ymm11, 240
vmovdqu ymm0, YMMWORD PTR [rdx]
vmovdqu ymm8, YMMWORD PTR [rdx+24]
vpermq ymm8, ymm8, 252
vpblendd ymm0, ymm0, ymm8, 252
vpand ymm0, ymm0, ymm9
vpxor ymm0, ymm0, ymm10
vpsubq ymm0, ymm0, ymm10
vmovdqu ymm1, YMMWORD PTR [rdx+6]
vmovdqu ymm8, YMMWORD PTR [rdx+30]
vpermq ymm8, ymm8, 252
vpblendd ymm1, ymm1, ymm8, 252
vpand ymm1, ymm1, ymm9
vpxor ymm1, ymm1, ymm10
vpsubq ymm1, ymm1, ymm10
vmovdqu ymm2, YMMWORD PTR [rdx+12]
vmovdqu ymm8, YMMWORD PTR [rdx+36]
vpermq ymm8, ymm8, 252
vpblendd ymm2, ymm2, ymm8, 252
vpand ymm2, ymm2, ymm9
vpxor ymm2, ymm2, ymm10
vpsubq ymm2, ymm2, ymm10
vmovdqu ymm3, YMMWORD PTR [rdx+18]
vmovdqu ymm8, YMMWORD PTR [rdx+42]
vpermq ymm8, ymm8, 252
vpblendd ymm3, ymm3, ymm8, 252
vpand ymm3, ymm3, ymm9
vpxor ymm3, ymm3, ymm10
vpsubq ymm3, ymm3, ymm10
vmovdqu ymm4, YMMWORD PTR [rdx+24]
vmovdqu ymm8, YMMWORD PTR [rdx+48]
vpermq ymm8, ymm8, 252
vpblendd ymm4, ymm4, ymm8, 252
vpand ymm4, ymm4, ymm9
vpxor ymm4, ymm4, ymm10
vpsubq ymm4, ymm4, ymm10
vmovdqu ymm5, YMMWORD PTR [rdx+30]
vmovdqu ymm8, YMMWORD PTR [rdx+54]
vpermq ymm8, ymm8, 252
vpblendd ymm5, ymm5, ymm8, 252
vpand ymm5, ymm5, ymm9
vpxor ymm5, ymm5, ymm10
vpsubq ymm5, ymm5, ymm10
vmovdqu ymm6, YMMWORD PTR [rdx+36]
vmovdqu ymm8, YMMWORD PTR [rdx+60]
vpermq ymm8, ymm8, 252
vpblendd ymm6, ymm6, ymm8, 252
vpand ymm6, ymm6, ymm9
vpxor ymm6, ymm6, ymm10
vpsubq ymm6, ymm6, ymm10
vmovdqu ymm7, YMMWORD PTR [rdx+40]
vmovdqu ymm8, YMMWORD PTR [rdx+64]
vpsrlq ymm7, ymm7, 16
vpsrlq ymm8, ymm8, 16
vpermq ymm8, ymm8, 252
vpblendd ymm7, ymm7, ymm8, 252
vpand ymm7, ymm7, ymm9
vpxor ymm7, ymm7, ymm10
vpsubq ymm7, ymm7, ymm10
vmovdqu YMMWORD PTR [rdi+2240], ymm0
vmovdqu YMMWORD PTR [rdi+2272], ymm1
vmovdqu YMMWORD PTR [rdi+2304], ymm2
vmovdqu YMMWORD PTR [rdi+2336], ymm3
vmovdqu YMMWORD PTR [rdi+2368], ymm4
vmovdqu YMMWORD PTR [rdi+2400], ymm5
vmovdqu YMMWORD PTR [rdi+2432], ymm6
vmovdqu YMMWORD PTR [rdi+2464], ymm7
call vg_p384_add_avx2
215:
movzx r8d, WORD PTR [rdi+rbx*2+6400]
test r8, r8
je 216f
mov rax, r8
shr rax, 15
xor r9d, r9d
sub r9, rax
xor r8, r9
sub r8, r9
and r8, 65535
mov rax, r8
sub rax, 1
mov ecx, 96
mul rcx
lea rdx, [rip + VG_P384_GTAB]
add rdx, rax
vmovq xmm10, r9
vpermq ymm10, ymm10, 81
vpxor ymm11, ymm11, ymm11
vmovdqu ymm9, YMMWORD PTR [r10]
vpblendd ymm9, ymm9, ymm11, 240
vmovdqu ymm0, YMMWORD PTR [rdx]
vmovdqu ymm8, YMMWORD PTR [rdx+24]
vpermq ymm8, ymm8, 252
vpblendd ymm0, ymm0, ymm8, 252
vpand ymm0, ymm0, ymm9
vpxor ymm0, ymm0, ymm10
vpsubq ymm0, ymm0, ymm10
vmovdqu ymm1, YMMWORD PTR [rdx+6]
vmovdqu ymm8, YMMWORD PTR [rdx+30]
vpermq ymm8, ymm8, 252
vpblendd ymm1, ymm1, ymm8, 252
vpand ymm1, ymm1, ymm9
vpxor ymm1, ymm1, ymm10
vpsubq ymm1, ymm1, ymm10
vmovdqu ymm2, YMMWORD PTR [rdx+12]
vmovdqu ymm8, YMMWORD PTR [rdx+36]
vpermq ymm8, ymm8, 252
vpblendd ymm2, ymm2, ymm8, 252
vpand ymm2, ymm2, ymm9
vpxor ymm2, ymm2, ymm10
vpsubq ymm2, ymm2, ymm10
vmovdqu ymm3, YMMWORD PTR [rdx+18]
vmovdqu ymm8, YMMWORD PTR [rdx+42]
vpermq ymm8, ymm8, 252
vpblendd ymm3, ymm3, ymm8, 252
vpand ymm3, ymm3, ymm9
vpxor ymm3, ymm3, ymm10
vpsubq ymm3, ymm3, ymm10
vmovdqu ymm4, YMMWORD PTR [rdx+24]
vmovdqu ymm8, YMMWORD PTR [rdx+48]
vpermq ymm8, ymm8, 252
vpblendd ymm4, ymm4, ymm8, 252
vpand ymm4, ymm4, ymm9
vpxor ymm4, ymm4, ymm10
vpsubq ymm4, ymm4, ymm10
vmovdqu ymm5, YMMWORD PTR [rdx+30]
vmovdqu ymm8, YMMWORD PTR [rdx+54]
vpermq ymm8, ymm8, 252
vpblendd ymm5, ymm5, ymm8, 252
vpand ymm5, ymm5, ymm9
vpxor ymm5, ymm5, ymm10
vpsubq ymm5, ymm5, ymm10
vmovdqu ymm6, YMMWORD PTR [rdx+36]
vmovdqu ymm8, YMMWORD PTR [rdx+60]
vpermq ymm8, ymm8, 252
vpblendd ymm6, ymm6, ymm8, 252
vpand ymm6, ymm6, ymm9
vpxor ymm6, ymm6, ymm10
vpsubq ymm6, ymm6, ymm10
vmovdqu ymm7, YMMWORD PTR [rdx+40]
vmovdqu ymm8, YMMWORD PTR [rdx+64]
vpsrlq ymm7, ymm7, 16
vpsrlq ymm8, ymm8, 16
vpermq ymm8, ymm8, 252
vpblendd ymm7, ymm7, ymm8, 252
vpand ymm7, ymm7, ymm9
vpxor ymm7, ymm7, ymm10
vpsubq ymm7, ymm7, ymm10
vmovdqu ymm8, YMMWORD PTR [rdi+6016]
vpermq ymm8, ymm8, 0
vmovdqu YMMWORD PTR [rdi+992], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+6016]
vpermq ymm8, ymm8, 85
vmovdqu YMMWORD PTR [rdi+1024], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+6016]
vpermq ymm8, ymm8, 170
vmovdqu YMMWORD PTR [rdi+1056], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+6016]
vpermq ymm8, ymm8, 255
vmovdqu YMMWORD PTR [rdi+1088], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+6048]
vpermq ymm8, ymm8, 0
vmovdqu YMMWORD PTR [rdi+1120], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+6048]
vpermq ymm8, ymm8, 85
vmovdqu YMMWORD PTR [rdi+1152], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+6048]
vpermq ymm8, ymm8, 170
vmovdqu YMMWORD PTR [rdi+1184], ymm8
vmovdqu ymm8, YMMWORD PTR [rdi+6048]
vpermq ymm8, ymm8, 255
vmovdqu YMMWORD PTR [rdi+1216], ymm8
call vg_p384_mul4_avx2
vmovdqu YMMWORD PTR [rdi+2240], ymm0
vmovdqu YMMWORD PTR [rdi+2272], ymm1
vmovdqu YMMWORD PTR [rdi+2304], ymm2
vmovdqu YMMWORD PTR [rdi+2336], ymm3
vmovdqu YMMWORD PTR [rdi+2368], ymm4
vmovdqu YMMWORD PTR [rdi+2400], ymm5
vmovdqu YMMWORD PTR [rdi+2432], ymm6
vmovdqu YMMWORD PTR [rdi+2464], ymm7
call vg_p384_add_avx2
216:
test rbx, rbx
jne 214b
vpxor ymm15, ymm15, ymm15
vmovdqu ymm9, YMMWORD PTR [rdi+2496]
vpermq ymm9, ymm9, 170
vpxor ymm10, ymm10, ymm10
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+2752]
vpermq ymm12, ymm11, 255
vpermq ymm13, ymm11, 85
vpsubq ymm0, ymm12, ymm13
vpaddq ymm13, ymm13, ymm13
vpblendd ymm0, ymm0, ymm10, 3
vpblendd ymm0, ymm0, ymm13, 12
vmovdqu ymm9, YMMWORD PTR [rdi+2528]
vpermq ymm9, ymm9, 170
vpxor ymm10, ymm10, ymm10
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+2784]
vpermq ymm12, ymm11, 255
vpermq ymm13, ymm11, 85
vpsubq ymm1, ymm12, ymm13
vpaddq ymm13, ymm13, ymm13
vpblendd ymm1, ymm1, ymm10, 3
vpblendd ymm1, ymm1, ymm13, 12
vmovdqu ymm9, YMMWORD PTR [rdi+2560]
vpermq ymm9, ymm9, 170
vpxor ymm10, ymm10, ymm10
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+2816]
vpermq ymm12, ymm11, 255
vpermq ymm13, ymm11, 85
vpsubq ymm2, ymm12, ymm13
vpaddq ymm13, ymm13, ymm13
vpblendd ymm2, ymm2, ymm10, 3
vpblendd ymm2, ymm2, ymm13, 12
vmovdqu ymm9, YMMWORD PTR [rdi+2592]
vpermq ymm9, ymm9, 170
vpxor ymm10, ymm10, ymm10
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+2848]
vpermq ymm12, ymm11, 255
vpermq ymm13, ymm11, 85
vpsubq ymm3, ymm12, ymm13
vpaddq ymm13, ymm13, ymm13
vpblendd ymm3, ymm3, ymm10, 3
vpblendd ymm3, ymm3, ymm13, 12
vmovdqu ymm9, YMMWORD PTR [rdi+2624]
vpermq ymm9, ymm9, 170
vpxor ymm10, ymm10, ymm10
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+2880]
vpermq ymm12, ymm11, 255
vpermq ymm13, ymm11, 85
vpsubq ymm4, ymm12, ymm13
vpaddq ymm13, ymm13, ymm13
vpblendd ymm4, ymm4, ymm10, 3
vpblendd ymm4, ymm4, ymm13, 12
vmovdqu ymm9, YMMWORD PTR [rdi+2656]
vpermq ymm9, ymm9, 170
vpxor ymm10, ymm10, ymm10
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+2912]
vpermq ymm12, ymm11, 255
vpermq ymm13, ymm11, 85
vpsubq ymm5, ymm12, ymm13
vpaddq ymm13, ymm13, ymm13
vpblendd ymm5, ymm5, ymm10, 3
vpblendd ymm5, ymm5, ymm13, 12
vmovdqu ymm9, YMMWORD PTR [rdi+2688]
vpermq ymm9, ymm9, 170
vpxor ymm10, ymm10, ymm10
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+2944]
vpermq ymm12, ymm11, 255
vpermq ymm13, ymm11, 85
vpsubq ymm6, ymm12, ymm13
vpaddq ymm13, ymm13, ymm13
vpblendd ymm6, ymm6, ymm10, 3
vpblendd ymm6, ymm6, ymm13, 12
vmovdqu ymm9, YMMWORD PTR [rdi+2720]
vpermq ymm9, ymm9, 170
vpxor ymm10, ymm10, ymm10
vpsubq ymm10, ymm10, ymm9
vpaddq ymm10, ymm10, ymm10
vmovdqu ymm11, YMMWORD PTR [rdi+2976]
vpermq ymm12, ymm11, 255
vpermq ymm13, ymm11, 85
vpsubq ymm7, ymm12, ymm13
vpaddq ymm13, ymm13, ymm13
vpblendd ymm7, ymm7, ymm10, 3
vpblendd ymm7, ymm7, ymm13, 12
vpaddq ymm0, ymm0, YMMWORD PTR [r10+64]
vpaddq ymm1, ymm1, YMMWORD PTR [r10+96]
vpaddq ymm2, ymm2, YMMWORD PTR [r10+128]
vpaddq ymm3, ymm3, YMMWORD PTR [r10+96]
vpaddq ymm4, ymm4, YMMWORD PTR [r10+96]
vpaddq ymm5, ymm5, YMMWORD PTR [r10+96]
vpaddq ymm6, ymm6, YMMWORD PTR [r10+96]
vpaddq ymm7, ymm7, YMMWORD PTR [r10+96]
vpsrlq ymm8, ymm7, 48
vpsllq ymm9, ymm8, 32
vpaddq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vpaddq ymm2, ymm2, ymm8
vpaddq ymm2, ymm2, ymm9
vmovdqu ymm15, YMMWORD PTR [r10]
vpand ymm7, ymm7, ymm15
vpsrlq ymm10, ymm6, 48
vpaddq ymm7, ymm7, ymm10
vpand ymm6, ymm6, ymm15
vpsrlq ymm10, ymm5, 48
vpaddq ymm6, ymm6, ymm10
vpand ymm5, ymm5, ymm15
vpsrlq ymm10, ymm4, 48
vpaddq ymm5, ymm5, ymm10
vpand ymm4, ymm4, ymm15
vpsrlq ymm10, ymm3, 48
vpaddq ymm4, ymm4, ymm10
vpand ymm3, ymm3, ymm15
vpsrlq ymm10, ymm2, 48
vpaddq ymm3, ymm3, ymm10
vpand ymm2, ymm2, ymm15
vpsrlq ymm10, ymm1, 48
vpaddq ymm2, ymm2, ymm10
vpand ymm1, ymm1, ymm15
vpsrlq ymm10, ymm0, 48
vpaddq ymm1, ymm1, ymm10
vpand ymm0, ymm0, ymm15
vmovdqu YMMWORD PTR [rdi+3008], ymm0
vmovdqu YMMWORD PTR [rdi+3040], ymm1
vmovdqu YMMWORD PTR [rdi+3072], ymm2
vmovdqu YMMWORD PTR [rdi+3104], ymm3
vmovdqu YMMWORD PTR [rdi+3136], ymm4
vmovdqu YMMWORD PTR [rdi+3168], ymm5
vmovdqu YMMWORD PTR [rdi+3200], ymm6
vmovdqu YMMWORD PTR [rdi+3232], ymm7
vzeroupper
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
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
mov r12, rsi
mov esi, 736
mov edx, 736
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r12, rsi
mov esi, 784
mov edx, 784
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r12, rsi
mov esi, 832
mov edx, 832
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov rdx, QWORD PTR [rdi+832]
or rdx, QWORD PTR [rdi+840]
or rdx, QWORD PTR [rdi+848]
or rdx, QWORD PTR [rdi+856]
or rdx, QWORD PTR [rdi+864]
or rdx, QWORD PTR [rdi+872]
test rdx, rdx
je 217f
jmp 218f
217:
call vg_p384_joint_adx
218:
call vg_ecdsa_p384_verify_tail_adx
lea rsp, [rsp+88]
ret
.p2align 6
.globl vg_p384_consts_ifma
vg_p384_consts_ifma:
movabs rax, 4611756387171549184
mov QWORD PTR [rdi+3296], rax
mov QWORD PTR [rdi+3304], rax
mov QWORD PTR [rdi+3312], rax
mov QWORD PTR [rdi+3320], rax
movabs rax, 4611686018427371520
mov QWORD PTR [rdi+3328], rax
mov QWORD PTR [rdi+3336], rax
mov QWORD PTR [rdi+3344], rax
mov QWORD PTR [rdi+3352], rax
movabs rax, 4611615649683177472
mov QWORD PTR [rdi+3360], rax
mov QWORD PTR [rdi+3368], rax
mov QWORD PTR [rdi+3376], rax
mov QWORD PTR [rdi+3384], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3392], rax
mov QWORD PTR [rdi+3400], rax
mov QWORD PTR [rdi+3408], rax
mov QWORD PTR [rdi+3416], rax
mov rax, -1
mov QWORD PTR [rdi+3424], rax
mov QWORD PTR [rdi+3432], rax
xor eax, eax
mov QWORD PTR [rdi+3440], rax
mov QWORD PTR [rdi+3448], rax
mov QWORD PTR [rdi+3456], rax
mov rax, -1
mov QWORD PTR [rdi+3464], rax
mov QWORD PTR [rdi+3472], rax
xor eax, eax
mov QWORD PTR [rdi+3480], rax
mov rax, -1
mov QWORD PTR [rdi+3488], rax
xor eax, eax
mov QWORD PTR [rdi+3496], rax
mov QWORD PTR [rdi+3504], rax
mov QWORD PTR [rdi+3512], rax
mov rax, -1
mov QWORD PTR [rdi+3520], rax
xor eax, eax
mov QWORD PTR [rdi+3528], rax
ret
.p2align 6
.globl vg_p384_sqr4_ifma
vg_p384_sqr4_ifma:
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
vpxorq ymm31, ymm31, ymm31
vpmadd52luq ymm31, ymm0, ymm0
vpxorq ymm30, ymm30, ymm30
vpmadd52huq ymm30, ymm0, ymm0
vpaddq ymm29, ymm0, ymm0
vpxorq ymm28, ymm28, ymm28
vpmadd52luq ymm28, ymm29, ymm1
vpxorq ymm27, ymm27, ymm27
vpmadd52huq ymm27, ymm29, ymm1
vpxorq ymm26, ymm26, ymm26
vpmadd52luq ymm26, ymm29, ymm2
vpxorq ymm25, ymm25, ymm25
vpmadd52huq ymm25, ymm29, ymm2
vpxorq ymm24, ymm24, ymm24
vpmadd52luq ymm24, ymm29, ymm3
vpxorq ymm23, ymm23, ymm23
vpmadd52huq ymm23, ymm29, ymm3
vpxorq ymm22, ymm22, ymm22
vpmadd52luq ymm22, ymm29, ymm4
vpxorq ymm21, ymm21, ymm21
vpmadd52huq ymm21, ymm29, ymm4
vpxorq ymm20, ymm20, ymm20
vpmadd52luq ymm20, ymm29, ymm5
vpxorq ymm19, ymm19, ymm19
vpmadd52huq ymm19, ymm29, ymm5
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm29, ymm6
vpxorq ymm17, ymm17, ymm17
vpmadd52huq ymm17, ymm29, ymm6
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm29, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm15, ymm29, ymm7
vpsllq ymm30, ymm30, 4
vpaddq ymm30, ymm28, ymm30
vpmadd52luq ymm26, ymm1, ymm1
vpmadd52huq ymm25, ymm1, ymm1
vpaddq ymm29, ymm1, ymm1
vpmadd52luq ymm24, ymm29, ymm2
vpmadd52huq ymm23, ymm29, ymm2
vpmadd52luq ymm22, ymm29, ymm3
vpmadd52huq ymm21, ymm29, ymm3
vpmadd52luq ymm20, ymm29, ymm4
vpmadd52huq ymm19, ymm29, ymm4
vpmadd52luq ymm18, ymm29, ymm5
vpmadd52huq ymm17, ymm29, ymm5
vpmadd52luq ymm16, ymm29, ymm6
vpmadd52huq ymm15, ymm29, ymm6
vpxorq ymm28, ymm28, ymm28
vpmadd52luq ymm28, ymm29, ymm7
vpxorq ymm14, ymm14, ymm14
vpmadd52huq ymm14, ymm29, ymm7
vpsllq ymm29, ymm27, 4
vpaddq ymm29, ymm26, ymm29
vpsllq ymm27, ymm25, 4
vpaddq ymm27, ymm24, ymm27
vpmadd52luq ymm22, ymm2, ymm2
vpmadd52huq ymm21, ymm2, ymm2
vpaddq ymm26, ymm2, ymm2
vpmadd52luq ymm20, ymm26, ymm3
vpmadd52huq ymm19, ymm26, ymm3
vpmadd52luq ymm18, ymm26, ymm4
vpmadd52huq ymm17, ymm26, ymm4
vpmadd52luq ymm16, ymm26, ymm5
vpmadd52huq ymm15, ymm26, ymm5
vpmadd52luq ymm28, ymm26, ymm6
vpmadd52huq ymm14, ymm26, ymm6
vpxorq ymm25, ymm25, ymm25
vpmadd52luq ymm25, ymm26, ymm7
vpxorq ymm24, ymm24, ymm24
vpmadd52huq ymm24, ymm26, ymm7
vpsllq ymm26, ymm23, 4
vpaddq ymm26, ymm22, ymm26
vpsllq ymm23, ymm21, 4
vpaddq ymm23, ymm20, ymm23
vpmadd52luq ymm18, ymm3, ymm3
vpmadd52huq ymm17, ymm3, ymm3
vpaddq ymm22, ymm3, ymm3
vpmadd52luq ymm16, ymm22, ymm4
vpmadd52huq ymm15, ymm22, ymm4
vpmadd52luq ymm28, ymm22, ymm5
vpmadd52huq ymm14, ymm22, ymm5
vpmadd52luq ymm25, ymm22, ymm6
vpmadd52huq ymm24, ymm22, ymm6
vpxorq ymm21, ymm21, ymm21
vpmadd52luq ymm21, ymm22, ymm7
vpxorq ymm20, ymm20, ymm20
vpmadd52huq ymm20, ymm22, ymm7
vpsllq ymm22, ymm19, 4
vpaddq ymm22, ymm18, ymm22
vpsllq ymm19, ymm17, 4
vpaddq ymm19, ymm16, ymm19
vpmadd52luq ymm28, ymm4, ymm4
vpmadd52huq ymm14, ymm4, ymm4
vpaddq ymm18, ymm4, ymm4
vpmadd52luq ymm25, ymm18, ymm5
vpmadd52huq ymm24, ymm18, ymm5
vpmadd52luq ymm21, ymm18, ymm6
vpmadd52huq ymm20, ymm18, ymm6
vpxorq ymm17, ymm17, ymm17
vpmadd52luq ymm17, ymm18, ymm7
vpxorq ymm16, ymm16, ymm16
vpmadd52huq ymm16, ymm18, ymm7
vpsllq ymm18, ymm15, 4
vpaddq ymm28, ymm28, ymm18
vpsllq ymm18, ymm14, 4
vpaddq ymm25, ymm25, ymm18
vpmadd52luq ymm21, ymm5, ymm5
vpmadd52huq ymm20, ymm5, ymm5
vpaddq ymm18, ymm5, ymm5
vpmadd52luq ymm17, ymm18, ymm6
vpmadd52huq ymm16, ymm18, ymm6
vpxorq ymm15, ymm15, ymm15
vpmadd52luq ymm15, ymm18, ymm7
vpxorq ymm14, ymm14, ymm14
vpmadd52huq ymm14, ymm18, ymm7
vpsllq ymm24, ymm24, 4
vpaddq ymm24, ymm21, ymm24
vpsllq ymm21, ymm20, 4
vpaddq ymm21, ymm17, ymm21
vpmadd52luq ymm15, ymm6, ymm6
vpmadd52huq ymm14, ymm6, ymm6
vpaddq ymm20, ymm6, ymm6
vpxorq ymm18, ymm18, ymm18
vpmadd52luq ymm18, ymm20, ymm7
vpxorq ymm17, ymm17, ymm17
vpmadd52huq ymm17, ymm20, ymm7
vpsllq ymm20, ymm16, 4
vpaddq ymm20, ymm15, ymm20
vpsllq ymm16, ymm14, 4
vpaddq ymm18, ymm18, ymm16
vpxorq ymm16, ymm16, ymm16
vpmadd52luq ymm16, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm15, ymm7, ymm7
vpsllq ymm17, ymm17, 4
vpaddq ymm17, ymm16, ymm17
vpsllq ymm16, ymm15, 4
vpsllq ymm15, ymm28, 32
vmovdqu64 ymm14, YMMWORD PTR [r10+96]
vpandq ymm14, ymm15, ymm14
vpsllq ymm15, ymm25, 32
vmovdqu64 ymm13, YMMWORD PTR [r10+96]
vpandq ymm13, ymm15, ymm13
vpsrlq ymm15, ymm28, 16
vpaddq ymm15, ymm13, ymm15
vpsllq ymm13, ymm24, 32
vmovdqu64 ymm12, YMMWORD PTR [r10+96]
vpandq ymm12, ymm13, ymm12
vpsrlq ymm13, ymm25, 16
vpaddq ymm13, ymm12, ymm13
vpsllq ymm12, ymm21, 32
vmovdqu64 ymm11, YMMWORD PTR [r10+96]
vpandq ymm11, ymm12, ymm11
vpsrlq ymm12, ymm24, 16
vpaddq ymm12, ymm11, ymm12
vpsllq ymm11, ymm20, 32
vmovdqu64 ymm10, YMMWORD PTR [r10+96]
vpandq ymm10, ymm11, ymm10
vpsrlq ymm11, ymm21, 16
vpaddq ymm11, ymm10, ymm11
vpsllq ymm10, ymm18, 32
vmovdqu64 ymm9, YMMWORD PTR [r10+96]
vpandq ymm9, ymm10, ymm9
vpsrlq ymm10, ymm20, 16
vpaddq ymm10, ymm9, ymm10
vpsllq ymm9, ymm17, 32
vmovdqu64 ymm8, YMMWORD PTR [r10+96]
vpandq ymm8, ymm9, ymm8
vpsrlq ymm9, ymm18, 16
vpaddq ymm9, ymm8, ymm9
vpsllq ymm8, ymm16, 32
vmovdqu64 ymm7, YMMWORD PTR [r10+96]
vpandq ymm7, ymm8, ymm7
vpsrlq ymm8, ymm17, 16
vpaddq ymm8, ymm7, ymm8
vpsrlq ymm7, ymm16, 16
vpaddq ymm6, ymm28, ymm14
vpaddq ymm5, ymm25, ymm15
vpaddq ymm4, ymm24, ymm13
vpaddq ymm3, ymm21, ymm12
vpaddq ymm2, ymm20, ymm11
vpaddq ymm1, ymm18, ymm10
vpaddq ymm0, ymm17, ymm9
vmovdqu64 YMMWORD PTR [rdi+3264], ymm1
vpaddq ymm1, ymm16, ymm8
vpsubq ymm0, ymm0, ymm7
vpsubq ymm28, ymm28, ymm14
vpaddq ymm31, ymm31, ymm28
vpsubq ymm28, ymm25, ymm15
vpaddq ymm30, ymm30, ymm28
vpsubq ymm28, ymm24, ymm13
vpaddq ymm29, ymm29, ymm28
vpaddq ymm29, ymm29, ymm6
vpsubq ymm28, ymm21, ymm12
vpaddq ymm28, ymm27, ymm28
vpaddq ymm28, ymm28, ymm5
vpsubq ymm27, ymm20, ymm11
vpaddq ymm27, ymm26, ymm27
vpaddq ymm27, ymm27, ymm4
vpsubq ymm26, ymm18, ymm10
vpaddq ymm26, ymm23, ymm26
vpaddq ymm26, ymm26, ymm3
vpsubq ymm25, ymm17, ymm9
vpaddq ymm25, ymm22, ymm25
vpaddq ymm6, ymm25, ymm2
vpsubq ymm25, ymm16, ymm8
vpaddq ymm25, ymm19, ymm25
vmovdqu64 ymm24, YMMWORD PTR [rdi+3264]
vpaddq ymm25, ymm25, ymm24
vpsllq ymm24, ymm0, 32
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm24, ymm23
vpsllq ymm24, ymm1, 32
vmovdqu64 ymm22, YMMWORD PTR [r10+96]
vpandq ymm22, ymm24, ymm22
vpsraq ymm24, ymm0, 16
vpaddq ymm24, ymm22, ymm24
vpsllq ymm22, ymm7, 32
vmovdqu64 ymm21, YMMWORD PTR [r10+96]
vpandq ymm21, ymm22, ymm21
vpsrlq ymm22, ymm1, 16
vpaddq ymm22, ymm21, ymm22
vpsrlq ymm21, ymm7, 16
vpsubq ymm20, ymm0, ymm23
vpaddq ymm31, ymm31, ymm20
vpsubq ymm20, ymm1, ymm24
vpaddq ymm30, ymm30, ymm20
vpsubq ymm20, ymm7, ymm22
vpaddq ymm29, ymm29, ymm20
vpaddq ymm23, ymm0, ymm23
vpaddq ymm2, ymm29, ymm23
vpsubq ymm29, ymm28, ymm21
vpaddq ymm28, ymm1, ymm24
vpaddq ymm3, ymm29, ymm28
vpaddq ymm29, ymm7, ymm22
vpaddq ymm4, ymm27, ymm29
vpaddq ymm5, ymm26, ymm21
vmovdqa64 ymm0, ymm31
vmovdqa64 ymm1, ymm30
vmovdqa64 ymm7, ymm25
ret
.p2align 6
.globl vg_p384_mul4_ifma
vg_p384_mul4_ifma:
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
vpxorq ymm31, ymm31, ymm31
vpmadd52luq ymm31, ymm0, ymm8
vpxorq ymm30, ymm30, ymm30
vpmadd52huq ymm30, ymm0, ymm8
vpxorq ymm29, ymm29, ymm29
vpmadd52luq ymm29, ymm0, ymm9
vpxorq ymm28, ymm28, ymm28
vpmadd52huq ymm28, ymm0, ymm9
vpxorq ymm27, ymm27, ymm27
vpmadd52luq ymm27, ymm0, ymm10
vpxorq ymm26, ymm26, ymm26
vpmadd52huq ymm26, ymm0, ymm10
vpxorq ymm25, ymm25, ymm25
vpmadd52luq ymm25, ymm0, ymm11
vpxorq ymm24, ymm24, ymm24
vpmadd52huq ymm24, ymm0, ymm11
vpxorq ymm23, ymm23, ymm23
vpmadd52luq ymm23, ymm0, ymm12
vpxorq ymm22, ymm22, ymm22
vpmadd52huq ymm22, ymm0, ymm12
vpxorq ymm21, ymm21, ymm21
vpmadd52luq ymm21, ymm0, ymm13
vpxorq ymm20, ymm20, ymm20
vpmadd52huq ymm20, ymm0, ymm13
vpxorq ymm19, ymm19, ymm19
vpmadd52luq ymm19, ymm0, ymm14
vpxorq ymm18, ymm18, ymm18
vpmadd52huq ymm18, ymm0, ymm14
vpxorq ymm17, ymm17, ymm17
vpmadd52luq ymm17, ymm0, ymm15
vpxorq ymm16, ymm16, ymm16
vpmadd52huq ymm16, ymm0, ymm15
vpmadd52luq ymm29, ymm1, ymm8
vpmadd52huq ymm28, ymm1, ymm8
vpmadd52luq ymm27, ymm1, ymm9
vpmadd52huq ymm26, ymm1, ymm9
vpmadd52luq ymm25, ymm1, ymm10
vpmadd52huq ymm24, ymm1, ymm10
vpmadd52luq ymm23, ymm1, ymm11
vpmadd52huq ymm22, ymm1, ymm11
vpmadd52luq ymm21, ymm1, ymm12
vpmadd52huq ymm20, ymm1, ymm12
vpmadd52luq ymm19, ymm1, ymm13
vpmadd52huq ymm18, ymm1, ymm13
vpmadd52luq ymm17, ymm1, ymm14
vpmadd52huq ymm16, ymm1, ymm14
vpxorq ymm0, ymm0, ymm0
vpmadd52luq ymm0, ymm1, ymm15
vmovdqu64 YMMWORD PTR [rdi+3264], ymm31
vpxorq ymm31, ymm31, ymm31
vpmadd52huq ymm31, ymm1, ymm15
vpsllq ymm30, ymm30, 4
vpaddq ymm30, ymm29, ymm30
vpmadd52luq ymm27, ymm2, ymm8
vpmadd52huq ymm26, ymm2, ymm8
vpmadd52luq ymm25, ymm2, ymm9
vpmadd52huq ymm24, ymm2, ymm9
vpmadd52luq ymm23, ymm2, ymm10
vpmadd52huq ymm22, ymm2, ymm10
vpmadd52luq ymm21, ymm2, ymm11
vpmadd52huq ymm20, ymm2, ymm11
vpmadd52luq ymm19, ymm2, ymm12
vpmadd52huq ymm18, ymm2, ymm12
vpmadd52luq ymm17, ymm2, ymm13
vpmadd52huq ymm16, ymm2, ymm13
vpmadd52luq ymm0, ymm2, ymm14
vpmadd52huq ymm31, ymm2, ymm14
vpxorq ymm29, ymm29, ymm29
vpmadd52luq ymm29, ymm2, ymm15
vpxorq ymm1, ymm1, ymm1
vpmadd52huq ymm1, ymm2, ymm15
vpsllq ymm28, ymm28, 4
vpaddq ymm28, ymm27, ymm28
vpmadd52luq ymm25, ymm3, ymm8
vpmadd52huq ymm24, ymm3, ymm8
vpmadd52luq ymm23, ymm3, ymm9
vpmadd52huq ymm22, ymm3, ymm9
vpmadd52luq ymm21, ymm3, ymm10
vpmadd52huq ymm20, ymm3, ymm10
vpmadd52luq ymm19, ymm3, ymm11
vpmadd52huq ymm18, ymm3, ymm11
vpmadd52luq ymm17, ymm3, ymm12
vpmadd52huq ymm16, ymm3, ymm12
vpmadd52luq ymm0, ymm3, ymm13
vpmadd52huq ymm31, ymm3, ymm13
vpmadd52luq ymm29, ymm3, ymm14
vpmadd52huq ymm1, ymm3, ymm14
vpxorq ymm27, ymm27, ymm27
vpmadd52luq ymm27, ymm3, ymm15
vpxorq ymm2, ymm2, ymm2
vpmadd52huq ymm2, ymm3, ymm15
vpsllq ymm26, ymm26, 4
vpaddq ymm26, ymm25, ymm26
vpmadd52luq ymm23, ymm4, ymm8
vpmadd52huq ymm22, ymm4, ymm8
vpmadd52luq ymm21, ymm4, ymm9
vpmadd52huq ymm20, ymm4, ymm9
vpmadd52luq ymm19, ymm4, ymm10
vpmadd52huq ymm18, ymm4, ymm10
vpmadd52luq ymm17, ymm4, ymm11
vpmadd52huq ymm16, ymm4, ymm11
vpmadd52luq ymm0, ymm4, ymm12
vpmadd52huq ymm31, ymm4, ymm12
vpmadd52luq ymm29, ymm4, ymm13
vpmadd52huq ymm1, ymm4, ymm13
vpmadd52luq ymm27, ymm4, ymm14
vpmadd52huq ymm2, ymm4, ymm14
vpxorq ymm25, ymm25, ymm25
vpmadd52luq ymm25, ymm4, ymm15
vpxorq ymm3, ymm3, ymm3
vpmadd52huq ymm3, ymm4, ymm15
vpsllq ymm24, ymm24, 4
vpaddq ymm24, ymm23, ymm24
vpmadd52luq ymm21, ymm5, ymm8
vpmadd52huq ymm20, ymm5, ymm8
vpmadd52luq ymm19, ymm5, ymm9
vpmadd52huq ymm18, ymm5, ymm9
vpmadd52luq ymm17, ymm5, ymm10
vpmadd52huq ymm16, ymm5, ymm10
vpmadd52luq ymm0, ymm5, ymm11
vpmadd52huq ymm31, ymm5, ymm11
vpmadd52luq ymm29, ymm5, ymm12
vpmadd52huq ymm1, ymm5, ymm12
vpmadd52luq ymm27, ymm5, ymm13
vpmadd52huq ymm2, ymm5, ymm13
vpmadd52luq ymm25, ymm5, ymm14
vpmadd52huq ymm3, ymm5, ymm14
vpxorq ymm23, ymm23, ymm23
vpmadd52luq ymm23, ymm5, ymm15
vpxorq ymm4, ymm4, ymm4
vpmadd52huq ymm4, ymm5, ymm15
vpsllq ymm22, ymm22, 4
vpaddq ymm22, ymm21, ymm22
vpmadd52luq ymm19, ymm6, ymm8
vpmadd52huq ymm18, ymm6, ymm8
vpmadd52luq ymm17, ymm6, ymm9
vpmadd52huq ymm16, ymm6, ymm9
vpmadd52luq ymm0, ymm6, ymm10
vpmadd52huq ymm31, ymm6, ymm10
vpmadd52luq ymm29, ymm6, ymm11
vpmadd52huq ymm1, ymm6, ymm11
vpmadd52luq ymm27, ymm6, ymm12
vpmadd52huq ymm2, ymm6, ymm12
vpmadd52luq ymm25, ymm6, ymm13
vpmadd52huq ymm3, ymm6, ymm13
vpmadd52luq ymm23, ymm6, ymm14
vpmadd52huq ymm4, ymm6, ymm14
vpxorq ymm21, ymm21, ymm21
vpmadd52luq ymm21, ymm6, ymm15
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm5, ymm6, ymm15
vpsllq ymm20, ymm20, 4
vpaddq ymm20, ymm19, ymm20
vpmadd52luq ymm17, ymm7, ymm8
vpmadd52huq ymm16, ymm7, ymm8
vpmadd52luq ymm0, ymm7, ymm9
vpmadd52huq ymm31, ymm7, ymm9
vpmadd52luq ymm29, ymm7, ymm10
vpmadd52huq ymm1, ymm7, ymm10
vpmadd52luq ymm27, ymm7, ymm11
vpmadd52huq ymm2, ymm7, ymm11
vpmadd52luq ymm25, ymm7, ymm12
vpmadd52huq ymm3, ymm7, ymm12
vpmadd52luq ymm23, ymm7, ymm13
vpmadd52huq ymm4, ymm7, ymm13
vpmadd52luq ymm21, ymm7, ymm14
vpmadd52huq ymm5, ymm7, ymm14
vpxorq ymm19, ymm19, ymm19
vpmadd52luq ymm19, ymm7, ymm15
vpxorq ymm14, ymm14, ymm14
vpmadd52huq ymm14, ymm7, ymm15
vpsllq ymm18, ymm18, 4
vpaddq ymm18, ymm17, ymm18
vpsllq ymm17, ymm16, 4
vpaddq ymm17, ymm0, ymm17
vpsllq ymm31, ymm31, 4
vpaddq ymm31, ymm29, ymm31
vpsllq ymm29, ymm1, 4
vpaddq ymm29, ymm27, ymm29
vpsllq ymm27, ymm2, 4
vpaddq ymm27, ymm25, ymm27
vpsllq ymm25, ymm3, 4
vpaddq ymm25, ymm23, ymm25
vpsllq ymm23, ymm4, 4
vpaddq ymm23, ymm21, ymm23
vpsllq ymm21, ymm5, 4
vpaddq ymm21, ymm19, ymm21
vpsllq ymm19, ymm14, 4
vpsllq ymm16, ymm17, 32
vmovdqu64 ymm15, YMMWORD PTR [r10+96]
vpandq ymm15, ymm16, ymm15
vpsllq ymm16, ymm31, 32
vmovdqu64 ymm14, YMMWORD PTR [r10+96]
vpandq ymm14, ymm16, ymm14
vpsrlq ymm16, ymm17, 16
vpaddq ymm16, ymm14, ymm16
vpsllq ymm14, ymm29, 32
vmovdqu64 ymm13, YMMWORD PTR [r10+96]
vpandq ymm13, ymm14, ymm13
vpsrlq ymm14, ymm31, 16
vpaddq ymm14, ymm13, ymm14
vpsllq ymm13, ymm27, 32
vmovdqu64 ymm12, YMMWORD PTR [r10+96]
vpandq ymm12, ymm13, ymm12
vpsrlq ymm13, ymm29, 16
vpaddq ymm13, ymm12, ymm13
vpsllq ymm12, ymm25, 32
vmovdqu64 ymm11, YMMWORD PTR [r10+96]
vpandq ymm11, ymm12, ymm11
vpsrlq ymm12, ymm27, 16
vpaddq ymm12, ymm11, ymm12
vpsllq ymm11, ymm23, 32
vmovdqu64 ymm10, YMMWORD PTR [r10+96]
vpandq ymm10, ymm11, ymm10
vpsrlq ymm11, ymm25, 16
vpaddq ymm11, ymm10, ymm11
vpsllq ymm10, ymm21, 32
vmovdqu64 ymm9, YMMWORD PTR [r10+96]
vpandq ymm9, ymm10, ymm9
vpsrlq ymm10, ymm23, 16
vpaddq ymm10, ymm9, ymm10
vpsllq ymm9, ymm19, 32
vmovdqu64 ymm8, YMMWORD PTR [r10+96]
vpandq ymm8, ymm9, ymm8
vpsrlq ymm9, ymm21, 16
vpaddq ymm9, ymm8, ymm9
vpsrlq ymm8, ymm19, 16
vpaddq ymm7, ymm17, ymm15
vpaddq ymm6, ymm31, ymm16
vpaddq ymm5, ymm29, ymm14
vpaddq ymm4, ymm27, ymm13
vpaddq ymm3, ymm25, ymm12
vpaddq ymm2, ymm23, ymm11
vpaddq ymm1, ymm21, ymm10
vpaddq ymm0, ymm19, ymm9
vpsubq ymm1, ymm1, ymm8
vpsubq ymm17, ymm17, ymm15
vmovdqu64 ymm15, YMMWORD PTR [rdi+3264]
vpaddq ymm17, ymm15, ymm17
vpsubq ymm31, ymm31, ymm16
vpaddq ymm31, ymm30, ymm31
vpsubq ymm30, ymm29, ymm14
vpaddq ymm30, ymm28, ymm30
vpaddq ymm30, ymm30, ymm7
vpsubq ymm29, ymm27, ymm13
vpaddq ymm29, ymm26, ymm29
vpaddq ymm29, ymm29, ymm6
vpsubq ymm28, ymm25, ymm12
vpaddq ymm28, ymm24, ymm28
vpaddq ymm28, ymm28, ymm5
vpsubq ymm27, ymm23, ymm11
vpaddq ymm27, ymm22, ymm27
vpaddq ymm27, ymm27, ymm4
vpsubq ymm26, ymm21, ymm10
vpaddq ymm26, ymm20, ymm26
vpaddq ymm6, ymm26, ymm3
vpsubq ymm26, ymm19, ymm9
vpaddq ymm26, ymm18, ymm26
vpaddq ymm7, ymm26, ymm2
vpsllq ymm26, ymm1, 32
vmovdqu64 ymm25, YMMWORD PTR [r10+96]
vpandq ymm25, ymm26, ymm25
vpsllq ymm26, ymm0, 32
vmovdqu64 ymm24, YMMWORD PTR [r10+96]
vpandq ymm24, ymm26, ymm24
vpsraq ymm26, ymm1, 16
vpaddq ymm26, ymm24, ymm26
vpsllq ymm24, ymm8, 32
vmovdqu64 ymm23, YMMWORD PTR [r10+96]
vpandq ymm23, ymm24, ymm23
vpsrlq ymm24, ymm0, 16
vpaddq ymm24, ymm23, ymm24
vpsrlq ymm23, ymm8, 16
vpsubq ymm22, ymm1, ymm25
vpaddq ymm22, ymm17, ymm22
vpsubq ymm21, ymm0, ymm26
vpaddq ymm31, ymm31, ymm21
vpsubq ymm21, ymm8, ymm24
vpaddq ymm30, ymm30, ymm21
vpaddq ymm25, ymm1, ymm25
vpaddq ymm2, ymm30, ymm25
vpsubq ymm30, ymm29, ymm23
vpaddq ymm29, ymm0, ymm26
vpaddq ymm3, ymm30, ymm29
vpaddq ymm30, ymm8, ymm24
vpaddq ymm4, ymm28, ymm30
vpaddq ymm5, ymm27, ymm23
vmovdqa64 ymm0, ymm22
vmovdqa64 ymm1, ymm31
ret
.p2align 6
.globl vg_p384_add_ifma
vg_p384_add_ifma:
test r15, r15
je 20f
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2752]
vpermq ymm17, ymm16, 221
vmovdqu64 ymm18, YMMWORD PTR [rdi+2496]
vpsubq ymm0, ymm17, ymm16
vpermq ymm18, ymm18, 255
vmovdqu64 ymm8, YMMWORD PTR [rdi+2240]
vpternlogq ymm0, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vmovdqu64 ymm16, YMMWORD PTR [rdi+2784]
vpermq ymm17, ymm16, 221
vmovdqu64 ymm18, YMMWORD PTR [rdi+2528]
vpsubq ymm1, ymm17, ymm16
vpermq ymm18, ymm18, 255
vmovdqu64 ymm9, YMMWORD PTR [rdi+2272]
vpternlogq ymm1, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vmovdqu64 ymm16, YMMWORD PTR [rdi+2816]
vpermq ymm17, ymm16, 221
vmovdqu64 ymm18, YMMWORD PTR [rdi+2560]
vpsubq ymm2, ymm17, ymm16
vpermq ymm18, ymm18, 255
vmovdqu64 ymm10, YMMWORD PTR [rdi+2304]
vpternlogq ymm2, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vmovdqu64 ymm16, YMMWORD PTR [rdi+2848]
vpermq ymm17, ymm16, 221
vmovdqu64 ymm18, YMMWORD PTR [rdi+2592]
vpsubq ymm3, ymm17, ymm16
vpermq ymm18, ymm18, 255
vmovdqu64 ymm11, YMMWORD PTR [rdi+2336]
vpternlogq ymm3, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vmovdqu64 ymm16, YMMWORD PTR [rdi+2880]
vpermq ymm17, ymm16, 221
vmovdqu64 ymm18, YMMWORD PTR [rdi+2624]
vpsubq ymm4, ymm17, ymm16
vpermq ymm18, ymm18, 255
vmovdqu64 ymm12, YMMWORD PTR [rdi+2368]
vpternlogq ymm4, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vmovdqu64 ymm16, YMMWORD PTR [rdi+2912]
vpermq ymm17, ymm16, 221
vmovdqu64 ymm18, YMMWORD PTR [rdi+2656]
vpsubq ymm5, ymm17, ymm16
vpermq ymm18, ymm18, 255
vmovdqu64 ymm13, YMMWORD PTR [rdi+2400]
vpternlogq ymm5, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vmovdqu64 ymm16, YMMWORD PTR [rdi+2944]
vpermq ymm17, ymm16, 221
vmovdqu64 ymm18, YMMWORD PTR [rdi+2688]
vpsubq ymm6, ymm17, ymm16
vpermq ymm18, ymm18, 255
vmovdqu64 ymm14, YMMWORD PTR [rdi+2432]
vpternlogq ymm6, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vmovdqu64 ymm16, YMMWORD PTR [rdi+2976]
vpermq ymm17, ymm16, 221
vmovdqu64 ymm18, YMMWORD PTR [rdi+2720]
vpsubq ymm7, ymm17, ymm16
vpermq ymm18, ymm18, 255
vmovdqu64 ymm15, YMMWORD PTR [rdi+2464]
vpternlogq ymm7, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
call vg_p384_mul4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+208]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vpermq ymm16, ymm16, 170
vpermq ymm17, ymm0, 0
vpaddq ymm16, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
vmovdqu64 YMMWORD PTR [rdi+3008], ymm16
vpaddq ymm17, ymm16, ymm16
vpermq ymm19, ymm0, 85
vpermq ymm20, ymm18, 85
vmovdqa64 ymm8, ymm17
vpternlogq ymm8, ymm18, ymm29, 216
vmovdqa64 ymm0, ymm17
vpternlogq ymm0, ymm19, ymm29, 216
vpternlogq ymm0, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
vpermq ymm16, ymm16, 170
vpermq ymm17, ymm1, 0
vpaddq ymm16, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
vmovdqu64 YMMWORD PTR [rdi+3040], ymm16
vpaddq ymm17, ymm16, ymm16
vpermq ymm19, ymm1, 85
vpermq ymm20, ymm18, 85
vmovdqa64 ymm9, ymm17
vpternlogq ymm9, ymm18, ymm29, 216
vmovdqa64 ymm1, ymm17
vpternlogq ymm1, ymm19, ymm29, 216
vpternlogq ymm1, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
vpermq ymm16, ymm16, 170
vpermq ymm17, ymm2, 0
vpaddq ymm16, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
vmovdqu64 YMMWORD PTR [rdi+3072], ymm16
vpaddq ymm17, ymm16, ymm16
vpermq ymm19, ymm2, 85
vpermq ymm20, ymm18, 85
vmovdqa64 ymm10, ymm17
vpternlogq ymm10, ymm18, ymm29, 216
vmovdqa64 ymm2, ymm17
vpternlogq ymm2, ymm19, ymm29, 216
vpternlogq ymm2, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
vpermq ymm16, ymm16, 170
vpermq ymm17, ymm3, 0
vpaddq ymm16, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
vmovdqu64 YMMWORD PTR [rdi+3104], ymm16
vpaddq ymm17, ymm16, ymm16
vpermq ymm19, ymm3, 85
vpermq ymm20, ymm18, 85
vmovdqa64 ymm11, ymm17
vpternlogq ymm11, ymm18, ymm29, 216
vmovdqa64 ymm3, ymm17
vpternlogq ymm3, ymm19, ymm29, 216
vpternlogq ymm3, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
vpermq ymm16, ymm16, 170
vpermq ymm17, ymm4, 0
vpaddq ymm16, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
vmovdqu64 YMMWORD PTR [rdi+3136], ymm16
vpaddq ymm17, ymm16, ymm16
vpermq ymm19, ymm4, 85
vpermq ymm20, ymm18, 85
vmovdqa64 ymm12, ymm17
vpternlogq ymm12, ymm18, ymm29, 216
vmovdqa64 ymm4, ymm17
vpternlogq ymm4, ymm19, ymm29, 216
vpternlogq ymm4, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
vpermq ymm16, ymm16, 170
vpermq ymm17, ymm5, 0
vpaddq ymm16, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
vmovdqu64 YMMWORD PTR [rdi+3168], ymm16
vpaddq ymm17, ymm16, ymm16
vpermq ymm19, ymm5, 85
vpermq ymm20, ymm18, 85
vmovdqa64 ymm13, ymm17
vpternlogq ymm13, ymm18, ymm29, 216
vmovdqa64 ymm5, ymm17
vpternlogq ymm5, ymm19, ymm29, 216
vpternlogq ymm5, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
vpermq ymm16, ymm16, 170
vpermq ymm17, ymm6, 0
vpaddq ymm16, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
vmovdqu64 YMMWORD PTR [rdi+3200], ymm16
vpaddq ymm17, ymm16, ymm16
vpermq ymm19, ymm6, 85
vpermq ymm20, ymm18, 85
vmovdqa64 ymm14, ymm17
vpternlogq ymm14, ymm18, ymm29, 216
vmovdqa64 ymm6, ymm17
vpternlogq ymm6, ymm19, ymm29, 216
vpternlogq ymm6, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
vpermq ymm16, ymm16, 170
vpermq ymm17, ymm7, 0
vpaddq ymm16, ymm16, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
vmovdqu64 YMMWORD PTR [rdi+3232], ymm16
vpaddq ymm17, ymm16, ymm16
vpermq ymm19, ymm7, 85
vpermq ymm20, ymm18, 85
vmovdqa64 ymm15, ymm17
vpternlogq ymm15, ymm18, ymm29, 216
vmovdqa64 ymm7, ymm17
vpternlogq ymm7, ymm19, ymm29, 216
vpternlogq ymm7, ymm20, ymm30, 216
call vg_p384_mul4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+208]
vmovdqu64 ymm31, YMMWORD PTR [r10+144]
vpaddq ymm16, ymm0, ymm0
vmovdqu64 ymm17, YMMWORD PTR [rdi+2752]
vpermq ymm17, ymm17, 85
vpsubq ymm16, ymm16, ymm17
vpermq ymm18, ymm0, 170
vpermq ymm8, ymm0, 85
vpternlogq ymm18, ymm16, ymm29, 216
vmovdqu64 ymm20, YMMWORD PTR [rdi+2496]
vpxorq ymm21, ymm21, ymm21
vmovdqu64 ymm0, YMMWORD PTR [rdi+3008]
vpsubq ymm20, ymm21, ymm20
vmovdqu64 YMMWORD PTR [rdi+3008], ymm18
vpternlogq ymm0, ymm16, ymm29, 216
vpternlogq ymm0, ymm20, ymm30, 216
vpternlogq ymm0, ymm18, ymm31, 216
vpternlogq ymm8, ymm16, ymm29, 216
vpternlogq ymm8, ymm18, ymm31, 216
vpaddq ymm16, ymm1, ymm1
vmovdqu64 ymm17, YMMWORD PTR [rdi+2784]
vpermq ymm17, ymm17, 85
vpsubq ymm16, ymm16, ymm17
vpermq ymm18, ymm1, 170
vpermq ymm9, ymm1, 85
vpternlogq ymm18, ymm16, ymm29, 216
vmovdqu64 ymm20, YMMWORD PTR [rdi+2528]
vpxorq ymm21, ymm21, ymm21
vmovdqu64 ymm1, YMMWORD PTR [rdi+3040]
vpsubq ymm20, ymm21, ymm20
vmovdqu64 YMMWORD PTR [rdi+3040], ymm18
vpternlogq ymm1, ymm16, ymm29, 216
vpternlogq ymm1, ymm20, ymm30, 216
vpternlogq ymm1, ymm18, ymm31, 216
vpternlogq ymm9, ymm16, ymm29, 216
vpternlogq ymm9, ymm18, ymm31, 216
vpaddq ymm16, ymm2, ymm2
vmovdqu64 ymm17, YMMWORD PTR [rdi+2816]
vpermq ymm17, ymm17, 85
vpsubq ymm16, ymm16, ymm17
vpermq ymm18, ymm2, 170
vpermq ymm10, ymm2, 85
vpternlogq ymm18, ymm16, ymm29, 216
vmovdqu64 ymm20, YMMWORD PTR [rdi+2560]
vpxorq ymm21, ymm21, ymm21
vmovdqu64 ymm2, YMMWORD PTR [rdi+3072]
vpsubq ymm20, ymm21, ymm20
vmovdqu64 YMMWORD PTR [rdi+3072], ymm18
vpternlogq ymm2, ymm16, ymm29, 216
vpternlogq ymm2, ymm20, ymm30, 216
vpternlogq ymm2, ymm18, ymm31, 216
vpternlogq ymm10, ymm16, ymm29, 216
vpternlogq ymm10, ymm18, ymm31, 216
vpaddq ymm16, ymm3, ymm3
vmovdqu64 ymm17, YMMWORD PTR [rdi+2848]
vpermq ymm17, ymm17, 85
vpsubq ymm16, ymm16, ymm17
vpermq ymm18, ymm3, 170
vpermq ymm11, ymm3, 85
vpternlogq ymm18, ymm16, ymm29, 216
vmovdqu64 ymm20, YMMWORD PTR [rdi+2592]
vpxorq ymm21, ymm21, ymm21
vmovdqu64 ymm3, YMMWORD PTR [rdi+3104]
vpsubq ymm20, ymm21, ymm20
vmovdqu64 YMMWORD PTR [rdi+3104], ymm18
vpternlogq ymm3, ymm16, ymm29, 216
vpternlogq ymm3, ymm20, ymm30, 216
vpternlogq ymm3, ymm18, ymm31, 216
vpternlogq ymm11, ymm16, ymm29, 216
vpternlogq ymm11, ymm18, ymm31, 216
vpaddq ymm16, ymm4, ymm4
vmovdqu64 ymm17, YMMWORD PTR [rdi+2880]
vpermq ymm17, ymm17, 85
vpsubq ymm16, ymm16, ymm17
vpermq ymm18, ymm4, 170
vpermq ymm12, ymm4, 85
vpternlogq ymm18, ymm16, ymm29, 216
vmovdqu64 ymm20, YMMWORD PTR [rdi+2624]
vpxorq ymm21, ymm21, ymm21
vmovdqu64 ymm4, YMMWORD PTR [rdi+3136]
vpsubq ymm20, ymm21, ymm20
vmovdqu64 YMMWORD PTR [rdi+3136], ymm18
vpternlogq ymm4, ymm16, ymm29, 216
vpternlogq ymm4, ymm20, ymm30, 216
vpternlogq ymm4, ymm18, ymm31, 216
vpternlogq ymm12, ymm16, ymm29, 216
vpternlogq ymm12, ymm18, ymm31, 216
vpaddq ymm16, ymm5, ymm5
vmovdqu64 ymm17, YMMWORD PTR [rdi+2912]
vpermq ymm17, ymm17, 85
vpsubq ymm16, ymm16, ymm17
vpermq ymm18, ymm5, 170
vpermq ymm13, ymm5, 85
vpternlogq ymm18, ymm16, ymm29, 216
vmovdqu64 ymm20, YMMWORD PTR [rdi+2656]
vpxorq ymm21, ymm21, ymm21
vmovdqu64 ymm5, YMMWORD PTR [rdi+3168]
vpsubq ymm20, ymm21, ymm20
vmovdqu64 YMMWORD PTR [rdi+3168], ymm18
vpternlogq ymm5, ymm16, ymm29, 216
vpternlogq ymm5, ymm20, ymm30, 216
vpternlogq ymm5, ymm18, ymm31, 216
vpternlogq ymm13, ymm16, ymm29, 216
vpternlogq ymm13, ymm18, ymm31, 216
vpaddq ymm16, ymm6, ymm6
vmovdqu64 ymm17, YMMWORD PTR [rdi+2944]
vpermq ymm17, ymm17, 85
vpsubq ymm16, ymm16, ymm17
vpermq ymm18, ymm6, 170
vpermq ymm14, ymm6, 85
vpternlogq ymm18, ymm16, ymm29, 216
vmovdqu64 ymm20, YMMWORD PTR [rdi+2688]
vpxorq ymm21, ymm21, ymm21
vmovdqu64 ymm6, YMMWORD PTR [rdi+3200]
vpsubq ymm20, ymm21, ymm20
vmovdqu64 YMMWORD PTR [rdi+3200], ymm18
vpternlogq ymm6, ymm16, ymm29, 216
vpternlogq ymm6, ymm20, ymm30, 216
vpternlogq ymm6, ymm18, ymm31, 216
vpternlogq ymm14, ymm16, ymm29, 216
vpternlogq ymm14, ymm18, ymm31, 216
vpaddq ymm16, ymm7, ymm7
vmovdqu64 ymm17, YMMWORD PTR [rdi+2976]
vpermq ymm17, ymm17, 85
vpsubq ymm16, ymm16, ymm17
vpermq ymm18, ymm7, 170
vpermq ymm15, ymm7, 85
vpternlogq ymm18, ymm16, ymm29, 216
vmovdqu64 ymm20, YMMWORD PTR [rdi+2720]
vpxorq ymm21, ymm21, ymm21
vmovdqu64 ymm7, YMMWORD PTR [rdi+3232]
vpsubq ymm20, ymm21, ymm20
vmovdqu64 YMMWORD PTR [rdi+3232], ymm18
vpternlogq ymm7, ymm16, ymm29, 216
vpternlogq ymm7, ymm20, ymm30, 216
vpternlogq ymm7, ymm18, ymm31, 216
vpternlogq ymm15, ymm16, ymm29, 216
vpternlogq ymm15, ymm18, ymm31, 216
call vg_p384_mul4_ifma
vmovdqu64 ymm28, YMMWORD PTR [r10+184]
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+208]
vmovdqu64 ymm31, YMMWORD PTR [r10+144]
vpermq ymm16, ymm0, 85
vpsubq ymm17, ymm0, ymm16
vpermq ymm18, ymm0, 170
vpaddq ymm19, ymm18, ymm18
vpsubq ymm17, ymm17, ymm19
vpermq ymm17, ymm17, 0
vpermq ymm20, ymm0, 255
vpxorq ymm19, ymm19, ymm19
vpsubq ymm19, ymm19, ymm17
vpternlogq ymm19, ymm20, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2496], ymm19
vpsubq ymm19, ymm18, ymm17
vpsubq ymm0, ymm17, ymm20
vpaddq ymm8, ymm17, ymm20
vpternlogq ymm8, ymm16, ymm28, 216
vpternlogq ymm8, ymm19, ymm29, 216
vpternlogq ymm8, ymm17, ymm31, 216
vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3008]
vpternlogq ymm0, ymm20, ymm29, 216
vpternlogq ymm0, ymm18, ymm28, 216
vpternlogq ymm0, ymm17, ymm31, 216
vpermq ymm16, ymm1, 85
vpsubq ymm17, ymm1, ymm16
vpermq ymm18, ymm1, 170
vpaddq ymm19, ymm18, ymm18
vpsubq ymm17, ymm17, ymm19
vpermq ymm17, ymm17, 0
vpermq ymm20, ymm1, 255
vpxorq ymm19, ymm19, ymm19
vpsubq ymm19, ymm19, ymm17
vpternlogq ymm19, ymm20, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2528], ymm19
vpsubq ymm19, ymm18, ymm17
vpsubq ymm1, ymm17, ymm20
vpaddq ymm9, ymm17, ymm20
vpternlogq ymm9, ymm16, ymm28, 216
vpternlogq ymm9, ymm19, ymm29, 216
vpternlogq ymm9, ymm17, ymm31, 216
vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3040]
vpternlogq ymm1, ymm20, ymm29, 216
vpternlogq ymm1, ymm18, ymm28, 216
vpternlogq ymm1, ymm17, ymm31, 216
vpermq ymm16, ymm2, 85
vpsubq ymm17, ymm2, ymm16
vpermq ymm18, ymm2, 170
vpaddq ymm19, ymm18, ymm18
vpsubq ymm17, ymm17, ymm19
vpermq ymm17, ymm17, 0
vpermq ymm20, ymm2, 255
vpxorq ymm19, ymm19, ymm19
vpsubq ymm19, ymm19, ymm17
vpternlogq ymm19, ymm20, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2560], ymm19
vpsubq ymm19, ymm18, ymm17
vpsubq ymm2, ymm17, ymm20
vpaddq ymm10, ymm17, ymm20
vpternlogq ymm10, ymm16, ymm28, 216
vpternlogq ymm10, ymm19, ymm29, 216
vpternlogq ymm10, ymm17, ymm31, 216
vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3072]
vpternlogq ymm2, ymm20, ymm29, 216
vpternlogq ymm2, ymm18, ymm28, 216
vpternlogq ymm2, ymm17, ymm31, 216
vpermq ymm16, ymm3, 85
vpsubq ymm17, ymm3, ymm16
vpermq ymm18, ymm3, 170
vpaddq ymm19, ymm18, ymm18
vpsubq ymm17, ymm17, ymm19
vpermq ymm17, ymm17, 0
vpermq ymm20, ymm3, 255
vpxorq ymm19, ymm19, ymm19
vpsubq ymm19, ymm19, ymm17
vpternlogq ymm19, ymm20, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2592], ymm19
vpsubq ymm19, ymm18, ymm17
vpsubq ymm3, ymm17, ymm20
vpaddq ymm11, ymm17, ymm20
vpternlogq ymm11, ymm16, ymm28, 216
vpternlogq ymm11, ymm19, ymm29, 216
vpternlogq ymm11, ymm17, ymm31, 216
vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3104]
vpternlogq ymm3, ymm20, ymm29, 216
vpternlogq ymm3, ymm18, ymm28, 216
vpternlogq ymm3, ymm17, ymm31, 216
vpermq ymm16, ymm4, 85
vpsubq ymm17, ymm4, ymm16
vpermq ymm18, ymm4, 170
vpaddq ymm19, ymm18, ymm18
vpsubq ymm17, ymm17, ymm19
vpermq ymm17, ymm17, 0
vpermq ymm20, ymm4, 255
vpxorq ymm19, ymm19, ymm19
vpsubq ymm19, ymm19, ymm17
vpternlogq ymm19, ymm20, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2624], ymm19
vpsubq ymm19, ymm18, ymm17
vpsubq ymm4, ymm17, ymm20
vpaddq ymm12, ymm17, ymm20
vpternlogq ymm12, ymm16, ymm28, 216
vpternlogq ymm12, ymm19, ymm29, 216
vpternlogq ymm12, ymm17, ymm31, 216
vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3136]
vpternlogq ymm4, ymm20, ymm29, 216
vpternlogq ymm4, ymm18, ymm28, 216
vpternlogq ymm4, ymm17, ymm31, 216
vpermq ymm16, ymm5, 85
vpsubq ymm17, ymm5, ymm16
vpermq ymm18, ymm5, 170
vpaddq ymm19, ymm18, ymm18
vpsubq ymm17, ymm17, ymm19
vpermq ymm17, ymm17, 0
vpermq ymm20, ymm5, 255
vpxorq ymm19, ymm19, ymm19
vpsubq ymm19, ymm19, ymm17
vpternlogq ymm19, ymm20, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2656], ymm19
vpsubq ymm19, ymm18, ymm17
vpsubq ymm5, ymm17, ymm20
vpaddq ymm13, ymm17, ymm20
vpternlogq ymm13, ymm16, ymm28, 216
vpternlogq ymm13, ymm19, ymm29, 216
vpternlogq ymm13, ymm17, ymm31, 216
vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3168]
vpternlogq ymm5, ymm20, ymm29, 216
vpternlogq ymm5, ymm18, ymm28, 216
vpternlogq ymm5, ymm17, ymm31, 216
vpermq ymm16, ymm6, 85
vpsubq ymm17, ymm6, ymm16
vpermq ymm18, ymm6, 170
vpaddq ymm19, ymm18, ymm18
vpsubq ymm17, ymm17, ymm19
vpermq ymm17, ymm17, 0
vpermq ymm20, ymm6, 255
vpxorq ymm19, ymm19, ymm19
vpsubq ymm19, ymm19, ymm17
vpternlogq ymm19, ymm20, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2688], ymm19
vpsubq ymm19, ymm18, ymm17
vpsubq ymm6, ymm17, ymm20
vpaddq ymm14, ymm17, ymm20
vpternlogq ymm14, ymm16, ymm28, 216
vpternlogq ymm14, ymm19, ymm29, 216
vpternlogq ymm14, ymm17, ymm31, 216
vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3200]
vpternlogq ymm6, ymm20, ymm29, 216
vpternlogq ymm6, ymm18, ymm28, 216
vpternlogq ymm6, ymm17, ymm31, 216
vpermq ymm16, ymm7, 85
vpsubq ymm17, ymm7, ymm16
vpermq ymm18, ymm7, 170
vpaddq ymm19, ymm18, ymm18
vpsubq ymm17, ymm17, ymm19
vpermq ymm17, ymm17, 0
vpermq ymm20, ymm7, 255
vpxorq ymm19, ymm19, ymm19
vpsubq ymm19, ymm19, ymm17
vpternlogq ymm19, ymm20, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2720], ymm19
vpsubq ymm19, ymm18, ymm17
vpsubq ymm7, ymm17, ymm20
vpaddq ymm15, ymm17, ymm20
vpternlogq ymm15, ymm16, ymm28, 216
vpternlogq ymm15, ymm19, ymm29, 216
vpternlogq ymm15, ymm17, ymm31, 216
vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3232]
vpternlogq ymm7, ymm20, ymm29, 216
vpternlogq ymm7, ymm18, ymm28, 216
vpternlogq ymm7, ymm17, ymm31, 216
call vg_p384_mul4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+208]
vmovdqu64 ymm31, YMMWORD PTR [r10+144]
vpermq ymm16, ymm0, 255
vpermq ymm17, ymm0, 85
vpsubq ymm17, ymm0, ymm17
vpermq ymm17, ymm17, 0
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3008]
vpandq ymm18, ymm18, ymm31
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm0, 170
vpaddq ymm20, ymm19, ymm19
vpaddq ymm19, ymm19, ymm20
vpaddq ymm19, ymm19, ymm19
vpternlogq ymm17, ymm19, ymm29, 216
vmovdqa64 ymm0, ymm17
vpternlogq ymm17, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2752], ymm17
vpermq ymm16, ymm1, 255
vpermq ymm17, ymm1, 85
vpsubq ymm17, ymm1, ymm17
vpermq ymm17, ymm17, 0
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3040]
vpandq ymm18, ymm18, ymm31
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm1, 170
vpaddq ymm20, ymm19, ymm19
vpaddq ymm19, ymm19, ymm20
vpaddq ymm19, ymm19, ymm19
vpternlogq ymm17, ymm19, ymm29, 216
vmovdqa64 ymm1, ymm17
vpternlogq ymm17, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2784], ymm17
vpermq ymm16, ymm2, 255
vpermq ymm17, ymm2, 85
vpsubq ymm17, ymm2, ymm17
vpermq ymm17, ymm17, 0
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3072]
vpandq ymm18, ymm18, ymm31
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm2, 170
vpaddq ymm20, ymm19, ymm19
vpaddq ymm19, ymm19, ymm20
vpaddq ymm19, ymm19, ymm19
vpternlogq ymm17, ymm19, ymm29, 216
vmovdqa64 ymm2, ymm17
vpternlogq ymm17, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2816], ymm17
vpermq ymm16, ymm3, 255
vpermq ymm17, ymm3, 85
vpsubq ymm17, ymm3, ymm17
vpermq ymm17, ymm17, 0
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3104]
vpandq ymm18, ymm18, ymm31
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm3, 170
vpaddq ymm20, ymm19, ymm19
vpaddq ymm19, ymm19, ymm20
vpaddq ymm19, ymm19, ymm19
vpternlogq ymm17, ymm19, ymm29, 216
vmovdqa64 ymm3, ymm17
vpternlogq ymm17, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2848], ymm17
vpermq ymm16, ymm4, 255
vpermq ymm17, ymm4, 85
vpsubq ymm17, ymm4, ymm17
vpermq ymm17, ymm17, 0
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3136]
vpandq ymm18, ymm18, ymm31
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm4, 170
vpaddq ymm20, ymm19, ymm19
vpaddq ymm19, ymm19, ymm20
vpaddq ymm19, ymm19, ymm19
vpternlogq ymm17, ymm19, ymm29, 216
vmovdqa64 ymm4, ymm17
vpternlogq ymm17, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2880], ymm17
vpermq ymm16, ymm5, 255
vpermq ymm17, ymm5, 85
vpsubq ymm17, ymm5, ymm17
vpermq ymm17, ymm17, 0
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3168]
vpandq ymm18, ymm18, ymm31
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm5, 170
vpaddq ymm20, ymm19, ymm19
vpaddq ymm19, ymm19, ymm20
vpaddq ymm19, ymm19, ymm19
vpternlogq ymm17, ymm19, ymm29, 216
vmovdqa64 ymm5, ymm17
vpternlogq ymm17, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2912], ymm17
vpermq ymm16, ymm6, 255
vpermq ymm17, ymm6, 85
vpsubq ymm17, ymm6, ymm17
vpermq ymm17, ymm17, 0
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3200]
vpandq ymm18, ymm18, ymm31
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm6, 170
vpaddq ymm20, ymm19, ymm19
vpaddq ymm19, ymm19, ymm20
vpaddq ymm19, ymm19, ymm19
vpternlogq ymm17, ymm19, ymm29, 216
vmovdqa64 ymm6, ymm17
vpternlogq ymm17, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2944], ymm17
vpermq ymm16, ymm7, 255
vpermq ymm17, ymm7, 85
vpsubq ymm17, ymm7, ymm17
vpermq ymm17, ymm17, 0
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+3232]
vpandq ymm18, ymm18, ymm31
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm7, 170
vpaddq ymm20, ymm19, ymm19
vpaddq ymm19, ymm19, ymm20
vpaddq ymm19, ymm19, ymm19
vpternlogq ymm17, ymm19, ymm29, 216
vmovdqa64 ymm7, ymm17
vpternlogq ymm17, ymm16, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2976], ymm17
jmp 21f
20:
xor eax, eax
mov QWORD PTR [rdi+2296], rax
mov QWORD PTR [rdi+2328], rax
mov QWORD PTR [rdi+2360], rax
mov QWORD PTR [rdi+2392], rax
mov QWORD PTR [rdi+2424], rax
mov QWORD PTR [rdi+2456], rax
mov QWORD PTR [rdi+2488], rax
mov eax, 1
mov QWORD PTR [rdi+2264], rax
vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
call vg_p384_sqr4_ifma
vmovdqu64 ymm28, YMMWORD PTR [r10+184]
vmovdqu64 ymm30, YMMWORD PTR [r10+208]
vmovdqu64 ymm31, YMMWORD PTR [r10+144]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vpermq ymm17, ymm16, 0
vpxorq ymm18, ymm18, ymm18
vpsubq ymm17, ymm18, ymm17
vpermq ymm19, ymm16, 255
vpternlogq ymm17, ymm19, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2496], ymm17
vpermq ymm20, ymm0, 0
vpsubq ymm18, ymm20, ymm19
vpaddq ymm17, ymm18, ymm18
vpaddq ymm18, ymm18, ymm17
vpaddq ymm18, ymm18, ymm18
vpermq ymm17, ymm16, 85
vpaddq ymm17, ymm17, ymm17
vpaddq ymm16, ymm17, ymm19
vpternlogq ymm18, ymm17, ymm28, 216
vpternlogq ymm18, ymm20, ymm30, 216
vpternlogq ymm18, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2752], ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vpermq ymm17, ymm16, 0
vpxorq ymm18, ymm18, ymm18
vpsubq ymm17, ymm18, ymm17
vpermq ymm19, ymm16, 255
vpternlogq ymm17, ymm19, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2528], ymm17
vpermq ymm20, ymm1, 0
vpsubq ymm18, ymm20, ymm19
vpaddq ymm17, ymm18, ymm18
vpaddq ymm18, ymm18, ymm17
vpaddq ymm18, ymm18, ymm18
vpermq ymm17, ymm16, 85
vpaddq ymm17, ymm17, ymm17
vpaddq ymm16, ymm17, ymm19
vpternlogq ymm18, ymm17, ymm28, 216
vpternlogq ymm18, ymm20, ymm30, 216
vpternlogq ymm18, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2784], ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vpermq ymm17, ymm16, 0
vpxorq ymm18, ymm18, ymm18
vpsubq ymm17, ymm18, ymm17
vpermq ymm19, ymm16, 255
vpternlogq ymm17, ymm19, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2560], ymm17
vpermq ymm20, ymm2, 0
vpsubq ymm18, ymm20, ymm19
vpaddq ymm17, ymm18, ymm18
vpaddq ymm18, ymm18, ymm17
vpaddq ymm18, ymm18, ymm18
vpermq ymm17, ymm16, 85
vpaddq ymm17, ymm17, ymm17
vpaddq ymm16, ymm17, ymm19
vpternlogq ymm18, ymm17, ymm28, 216
vpternlogq ymm18, ymm20, ymm30, 216
vpternlogq ymm18, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2816], ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vpermq ymm17, ymm16, 0
vpxorq ymm18, ymm18, ymm18
vpsubq ymm17, ymm18, ymm17
vpermq ymm19, ymm16, 255
vpternlogq ymm17, ymm19, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2592], ymm17
vpermq ymm20, ymm3, 0
vpsubq ymm18, ymm20, ymm19
vpaddq ymm17, ymm18, ymm18
vpaddq ymm18, ymm18, ymm17
vpaddq ymm18, ymm18, ymm18
vpermq ymm17, ymm16, 85
vpaddq ymm17, ymm17, ymm17
vpaddq ymm16, ymm17, ymm19
vpternlogq ymm18, ymm17, ymm28, 216
vpternlogq ymm18, ymm20, ymm30, 216
vpternlogq ymm18, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2848], ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vpermq ymm17, ymm16, 0
vpxorq ymm18, ymm18, ymm18
vpsubq ymm17, ymm18, ymm17
vpermq ymm19, ymm16, 255
vpternlogq ymm17, ymm19, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2624], ymm17
vpermq ymm20, ymm4, 0
vpsubq ymm18, ymm20, ymm19
vpaddq ymm17, ymm18, ymm18
vpaddq ymm18, ymm18, ymm17
vpaddq ymm18, ymm18, ymm18
vpermq ymm17, ymm16, 85
vpaddq ymm17, ymm17, ymm17
vpaddq ymm16, ymm17, ymm19
vpternlogq ymm18, ymm17, ymm28, 216
vpternlogq ymm18, ymm20, ymm30, 216
vpternlogq ymm18, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2880], ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vpermq ymm17, ymm16, 0
vpxorq ymm18, ymm18, ymm18
vpsubq ymm17, ymm18, ymm17
vpermq ymm19, ymm16, 255
vpternlogq ymm17, ymm19, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2656], ymm17
vpermq ymm20, ymm5, 0
vpsubq ymm18, ymm20, ymm19
vpaddq ymm17, ymm18, ymm18
vpaddq ymm18, ymm18, ymm17
vpaddq ymm18, ymm18, ymm18
vpermq ymm17, ymm16, 85
vpaddq ymm17, ymm17, ymm17
vpaddq ymm16, ymm17, ymm19
vpternlogq ymm18, ymm17, ymm28, 216
vpternlogq ymm18, ymm20, ymm30, 216
vpternlogq ymm18, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2912], ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vpermq ymm17, ymm16, 0
vpxorq ymm18, ymm18, ymm18
vpsubq ymm17, ymm18, ymm17
vpermq ymm19, ymm16, 255
vpternlogq ymm17, ymm19, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2688], ymm17
vpermq ymm20, ymm6, 0
vpsubq ymm18, ymm20, ymm19
vpaddq ymm17, ymm18, ymm18
vpaddq ymm18, ymm18, ymm17
vpaddq ymm18, ymm18, ymm18
vpermq ymm17, ymm16, 85
vpaddq ymm17, ymm17, ymm17
vpaddq ymm16, ymm17, ymm19
vpternlogq ymm18, ymm17, ymm28, 216
vpternlogq ymm18, ymm20, ymm30, 216
vpternlogq ymm18, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2944], ymm18
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vpermq ymm17, ymm16, 0
vpxorq ymm18, ymm18, ymm18
vpsubq ymm17, ymm18, ymm17
vpermq ymm19, ymm16, 255
vpternlogq ymm17, ymm19, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2720], ymm17
vpermq ymm20, ymm7, 0
vpsubq ymm18, ymm20, ymm19
vpaddq ymm17, ymm18, ymm18
vpaddq ymm18, ymm18, ymm17
vpaddq ymm18, ymm18, ymm18
vpermq ymm17, ymm16, 85
vpaddq ymm17, ymm17, ymm17
vpaddq ymm16, ymm17, ymm19
vpternlogq ymm18, ymm17, ymm28, 216
vpternlogq ymm18, ymm20, ymm30, 216
vpternlogq ymm18, ymm16, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2976], ymm18
mov r15d, 1
21:
vmovdqu64 ymm0, YMMWORD PTR [rdi+2752]
vpermq ymm0, ymm0, 212
vmovdqu64 ymm1, YMMWORD PTR [rdi+2784]
vpermq ymm1, ymm1, 212
vmovdqu64 ymm2, YMMWORD PTR [rdi+2816]
vpermq ymm2, ymm2, 212
vmovdqu64 ymm3, YMMWORD PTR [rdi+2848]
vpermq ymm3, ymm3, 212
vmovdqu64 ymm4, YMMWORD PTR [rdi+2880]
vpermq ymm4, ymm4, 212
vmovdqu64 ymm5, YMMWORD PTR [rdi+2912]
vpermq ymm5, ymm5, 212
vmovdqu64 ymm6, YMMWORD PTR [rdi+2944]
vpermq ymm6, ymm6, 212
vmovdqu64 ymm7, YMMWORD PTR [rdi+2976]
vpermq ymm7, ymm7, 212
ret
.p2align 6
.globl v2
v2:
lea rsp, [rsp-88]
mov r9, rsp
add r9, 8
cmp rdx, 48
jb 20f
movzx r10d, BYTE PTR [rsi]
mov BYTE PTR [r9], r10b
movzx r10d, BYTE PTR [rsi+1]
mov BYTE PTR [r9+1], r10b
movzx r10d, BYTE PTR [rsi+2]
mov BYTE PTR [r9+2], r10b
movzx r10d, BYTE PTR [rsi+3]
mov BYTE PTR [r9+3], r10b
movzx r10d, BYTE PTR [rsi+4]
mov BYTE PTR [r9+4], r10b
movzx r10d, BYTE PTR [rsi+5]
mov BYTE PTR [r9+5], r10b
movzx r10d, BYTE PTR [rsi+6]
mov BYTE PTR [r9+6], r10b
movzx r10d, BYTE PTR [rsi+7]
mov BYTE PTR [r9+7], r10b
movzx r10d, BYTE PTR [rsi+8]
mov BYTE PTR [r9+8], r10b
movzx r10d, BYTE PTR [rsi+9]
mov BYTE PTR [r9+9], r10b
movzx r10d, BYTE PTR [rsi+10]
mov BYTE PTR [r9+10], r10b
movzx r10d, BYTE PTR [rsi+11]
mov BYTE PTR [r9+11], r10b
movzx r10d, BYTE PTR [rsi+12]
mov BYTE PTR [r9+12], r10b
movzx r10d, BYTE PTR [rsi+13]
mov BYTE PTR [r9+13], r10b
movzx r10d, BYTE PTR [rsi+14]
mov BYTE PTR [r9+14], r10b
movzx r10d, BYTE PTR [rsi+15]
mov BYTE PTR [r9+15], r10b
movzx r10d, BYTE PTR [rsi+16]
mov BYTE PTR [r9+16], r10b
movzx r10d, BYTE PTR [rsi+17]
mov BYTE PTR [r9+17], r10b
movzx r10d, BYTE PTR [rsi+18]
mov BYTE PTR [r9+18], r10b
movzx r10d, BYTE PTR [rsi+19]
mov BYTE PTR [r9+19], r10b
movzx r10d, BYTE PTR [rsi+20]
mov BYTE PTR [r9+20], r10b
movzx r10d, BYTE PTR [rsi+21]
mov BYTE PTR [r9+21], r10b
movzx r10d, BYTE PTR [rsi+22]
mov BYTE PTR [r9+22], r10b
movzx r10d, BYTE PTR [rsi+23]
mov BYTE PTR [r9+23], r10b
movzx r10d, BYTE PTR [rsi+24]
mov BYTE PTR [r9+24], r10b
movzx r10d, BYTE PTR [rsi+25]
mov BYTE PTR [r9+25], r10b
movzx r10d, BYTE PTR [rsi+26]
mov BYTE PTR [r9+26], r10b
movzx r10d, BYTE PTR [rsi+27]
mov BYTE PTR [r9+27], r10b
movzx r10d, BYTE PTR [rsi+28]
mov BYTE PTR [r9+28], r10b
movzx r10d, BYTE PTR [rsi+29]
mov BYTE PTR [r9+29], r10b
movzx r10d, BYTE PTR [rsi+30]
mov BYTE PTR [r9+30], r10b
movzx r10d, BYTE PTR [rsi+31]
mov BYTE PTR [r9+31], r10b
movzx r10d, BYTE PTR [rsi+32]
mov BYTE PTR [r9+32], r10b
movzx r10d, BYTE PTR [rsi+33]
mov BYTE PTR [r9+33], r10b
movzx r10d, BYTE PTR [rsi+34]
mov BYTE PTR [r9+34], r10b
movzx r10d, BYTE PTR [rsi+35]
mov BYTE PTR [r9+35], r10b
movzx r10d, BYTE PTR [rsi+36]
mov BYTE PTR [r9+36], r10b
movzx r10d, BYTE PTR [rsi+37]
mov BYTE PTR [r9+37], r10b
movzx r10d, BYTE PTR [rsi+38]
mov BYTE PTR [r9+38], r10b
movzx r10d, BYTE PTR [rsi+39]
mov BYTE PTR [r9+39], r10b
movzx r10d, BYTE PTR [rsi+40]
mov BYTE PTR [r9+40], r10b
movzx r10d, BYTE PTR [rsi+41]
mov BYTE PTR [r9+41], r10b
movzx r10d, BYTE PTR [rsi+42]
mov BYTE PTR [r9+42], r10b
movzx r10d, BYTE PTR [rsi+43]
mov BYTE PTR [r9+43], r10b
movzx r10d, BYTE PTR [rsi+44]
mov BYTE PTR [r9+44], r10b
movzx r10d, BYTE PTR [rsi+45]
mov BYTE PTR [r9+45], r10b
movzx r10d, BYTE PTR [rsi+46]
mov BYTE PTR [r9+46], r10b
movzx r10d, BYTE PTR [rsi+47]
mov BYTE PTR [r9+47], r10b
jmp 21f
20:
xor r10d, r10d
mov BYTE PTR [r9], r10b
mov BYTE PTR [r9+1], r10b
mov BYTE PTR [r9+2], r10b
mov BYTE PTR [r9+3], r10b
mov BYTE PTR [r9+4], r10b
mov BYTE PTR [r9+5], r10b
mov BYTE PTR [r9+6], r10b
mov BYTE PTR [r9+7], r10b
mov BYTE PTR [r9+8], r10b
mov BYTE PTR [r9+9], r10b
mov BYTE PTR [r9+10], r10b
mov BYTE PTR [r9+11], r10b
mov BYTE PTR [r9+12], r10b
mov BYTE PTR [r9+13], r10b
mov BYTE PTR [r9+14], r10b
mov BYTE PTR [r9+15], r10b
mov BYTE PTR [r9+16], r10b
mov BYTE PTR [r9+17], r10b
mov BYTE PTR [r9+18], r10b
mov BYTE PTR [r9+19], r10b
mov BYTE PTR [r9+20], r10b
mov BYTE PTR [r9+21], r10b
mov BYTE PTR [r9+22], r10b
mov BYTE PTR [r9+23], r10b
mov BYTE PTR [r9+24], r10b
mov BYTE PTR [r9+25], r10b
mov BYTE PTR [r9+26], r10b
mov BYTE PTR [r9+27], r10b
mov BYTE PTR [r9+28], r10b
mov BYTE PTR [r9+29], r10b
mov BYTE PTR [r9+30], r10b
mov BYTE PTR [r9+31], r10b
mov BYTE PTR [r9+32], r10b
mov BYTE PTR [r9+33], r10b
mov BYTE PTR [r9+34], r10b
mov BYTE PTR [r9+35], r10b
mov BYTE PTR [r9+36], r10b
mov BYTE PTR [r9+37], r10b
mov BYTE PTR [r9+38], r10b
mov BYTE PTR [r9+39], r10b
mov BYTE PTR [r9+40], r10b
mov BYTE PTR [r9+41], r10b
mov BYTE PTR [r9+42], r10b
mov BYTE PTR [r9+43], r10b
mov BYTE PTR [r9+44], r10b
mov BYTE PTR [r9+45], r10b
mov BYTE PTR [r9+46], r10b
mov BYTE PTR [r9+47], r10b
mov BYTE PTR [r9+48], r10b
mov BYTE PTR [r9+49], r10b
mov BYTE PTR [r9+50], r10b
mov BYTE PTR [r9+51], r10b
mov BYTE PTR [r9+52], r10b
mov BYTE PTR [r9+53], r10b
mov BYTE PTR [r9+54], r10b
mov BYTE PTR [r9+55], r10b
mov BYTE PTR [r9+56], r10b
mov BYTE PTR [r9+57], r10b
mov BYTE PTR [r9+58], r10b
mov BYTE PTR [r9+59], r10b
mov BYTE PTR [r9+60], r10b
mov BYTE PTR [r9+61], r10b
mov BYTE PTR [r9+62], r10b
mov BYTE PTR [r9+63], r10b
mov BYTE PTR [r9+64], r10b
mov BYTE PTR [r9+65], r10b
mov BYTE PTR [r9+66], r10b
mov BYTE PTR [r9+67], r10b
mov BYTE PTR [r9+68], r10b
mov BYTE PTR [r9+69], r10b
mov BYTE PTR [r9+70], r10b
mov BYTE PTR [r9+71], r10b
mov r11, r9
add r11, 48
sub r11, rdx
test rdx, rdx
je 22f
23:
movzx r10d, BYTE PTR [rsi]
mov BYTE PTR [r11], r10b
add rsi, 1
add r11, 1
sub rdx, 1
jne 23b
22:
21:
mov rsi, r9
mov rdx, rcx
mov rcx, r8
mov r8, rcx
mov r9, rdi
mov rcx, rdx
mov r10, rdx
add r10, 48
mov rdx, rdi
add rdx, 1
call vg_p384_setup
mov rax, QWORD PTR [r10+40]
bswap rax
mov QWORD PTR [rdi+1504], rax
mov rax, QWORD PTR [r10+32]
bswap rax
mov QWORD PTR [rdi+1512], rax
mov rax, QWORD PTR [r10+24]
bswap rax
mov QWORD PTR [rdi+1520], rax
mov rax, QWORD PTR [r10+16]
bswap rax
mov QWORD PTR [rdi+1528], rax
mov rax, QWORD PTR [r10+8]
bswap rax
mov QWORD PTR [rdi+1536], rax
mov rax, QWORD PTR [r10]
bswap rax
mov QWORD PTR [rdi+1544], rax
call vg_p384_peer
call vg_p384_check_point_adx
call vg_ecdsa_p384_verify_scalars_adx
mov rax, QWORD PTR [rdi+112]
mov QWORD PTR [rdi+880], rax
mov rax, QWORD PTR [rdi+120]
mov QWORD PTR [rdi+888], rax
mov rax, QWORD PTR [rdi+128]
mov QWORD PTR [rdi+896], rax
mov rax, QWORD PTR [rdi+136]
mov QWORD PTR [rdi+904], rax
mov rax, QWORD PTR [rdi+144]
mov QWORD PTR [rdi+912], rax
mov rax, QWORD PTR [rdi+152]
mov QWORD PTR [rdi+920], rax
mov rax, QWORD PTR [rdi+1840]
mov QWORD PTR [rdi+928], rax
mov rax, QWORD PTR [rdi+1848]
mov QWORD PTR [rdi+936], rax
mov rax, QWORD PTR [rdi+1856]
mov QWORD PTR [rdi+944], rax
mov rax, QWORD PTR [rdi+1864]
mov QWORD PTR [rdi+952], rax
mov rax, QWORD PTR [rdi+1872]
mov QWORD PTR [rdi+960], rax
mov rax, QWORD PTR [rdi+1880]
mov QWORD PTR [rdi+968], rax
movabs rax, 7986114184663260229
mov QWORD PTR [rdi+4048], rax
movabs rax, -8603390074742768039
mov QWORD PTR [rdi+1504], rax
movabs rax, 8257649165167855453
mov QWORD PTR [rdi+1512], rax
movabs rax, -7845375356762332948
mov QWORD PTR [rdi+1520], rax
movabs rax, 1742953473180835428
mov QWORD PTR [rdi+1528], rax
movabs rax, 7658576042069995000
mov QWORD PTR [rdi+1536], rax
movabs rax, -9017383750916067680
mov QWORD PTR [rdi+1544], rax
call vg_inv6
call vg_ecdsa_p384_verify_uv_adx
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
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r12, rsi
mov esi, 784
mov edx, 2128
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
call vg_p384_consts_ifma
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
vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
call vg_p384_sqr4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+208]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2240]
vpermq ymm17, ymm0, 0
vpermq ymm18, ymm16, 255
vpsubq ymm17, ymm17, ymm18
vpaddq ymm18, ymm17, ymm17
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm0, 85
vmovdqa64 ymm8, ymm19
vpternlogq ymm8, ymm17, ymm30, 216
vpternlogq ymm19, ymm16, ymm29, 216
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqa64 ymm0, ymm19
vmovdqu64 YMMWORD PTR [rdi+3008], ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2272]
vpermq ymm17, ymm1, 0
vpermq ymm18, ymm16, 255
vpsubq ymm17, ymm17, ymm18
vpaddq ymm18, ymm17, ymm17
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm1, 85
vmovdqa64 ymm9, ymm19
vpternlogq ymm9, ymm17, ymm30, 216
vpternlogq ymm19, ymm16, ymm29, 216
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqa64 ymm1, ymm19
vmovdqu64 YMMWORD PTR [rdi+3040], ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2304]
vpermq ymm17, ymm2, 0
vpermq ymm18, ymm16, 255
vpsubq ymm17, ymm17, ymm18
vpaddq ymm18, ymm17, ymm17
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm2, 85
vmovdqa64 ymm10, ymm19
vpternlogq ymm10, ymm17, ymm30, 216
vpternlogq ymm19, ymm16, ymm29, 216
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqa64 ymm2, ymm19
vmovdqu64 YMMWORD PTR [rdi+3072], ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2336]
vpermq ymm17, ymm3, 0
vpermq ymm18, ymm16, 255
vpsubq ymm17, ymm17, ymm18
vpaddq ymm18, ymm17, ymm17
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm3, 85
vmovdqa64 ymm11, ymm19
vpternlogq ymm11, ymm17, ymm30, 216
vpternlogq ymm19, ymm16, ymm29, 216
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqa64 ymm3, ymm19
vmovdqu64 YMMWORD PTR [rdi+3104], ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2368]
vpermq ymm17, ymm4, 0
vpermq ymm18, ymm16, 255
vpsubq ymm17, ymm17, ymm18
vpaddq ymm18, ymm17, ymm17
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm4, 85
vmovdqa64 ymm12, ymm19
vpternlogq ymm12, ymm17, ymm30, 216
vpternlogq ymm19, ymm16, ymm29, 216
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqa64 ymm4, ymm19
vmovdqu64 YMMWORD PTR [rdi+3136], ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2400]
vpermq ymm17, ymm5, 0
vpermq ymm18, ymm16, 255
vpsubq ymm17, ymm17, ymm18
vpaddq ymm18, ymm17, ymm17
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm5, 85
vmovdqa64 ymm13, ymm19
vpternlogq ymm13, ymm17, ymm30, 216
vpternlogq ymm19, ymm16, ymm29, 216
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqa64 ymm5, ymm19
vmovdqu64 YMMWORD PTR [rdi+3168], ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2432]
vpermq ymm17, ymm6, 0
vpermq ymm18, ymm16, 255
vpsubq ymm17, ymm17, ymm18
vpaddq ymm18, ymm17, ymm17
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm6, 85
vmovdqa64 ymm14, ymm19
vpternlogq ymm14, ymm17, ymm30, 216
vpternlogq ymm19, ymm16, ymm29, 216
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqa64 ymm6, ymm19
vmovdqu64 YMMWORD PTR [rdi+3200], ymm17
vmovdqu64 ymm16, YMMWORD PTR [rdi+2464]
vpermq ymm17, ymm7, 0
vpermq ymm18, ymm16, 255
vpsubq ymm17, ymm17, ymm18
vpaddq ymm18, ymm17, ymm17
vpaddq ymm17, ymm17, ymm18
vpermq ymm19, ymm7, 85
vmovdqa64 ymm15, ymm19
vpternlogq ymm15, ymm17, ymm30, 216
vpternlogq ymm19, ymm16, ymm29, 216
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqa64 ymm7, ymm19
vmovdqu64 YMMWORD PTR [rdi+3232], ymm17
call vg_p384_mul4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+184]
vmovdqu64 ymm31, YMMWORD PTR [r10+208]
vpermq ymm16, ymm0, 0
vpsllq ymm17, ymm16, 2
vpermq ymm18, ymm0, 170
vpsubq ymm18, ymm18, ymm17
vpsubq ymm18, ymm18, ymm17
vpsubq ymm19, ymm18, ymm17
vpermq ymm20, ymm0, 85
vmovdqa64 ymm8, ymm19
vmovdqu64 ymm21, YMMWORD PTR [rdi+3008]
vpternlogq ymm19, ymm21, ymm29, 216
vmovdqa64 ymm0, ymm19
vpsllq ymm20, ymm20, 3
vpternlogq ymm20, ymm18, ymm30, 216
vpternlogq ymm20, ymm8, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2496], ymm20
vpermq ymm16, ymm1, 0
vpsllq ymm17, ymm16, 2
vpermq ymm18, ymm1, 170
vpsubq ymm18, ymm18, ymm17
vpsubq ymm18, ymm18, ymm17
vpsubq ymm19, ymm18, ymm17
vpermq ymm20, ymm1, 85
vmovdqa64 ymm9, ymm19
vmovdqu64 ymm21, YMMWORD PTR [rdi+3040]
vpternlogq ymm19, ymm21, ymm29, 216
vmovdqa64 ymm1, ymm19
vpsllq ymm20, ymm20, 3
vpternlogq ymm20, ymm18, ymm30, 216
vpternlogq ymm20, ymm9, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2528], ymm20
vpermq ymm16, ymm2, 0
vpsllq ymm17, ymm16, 2
vpermq ymm18, ymm2, 170
vpsubq ymm18, ymm18, ymm17
vpsubq ymm18, ymm18, ymm17
vpsubq ymm19, ymm18, ymm17
vpermq ymm20, ymm2, 85
vmovdqa64 ymm10, ymm19
vmovdqu64 ymm21, YMMWORD PTR [rdi+3072]
vpternlogq ymm19, ymm21, ymm29, 216
vmovdqa64 ymm2, ymm19
vpsllq ymm20, ymm20, 3
vpternlogq ymm20, ymm18, ymm30, 216
vpternlogq ymm20, ymm10, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2560], ymm20
vpermq ymm16, ymm3, 0
vpsllq ymm17, ymm16, 2
vpermq ymm18, ymm3, 170
vpsubq ymm18, ymm18, ymm17
vpsubq ymm18, ymm18, ymm17
vpsubq ymm19, ymm18, ymm17
vpermq ymm20, ymm3, 85
vmovdqa64 ymm11, ymm19
vmovdqu64 ymm21, YMMWORD PTR [rdi+3104]
vpternlogq ymm19, ymm21, ymm29, 216
vmovdqa64 ymm3, ymm19
vpsllq ymm20, ymm20, 3
vpternlogq ymm20, ymm18, ymm30, 216
vpternlogq ymm20, ymm11, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2592], ymm20
vpermq ymm16, ymm4, 0
vpsllq ymm17, ymm16, 2
vpermq ymm18, ymm4, 170
vpsubq ymm18, ymm18, ymm17
vpsubq ymm18, ymm18, ymm17
vpsubq ymm19, ymm18, ymm17
vpermq ymm20, ymm4, 85
vmovdqa64 ymm12, ymm19
vmovdqu64 ymm21, YMMWORD PTR [rdi+3136]
vpternlogq ymm19, ymm21, ymm29, 216
vmovdqa64 ymm4, ymm19
vpsllq ymm20, ymm20, 3
vpternlogq ymm20, ymm18, ymm30, 216
vpternlogq ymm20, ymm12, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2624], ymm20
vpermq ymm16, ymm5, 0
vpsllq ymm17, ymm16, 2
vpermq ymm18, ymm5, 170
vpsubq ymm18, ymm18, ymm17
vpsubq ymm18, ymm18, ymm17
vpsubq ymm19, ymm18, ymm17
vpermq ymm20, ymm5, 85
vmovdqa64 ymm13, ymm19
vmovdqu64 ymm21, YMMWORD PTR [rdi+3168]
vpternlogq ymm19, ymm21, ymm29, 216
vmovdqa64 ymm5, ymm19
vpsllq ymm20, ymm20, 3
vpternlogq ymm20, ymm18, ymm30, 216
vpternlogq ymm20, ymm13, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2656], ymm20
vpermq ymm16, ymm6, 0
vpsllq ymm17, ymm16, 2
vpermq ymm18, ymm6, 170
vpsubq ymm18, ymm18, ymm17
vpsubq ymm18, ymm18, ymm17
vpsubq ymm19, ymm18, ymm17
vpermq ymm20, ymm6, 85
vmovdqa64 ymm14, ymm19
vmovdqu64 ymm21, YMMWORD PTR [rdi+3200]
vpternlogq ymm19, ymm21, ymm29, 216
vmovdqa64 ymm6, ymm19
vpsllq ymm20, ymm20, 3
vpternlogq ymm20, ymm18, ymm30, 216
vpternlogq ymm20, ymm14, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2688], ymm20
vpermq ymm16, ymm7, 0
vpsllq ymm17, ymm16, 2
vpermq ymm18, ymm7, 170
vpsubq ymm18, ymm18, ymm17
vpsubq ymm18, ymm18, ymm17
vpsubq ymm19, ymm18, ymm17
vpermq ymm20, ymm7, 85
vmovdqa64 ymm15, ymm19
vmovdqu64 ymm21, YMMWORD PTR [rdi+3232]
vpternlogq ymm19, ymm21, ymm29, 216
vmovdqa64 ymm7, ymm19
vpsllq ymm20, ymm20, 3
vpternlogq ymm20, ymm18, ymm30, 216
vpternlogq ymm20, ymm15, ymm31, 216
vmovdqu64 YMMWORD PTR [rdi+2720], ymm20
call vg_p384_mul4_ifma
vmovdqu64 ymm28, YMMWORD PTR [r10+144]
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+184]
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vpermq ymm17, ymm0, 0
vpermq ymm18, ymm16, 0
vpaddq ymm19, ymm17, ymm18
vpxorq ymm8, ymm8, ymm8
vpsubq ymm19, ymm8, ymm19
vpsubq ymm8, ymm19, ymm18
vmovdqu64 YMMWORD PTR [rdi+2752], ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+2240]
vpermq ymm20, ymm20, 85
vpaddq ymm20, ymm20, ymm20
vpermq ymm17, ymm0, 85
vpermq ymm18, ymm16, 170
vpternlogq ymm16, ymm8, ymm29, 216
vpternlogq ymm16, ymm20, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2496], ymm16
vmovdqa64 ymm0, ymm16
vpternlogq ymm8, ymm17, ymm31, 216
vpternlogq ymm8, ymm18, ymm28, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
vpermq ymm17, ymm1, 0
vpermq ymm18, ymm16, 0
vpaddq ymm19, ymm17, ymm18
vpxorq ymm9, ymm9, ymm9
vpsubq ymm19, ymm9, ymm19
vpsubq ymm9, ymm19, ymm18
vmovdqu64 YMMWORD PTR [rdi+2784], ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+2272]
vpermq ymm20, ymm20, 85
vpaddq ymm20, ymm20, ymm20
vpermq ymm17, ymm1, 85
vpermq ymm18, ymm16, 170
vpternlogq ymm16, ymm9, ymm29, 216
vpternlogq ymm16, ymm20, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2528], ymm16
vmovdqa64 ymm1, ymm16
vpternlogq ymm9, ymm17, ymm31, 216
vpternlogq ymm9, ymm18, ymm28, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
vpermq ymm17, ymm2, 0
vpermq ymm18, ymm16, 0
vpaddq ymm19, ymm17, ymm18
vpxorq ymm10, ymm10, ymm10
vpsubq ymm19, ymm10, ymm19
vpsubq ymm10, ymm19, ymm18
vmovdqu64 YMMWORD PTR [rdi+2816], ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+2304]
vpermq ymm20, ymm20, 85
vpaddq ymm20, ymm20, ymm20
vpermq ymm17, ymm2, 85
vpermq ymm18, ymm16, 170
vpternlogq ymm16, ymm10, ymm29, 216
vpternlogq ymm16, ymm20, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2560], ymm16
vmovdqa64 ymm2, ymm16
vpternlogq ymm10, ymm17, ymm31, 216
vpternlogq ymm10, ymm18, ymm28, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
vpermq ymm17, ymm3, 0
vpermq ymm18, ymm16, 0
vpaddq ymm19, ymm17, ymm18
vpxorq ymm11, ymm11, ymm11
vpsubq ymm19, ymm11, ymm19
vpsubq ymm11, ymm19, ymm18
vmovdqu64 YMMWORD PTR [rdi+2848], ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+2336]
vpermq ymm20, ymm20, 85
vpaddq ymm20, ymm20, ymm20
vpermq ymm17, ymm3, 85
vpermq ymm18, ymm16, 170
vpternlogq ymm16, ymm11, ymm29, 216
vpternlogq ymm16, ymm20, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2592], ymm16
vmovdqa64 ymm3, ymm16
vpternlogq ymm11, ymm17, ymm31, 216
vpternlogq ymm11, ymm18, ymm28, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
vpermq ymm17, ymm4, 0
vpermq ymm18, ymm16, 0
vpaddq ymm19, ymm17, ymm18
vpxorq ymm12, ymm12, ymm12
vpsubq ymm19, ymm12, ymm19
vpsubq ymm12, ymm19, ymm18
vmovdqu64 YMMWORD PTR [rdi+2880], ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+2368]
vpermq ymm20, ymm20, 85
vpaddq ymm20, ymm20, ymm20
vpermq ymm17, ymm4, 85
vpermq ymm18, ymm16, 170
vpternlogq ymm16, ymm12, ymm29, 216
vpternlogq ymm16, ymm20, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2624], ymm16
vmovdqa64 ymm4, ymm16
vpternlogq ymm12, ymm17, ymm31, 216
vpternlogq ymm12, ymm18, ymm28, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
vpermq ymm17, ymm5, 0
vpermq ymm18, ymm16, 0
vpaddq ymm19, ymm17, ymm18
vpxorq ymm13, ymm13, ymm13
vpsubq ymm19, ymm13, ymm19
vpsubq ymm13, ymm19, ymm18
vmovdqu64 YMMWORD PTR [rdi+2912], ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+2400]
vpermq ymm20, ymm20, 85
vpaddq ymm20, ymm20, ymm20
vpermq ymm17, ymm5, 85
vpermq ymm18, ymm16, 170
vpternlogq ymm16, ymm13, ymm29, 216
vpternlogq ymm16, ymm20, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2656], ymm16
vmovdqa64 ymm5, ymm16
vpternlogq ymm13, ymm17, ymm31, 216
vpternlogq ymm13, ymm18, ymm28, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
vpermq ymm17, ymm6, 0
vpermq ymm18, ymm16, 0
vpaddq ymm19, ymm17, ymm18
vpxorq ymm14, ymm14, ymm14
vpsubq ymm19, ymm14, ymm19
vpsubq ymm14, ymm19, ymm18
vmovdqu64 YMMWORD PTR [rdi+2944], ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+2432]
vpermq ymm20, ymm20, 85
vpaddq ymm20, ymm20, ymm20
vpermq ymm17, ymm6, 85
vpermq ymm18, ymm16, 170
vpternlogq ymm16, ymm14, ymm29, 216
vpternlogq ymm16, ymm20, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2688], ymm16
vmovdqa64 ymm6, ymm16
vpternlogq ymm14, ymm17, ymm31, 216
vpternlogq ymm14, ymm18, ymm28, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
vpermq ymm17, ymm7, 0
vpermq ymm18, ymm16, 0
vpaddq ymm19, ymm17, ymm18
vpxorq ymm15, ymm15, ymm15
vpsubq ymm19, ymm15, ymm19
vpsubq ymm15, ymm19, ymm18
vmovdqu64 YMMWORD PTR [rdi+2976], ymm19
vmovdqu64 ymm20, YMMWORD PTR [rdi+2464]
vpermq ymm20, ymm20, 85
vpaddq ymm20, ymm20, ymm20
vpermq ymm17, ymm7, 85
vpermq ymm18, ymm16, 170
vpternlogq ymm16, ymm15, ymm29, 216
vpternlogq ymm16, ymm20, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2720], ymm16
vmovdqa64 ymm7, ymm16
vpternlogq ymm15, ymm17, ymm31, 216
vpternlogq ymm15, ymm18, ymm28, 216
xor ebx, ebx
24:
call vg_p384_mul4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+208]
vpermq ymm16, ymm0, 85
vpermq ymm17, ymm0, 170
vpermq ymm18, ymm0, 0
vpsubq ymm18, ymm18, ymm16
vpsubq ymm18, ymm18, ymm16
vpaddq ymm18, ymm18, ymm17
vpsubq ymm8, ymm16, ymm18
vpternlogq ymm0, ymm8, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+2496]
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vpermq ymm0, ymm19, 0
vmovdqu64 ymm20, YMMWORD PTR [rdi+2752]
vpternlogq ymm0, ymm20, ymm29, 216
vpternlogq ymm0, ymm8, ymm30, 216
vpternlogq ymm8, ymm17, ymm29, 216
vpternlogq ymm19, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3008], ymm19
vpermq ymm16, ymm1, 85
vpermq ymm17, ymm1, 170
vpermq ymm18, ymm1, 0
vpsubq ymm18, ymm18, ymm16
vpsubq ymm18, ymm18, ymm16
vpaddq ymm18, ymm18, ymm17
vpsubq ymm9, ymm16, ymm18
vpternlogq ymm1, ymm9, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+2528]
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vpermq ymm1, ymm19, 0
vmovdqu64 ymm20, YMMWORD PTR [rdi+2784]
vpternlogq ymm1, ymm20, ymm29, 216
vpternlogq ymm1, ymm9, ymm30, 216
vpternlogq ymm9, ymm17, ymm29, 216
vpternlogq ymm19, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3040], ymm19
vpermq ymm16, ymm2, 85
vpermq ymm17, ymm2, 170
vpermq ymm18, ymm2, 0
vpsubq ymm18, ymm18, ymm16
vpsubq ymm18, ymm18, ymm16
vpaddq ymm18, ymm18, ymm17
vpsubq ymm10, ymm16, ymm18
vpternlogq ymm2, ymm10, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+2560]
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vpermq ymm2, ymm19, 0
vmovdqu64 ymm20, YMMWORD PTR [rdi+2816]
vpternlogq ymm2, ymm20, ymm29, 216
vpternlogq ymm2, ymm10, ymm30, 216
vpternlogq ymm10, ymm17, ymm29, 216
vpternlogq ymm19, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3072], ymm19
vpermq ymm16, ymm3, 85
vpermq ymm17, ymm3, 170
vpermq ymm18, ymm3, 0
vpsubq ymm18, ymm18, ymm16
vpsubq ymm18, ymm18, ymm16
vpaddq ymm18, ymm18, ymm17
vpsubq ymm11, ymm16, ymm18
vpternlogq ymm3, ymm11, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+2592]
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vpermq ymm3, ymm19, 0
vmovdqu64 ymm20, YMMWORD PTR [rdi+2848]
vpternlogq ymm3, ymm20, ymm29, 216
vpternlogq ymm3, ymm11, ymm30, 216
vpternlogq ymm11, ymm17, ymm29, 216
vpternlogq ymm19, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3104], ymm19
vpermq ymm16, ymm4, 85
vpermq ymm17, ymm4, 170
vpermq ymm18, ymm4, 0
vpsubq ymm18, ymm18, ymm16
vpsubq ymm18, ymm18, ymm16
vpaddq ymm18, ymm18, ymm17
vpsubq ymm12, ymm16, ymm18
vpternlogq ymm4, ymm12, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+2624]
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vpermq ymm4, ymm19, 0
vmovdqu64 ymm20, YMMWORD PTR [rdi+2880]
vpternlogq ymm4, ymm20, ymm29, 216
vpternlogq ymm4, ymm12, ymm30, 216
vpternlogq ymm12, ymm17, ymm29, 216
vpternlogq ymm19, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3136], ymm19
vpermq ymm16, ymm5, 85
vpermq ymm17, ymm5, 170
vpermq ymm18, ymm5, 0
vpsubq ymm18, ymm18, ymm16
vpsubq ymm18, ymm18, ymm16
vpaddq ymm18, ymm18, ymm17
vpsubq ymm13, ymm16, ymm18
vpternlogq ymm5, ymm13, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+2656]
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vpermq ymm5, ymm19, 0
vmovdqu64 ymm20, YMMWORD PTR [rdi+2912]
vpternlogq ymm5, ymm20, ymm29, 216
vpternlogq ymm5, ymm13, ymm30, 216
vpternlogq ymm13, ymm17, ymm29, 216
vpternlogq ymm19, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3168], ymm19
vpermq ymm16, ymm6, 85
vpermq ymm17, ymm6, 170
vpermq ymm18, ymm6, 0
vpsubq ymm18, ymm18, ymm16
vpsubq ymm18, ymm18, ymm16
vpaddq ymm18, ymm18, ymm17
vpsubq ymm14, ymm16, ymm18
vpternlogq ymm6, ymm14, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+2688]
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vpermq ymm6, ymm19, 0
vmovdqu64 ymm20, YMMWORD PTR [rdi+2944]
vpternlogq ymm6, ymm20, ymm29, 216
vpternlogq ymm6, ymm14, ymm30, 216
vpternlogq ymm14, ymm17, ymm29, 216
vpternlogq ymm19, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3200], ymm19
vpermq ymm16, ymm7, 85
vpermq ymm17, ymm7, 170
vpermq ymm18, ymm7, 0
vpsubq ymm18, ymm18, ymm16
vpsubq ymm18, ymm18, ymm16
vpaddq ymm18, ymm18, ymm17
vpsubq ymm15, ymm16, ymm18
vpternlogq ymm7, ymm15, ymm30, 216
vmovdqu64 ymm19, YMMWORD PTR [rdi+2720]
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
vpermq ymm7, ymm19, 0
vmovdqu64 ymm20, YMMWORD PTR [rdi+2976]
vpternlogq ymm7, ymm20, ymm29, 216
vpternlogq ymm7, ymm15, ymm30, 216
vpternlogq ymm15, ymm17, ymm29, 216
vpternlogq ymm19, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+3232], ymm19
call vg_p384_mul4_ifma
vmovdqu64 ymm28, YMMWORD PTR [r10+144]
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+184]
vpermq ymm16, ymm0, 0
vpermq ymm17, ymm0, 85
vpermq ymm8, ymm0, 170
vpsubq ymm17, ymm17, ymm16
vpsubq ymm18, ymm16, ymm17
vmovdqu64 ymm19, YMMWORD PTR [rdi+3008]
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3008], ymm19
vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
vpternlogq ymm0, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vpermq ymm19, ymm0, 170
vpternlogq ymm8, ymm18, ymm29, 216
vpternlogq ymm8, ymm19, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2752], ymm16
vpermq ymm16, ymm1, 0
vpermq ymm17, ymm1, 85
vpermq ymm9, ymm1, 170
vpsubq ymm17, ymm17, ymm16
vpsubq ymm18, ymm16, ymm17
vmovdqu64 ymm19, YMMWORD PTR [rdi+3040]
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3040], ymm19
vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
vpternlogq ymm1, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vpermq ymm19, ymm1, 170
vpternlogq ymm9, ymm18, ymm29, 216
vpternlogq ymm9, ymm19, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2784], ymm16
vpermq ymm16, ymm2, 0
vpermq ymm17, ymm2, 85
vpermq ymm10, ymm2, 170
vpsubq ymm17, ymm17, ymm16
vpsubq ymm18, ymm16, ymm17
vmovdqu64 ymm19, YMMWORD PTR [rdi+3072]
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3072], ymm19
vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
vpternlogq ymm2, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vpermq ymm19, ymm2, 170
vpternlogq ymm10, ymm18, ymm29, 216
vpternlogq ymm10, ymm19, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2816], ymm16
vpermq ymm16, ymm3, 0
vpermq ymm17, ymm3, 85
vpermq ymm11, ymm3, 170
vpsubq ymm17, ymm17, ymm16
vpsubq ymm18, ymm16, ymm17
vmovdqu64 ymm19, YMMWORD PTR [rdi+3104]
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3104], ymm19
vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
vpternlogq ymm3, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vpermq ymm19, ymm3, 170
vpternlogq ymm11, ymm18, ymm29, 216
vpternlogq ymm11, ymm19, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2848], ymm16
vpermq ymm16, ymm4, 0
vpermq ymm17, ymm4, 85
vpermq ymm12, ymm4, 170
vpsubq ymm17, ymm17, ymm16
vpsubq ymm18, ymm16, ymm17
vmovdqu64 ymm19, YMMWORD PTR [rdi+3136]
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3136], ymm19
vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
vpternlogq ymm4, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vpermq ymm19, ymm4, 170
vpternlogq ymm12, ymm18, ymm29, 216
vpternlogq ymm12, ymm19, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2880], ymm16
vpermq ymm16, ymm5, 0
vpermq ymm17, ymm5, 85
vpermq ymm13, ymm5, 170
vpsubq ymm17, ymm17, ymm16
vpsubq ymm18, ymm16, ymm17
vmovdqu64 ymm19, YMMWORD PTR [rdi+3168]
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3168], ymm19
vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
vpternlogq ymm5, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vpermq ymm19, ymm5, 170
vpternlogq ymm13, ymm18, ymm29, 216
vpternlogq ymm13, ymm19, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2912], ymm16
vpermq ymm16, ymm6, 0
vpermq ymm17, ymm6, 85
vpermq ymm14, ymm6, 170
vpsubq ymm17, ymm17, ymm16
vpsubq ymm18, ymm16, ymm17
vmovdqu64 ymm19, YMMWORD PTR [rdi+3200]
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3200], ymm19
vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
vpternlogq ymm6, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vpermq ymm19, ymm6, 170
vpternlogq ymm14, ymm18, ymm29, 216
vpternlogq ymm14, ymm19, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2944], ymm16
vpermq ymm16, ymm7, 0
vpermq ymm17, ymm7, 85
vpermq ymm15, ymm7, 170
vpsubq ymm17, ymm17, ymm16
vpsubq ymm18, ymm16, ymm17
vmovdqu64 ymm19, YMMWORD PTR [rdi+3232]
vpternlogq ymm19, ymm17, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+3232], ymm19
vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
vpternlogq ymm7, ymm18, ymm29, 216
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
vpermq ymm19, ymm7, 170
vpternlogq ymm15, ymm18, ymm29, 216
vpternlogq ymm15, ymm19, ymm28, 216
vmovdqu64 YMMWORD PTR [rdi+2976], ymm16
mov rdx, rbx
shl rdx, 8
add rdx, rdi
add rdx, 4096
vmovdqu64 ymm22, YMMWORD PTR [rdi+3008]
vmovdqu64 YMMWORD PTR [rdx], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+3040]
vmovdqu64 YMMWORD PTR [rdx+32], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+3072]
vmovdqu64 YMMWORD PTR [rdx+64], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+3104]
vmovdqu64 YMMWORD PTR [rdx+96], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+3136]
vmovdqu64 YMMWORD PTR [rdx+128], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+3168]
vmovdqu64 YMMWORD PTR [rdx+160], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+3200]
vmovdqu64 YMMWORD PTR [rdx+192], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+3232]
vmovdqu64 YMMWORD PTR [rdx+224], ymm22
add rbx, 1
cmp rbx, 7
jne 24b
vmovdqu64 ymm0, YMMWORD PTR [rdi+2496]
vpermq ymm0, ymm0, 255
vmovdqu64 ymm1, YMMWORD PTR [rdi+2528]
vpermq ymm1, ymm1, 255
vmovdqu64 ymm2, YMMWORD PTR [rdi+2560]
vpermq ymm2, ymm2, 255
vmovdqu64 ymm3, YMMWORD PTR [rdi+2592]
vpermq ymm3, ymm3, 255
vmovdqu64 ymm4, YMMWORD PTR [rdi+2624]
vpermq ymm4, ymm4, 255
vmovdqu64 ymm5, YMMWORD PTR [rdi+2656]
vpermq ymm5, ymm5, 255
vmovdqu64 ymm6, YMMWORD PTR [rdi+2688]
vpermq ymm6, ymm6, 255
vmovdqu64 ymm7, YMMWORD PTR [rdi+2720]
vpermq ymm7, ymm7, 255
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
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], rax
mov QWORD PTR [rdi+848], r9
mov QWORD PTR [rdi+856], r10
mov QWORD PTR [rdi+864], rdx
mov QWORD PTR [rdi+872], r11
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+832], r8
mov QWORD PTR [rdi+840], r9
mov QWORD PTR [rdi+848], r10
mov QWORD PTR [rdi+856], r11
mov QWORD PTR [rdi+864], r12
mov QWORD PTR [rdi+872], r13
mov rax, QWORD PTR [rdi+3568]
mov QWORD PTR [rdi+3008], rax
mov rax, QWORD PTR [rdi+3576]
mov QWORD PTR [rdi+3016], rax
mov rax, QWORD PTR [rdi+3584]
mov QWORD PTR [rdi+3024], rax
mov rax, QWORD PTR [rdi+3592]
mov QWORD PTR [rdi+3032], rax
mov rax, QWORD PTR [rdi+3600]
mov QWORD PTR [rdi+3040], rax
mov rax, QWORD PTR [rdi+3608]
mov QWORD PTR [rdi+3048], rax
mov rax, QWORD PTR [rdi+3616]
mov QWORD PTR [rdi+3056], rax
mov rax, QWORD PTR [rdi+3624]
mov QWORD PTR [rdi+3064], rax
mov rax, QWORD PTR [rdi+3632]
mov QWORD PTR [rdi+3072], rax
mov rax, QWORD PTR [rdi+3640]
mov QWORD PTR [rdi+3080], rax
mov rax, QWORD PTR [rdi+3648]
mov QWORD PTR [rdi+3088], rax
mov rax, QWORD PTR [rdi+3656]
mov QWORD PTR [rdi+3096], rax
mov rax, QWORD PTR [rdi+3664]
mov QWORD PTR [rdi+3104], rax
mov rax, QWORD PTR [rdi+3672]
mov QWORD PTR [rdi+3112], rax
mov rax, QWORD PTR [rdi+3680]
mov QWORD PTR [rdi+3120], rax
mov rax, QWORD PTR [rdi+3688]
mov QWORD PTR [rdi+3128], rax
mov rax, QWORD PTR [rdi+3696]
mov QWORD PTR [rdi+3136], rax
mov rax, QWORD PTR [rdi+3704]
mov QWORD PTR [rdi+3144], rax
mov rax, QWORD PTR [rdi+3712]
mov QWORD PTR [rdi+3152], rax
mov rax, QWORD PTR [rdi+3720]
mov QWORD PTR [rdi+3160], rax
mov rax, QWORD PTR [rdi+3728]
mov QWORD PTR [rdi+3168], rax
mov rax, QWORD PTR [rdi+3736]
mov QWORD PTR [rdi+3176], rax
mov rax, QWORD PTR [rdi+3744]
mov QWORD PTR [rdi+3184], rax
mov rax, QWORD PTR [rdi+3752]
mov QWORD PTR [rdi+3192], rax
mov rax, QWORD PTR [rdi+3760]
mov QWORD PTR [rdi+3200], rax
mov rax, QWORD PTR [rdi+3768]
mov QWORD PTR [rdi+3208], rax
mov rax, QWORD PTR [rdi+3776]
mov QWORD PTR [rdi+3216], rax
mov rax, QWORD PTR [rdi+3784]
mov QWORD PTR [rdi+3224], rax
mov rax, QWORD PTR [rdi+3792]
mov QWORD PTR [rdi+3232], rax
mov rax, QWORD PTR [rdi+3800]
mov QWORD PTR [rdi+3240], rax
mov rax, QWORD PTR [rdi+3808]
mov QWORD PTR [rdi+3248], rax
mov rax, QWORD PTR [rdi+3816]
mov QWORD PTR [rdi+3256], rax
mov rax, QWORD PTR [rdi+3824]
mov QWORD PTR [rdi+3264], rax
mov rax, QWORD PTR [rdi+3832]
mov QWORD PTR [rdi+3272], rax
mov rax, QWORD PTR [rdi+3840]
mov QWORD PTR [rdi+3280], rax
mov rax, QWORD PTR [rdi+1504]
mov QWORD PTR [rdi+3288], rax
mov rax, QWORD PTR [rdi+1512]
mov QWORD PTR [rdi+3296], rax
mov rax, QWORD PTR [rdi+1520]
mov QWORD PTR [rdi+3304], rax
mov rax, QWORD PTR [rdi+1528]
mov QWORD PTR [rdi+3312], rax
mov rax, QWORD PTR [rdi+1536]
mov QWORD PTR [rdi+3320], rax
mov rax, QWORD PTR [rdi+1544]
mov QWORD PTR [rdi+3328], rax
mov rax, QWORD PTR [rdi+64]
mov QWORD PTR [rdi+880], rax
mov rax, QWORD PTR [rdi+72]
mov QWORD PTR [rdi+888], rax
mov rax, QWORD PTR [rdi+80]
mov QWORD PTR [rdi+896], rax
mov rax, QWORD PTR [rdi+88]
mov QWORD PTR [rdi+904], rax
mov rax, QWORD PTR [rdi+96]
mov QWORD PTR [rdi+912], rax
mov rax, QWORD PTR [rdi+104]
mov QWORD PTR [rdi+920], rax
mov rax, QWORD PTR [rdi+832]
mov QWORD PTR [rdi+928], rax
mov rax, QWORD PTR [rdi+840]
mov QWORD PTR [rdi+936], rax
mov rax, QWORD PTR [rdi+848]
mov QWORD PTR [rdi+944], rax
mov rax, QWORD PTR [rdi+856]
mov QWORD PTR [rdi+952], rax
mov rax, QWORD PTR [rdi+864]
mov QWORD PTR [rdi+960], rax
mov rax, QWORD PTR [rdi+872]
mov QWORD PTR [rdi+968], rax
movabs rax, 4294967297
mov QWORD PTR [rdi+4048], rax
xor eax, eax
mov QWORD PTR [rdi+1504], rax
movabs rax, -17592186042368
mov QWORD PTR [rdi+1512], rax
movabs rax, 17592186046463
mov QWORD PTR [rdi+1520], rax
movabs rax, -17592186044416
mov QWORD PTR [rdi+1528], rax
movabs rax, 17592186046463
mov QWORD PTR [rdi+1536], rax
mov eax, 2048
mov QWORD PTR [rdi+1544], rax
call vg_inv6
mov rax, QWORD PTR [rdi+1456]
mov QWORD PTR [rdi+7936], rax
mov rax, QWORD PTR [rdi+1464]
mov QWORD PTR [rdi+7944], rax
mov rax, QWORD PTR [rdi+1472]
mov QWORD PTR [rdi+7952], rax
mov rax, QWORD PTR [rdi+1480]
mov QWORD PTR [rdi+7960], rax
mov rax, QWORD PTR [rdi+1488]
mov QWORD PTR [rdi+7968], rax
mov rax, QWORD PTR [rdi+1496]
mov QWORD PTR [rdi+7976], rax
mov rax, QWORD PTR [rdi+3288]
mov QWORD PTR [rdi+1504], rax
mov rax, QWORD PTR [rdi+3296]
mov QWORD PTR [rdi+1512], rax
mov rax, QWORD PTR [rdi+3304]
mov QWORD PTR [rdi+1520], rax
mov rax, QWORD PTR [rdi+3312]
mov QWORD PTR [rdi+1528], rax
mov rax, QWORD PTR [rdi+3320]
mov QWORD PTR [rdi+1536], rax
mov rax, QWORD PTR [rdi+3328]
mov QWORD PTR [rdi+1544], rax
mov rax, QWORD PTR [rdi+3008]
mov QWORD PTR [rdi+3568], rax
mov rax, QWORD PTR [rdi+3016]
mov QWORD PTR [rdi+3576], rax
mov rax, QWORD PTR [rdi+3024]
mov QWORD PTR [rdi+3584], rax
mov rax, QWORD PTR [rdi+3032]
mov QWORD PTR [rdi+3592], rax
mov rax, QWORD PTR [rdi+3040]
mov QWORD PTR [rdi+3600], rax
mov rax, QWORD PTR [rdi+3048]
mov QWORD PTR [rdi+3608], rax
mov rax, QWORD PTR [rdi+3056]
mov QWORD PTR [rdi+3616], rax
mov rax, QWORD PTR [rdi+3064]
mov QWORD PTR [rdi+3624], rax
mov rax, QWORD PTR [rdi+3072]
mov QWORD PTR [rdi+3632], rax
mov rax, QWORD PTR [rdi+3080]
mov QWORD PTR [rdi+3640], rax
mov rax, QWORD PTR [rdi+3088]
mov QWORD PTR [rdi+3648], rax
mov rax, QWORD PTR [rdi+3096]
mov QWORD PTR [rdi+3656], rax
mov rax, QWORD PTR [rdi+3104]
mov QWORD PTR [rdi+3664], rax
mov rax, QWORD PTR [rdi+3112]
mov QWORD PTR [rdi+3672], rax
mov rax, QWORD PTR [rdi+3120]
mov QWORD PTR [rdi+3680], rax
mov rax, QWORD PTR [rdi+3128]
mov QWORD PTR [rdi+3688], rax
mov rax, QWORD PTR [rdi+3136]
mov QWORD PTR [rdi+3696], rax
mov rax, QWORD PTR [rdi+3144]
mov QWORD PTR [rdi+3704], rax
mov rax, QWORD PTR [rdi+3152]
mov QWORD PTR [rdi+3712], rax
mov rax, QWORD PTR [rdi+3160]
mov QWORD PTR [rdi+3720], rax
mov rax, QWORD PTR [rdi+3168]
mov QWORD PTR [rdi+3728], rax
mov rax, QWORD PTR [rdi+3176]
mov QWORD PTR [rdi+3736], rax
mov rax, QWORD PTR [rdi+3184]
mov QWORD PTR [rdi+3744], rax
mov rax, QWORD PTR [rdi+3192]
mov QWORD PTR [rdi+3752], rax
mov rax, QWORD PTR [rdi+3200]
mov QWORD PTR [rdi+3760], rax
mov rax, QWORD PTR [rdi+3208]
mov QWORD PTR [rdi+3768], rax
mov rax, QWORD PTR [rdi+3216]
mov QWORD PTR [rdi+3776], rax
mov rax, QWORD PTR [rdi+3224]
mov QWORD PTR [rdi+3784], rax
mov rax, QWORD PTR [rdi+3232]
mov QWORD PTR [rdi+3792], rax
mov rax, QWORD PTR [rdi+3240]
mov QWORD PTR [rdi+3800], rax
mov rax, QWORD PTR [rdi+3248]
mov QWORD PTR [rdi+3808], rax
mov rax, QWORD PTR [rdi+3256]
mov QWORD PTR [rdi+3816], rax
mov rax, QWORD PTR [rdi+3264]
mov QWORD PTR [rdi+3824], rax
mov rax, QWORD PTR [rdi+3272]
mov QWORD PTR [rdi+3832], rax
mov rax, QWORD PTR [rdi+3280]
mov QWORD PTR [rdi+3840], rax
movabs rax, -133143986170
mov QWORD PTR [rdi+928], rax
movabs rax, -85899345960
mov QWORD PTR [rdi+936], rax
movabs rax, -17179869187
mov QWORD PTR [rdi+944], rax
movabs rax, -12884901894
mov QWORD PTR [rdi+952], rax
movabs rax, 51539607554
mov QWORD PTR [rdi+960], rax
movabs rax, 85899345940
mov QWORD PTR [rdi+968], rax
mov r12, rsi
mov esi, 7936
mov edx, 7936
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
call vg_p384_consts_ifma
mov r9, -1
shr r9, 16
mov rax, QWORD PTR [rdi+7936]
mov rcx, QWORD PTR [rdi+7944]
mov rdx, QWORD PTR [rdi+7952]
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
mov rax, QWORD PTR [rdi+7960]
mov rcx, QWORD PTR [rdi+7968]
mov rdx, QWORD PTR [rdi+7976]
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
mov ebx, 7
25:
sub rbx, 1
mov r10, rdi
add r10, 3296
mov rdx, rbx
shl rdx, 8
add rdx, rdi
add rdx, 4096
vmovdqu64 ymm22, YMMWORD PTR [rdx]
vmovdqu64 YMMWORD PTR [rdi+3008], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdx+32]
vmovdqu64 YMMWORD PTR [rdi+3040], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdx+64]
vmovdqu64 YMMWORD PTR [rdi+3072], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdx+96]
vmovdqu64 YMMWORD PTR [rdi+3104], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdx+128]
vmovdqu64 YMMWORD PTR [rdi+3136], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdx+160]
vmovdqu64 YMMWORD PTR [rdi+3168], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdx+192]
vmovdqu64 YMMWORD PTR [rdi+3200], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdx+224]
vmovdqu64 YMMWORD PTR [rdi+3232], ymm22
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm0, YMMWORD PTR [rdi+2240]
vpermq ymm0, ymm0, 0
vmovdqu64 ymm8, YMMWORD PTR [rdi+3008]
vpternlogq ymm8, ymm0, ymm29, 216
vmovdqu64 ymm1, YMMWORD PTR [rdi+2272]
vpermq ymm1, ymm1, 0
vmovdqu64 ymm9, YMMWORD PTR [rdi+3040]
vpternlogq ymm9, ymm1, ymm29, 216
vmovdqu64 ymm2, YMMWORD PTR [rdi+2304]
vpermq ymm2, ymm2, 0
vmovdqu64 ymm10, YMMWORD PTR [rdi+3072]
vpternlogq ymm10, ymm2, ymm29, 216
vmovdqu64 ymm3, YMMWORD PTR [rdi+2336]
vpermq ymm3, ymm3, 0
vmovdqu64 ymm11, YMMWORD PTR [rdi+3104]
vpternlogq ymm11, ymm3, ymm29, 216
vmovdqu64 ymm4, YMMWORD PTR [rdi+2368]
vpermq ymm4, ymm4, 0
vmovdqu64 ymm12, YMMWORD PTR [rdi+3136]
vpternlogq ymm12, ymm4, ymm29, 216
vmovdqu64 ymm5, YMMWORD PTR [rdi+2400]
vpermq ymm5, ymm5, 0
vmovdqu64 ymm13, YMMWORD PTR [rdi+3168]
vpternlogq ymm13, ymm5, ymm29, 216
vmovdqu64 ymm6, YMMWORD PTR [rdi+2432]
vpermq ymm6, ymm6, 0
vmovdqu64 ymm14, YMMWORD PTR [rdi+3200]
vpternlogq ymm14, ymm6, ymm29, 216
vmovdqu64 ymm7, YMMWORD PTR [rdi+2464]
vpermq ymm7, ymm7, 0
vmovdqu64 ymm15, YMMWORD PTR [rdi+3232]
vpternlogq ymm15, ymm7, ymm29, 216
call vg_p384_mul4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vpermq ymm16, ymm0, 170
vmovdqu64 YMMWORD PTR [rdi+2240], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rdi+3008]
vpermq ymm8, ymm0, 0
vpternlogq ymm0, ymm17, ymm29, 216
vpermq ymm16, ymm1, 170
vmovdqu64 YMMWORD PTR [rdi+2272], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rdi+3040]
vpermq ymm9, ymm1, 0
vpternlogq ymm1, ymm17, ymm29, 216
vpermq ymm16, ymm2, 170
vmovdqu64 YMMWORD PTR [rdi+2304], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rdi+3072]
vpermq ymm10, ymm2, 0
vpternlogq ymm2, ymm17, ymm29, 216
vpermq ymm16, ymm3, 170
vmovdqu64 YMMWORD PTR [rdi+2336], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rdi+3104]
vpermq ymm11, ymm3, 0
vpternlogq ymm3, ymm17, ymm29, 216
vpermq ymm16, ymm4, 170
vmovdqu64 YMMWORD PTR [rdi+2368], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rdi+3136]
vpermq ymm12, ymm4, 0
vpternlogq ymm4, ymm17, ymm29, 216
vpermq ymm16, ymm5, 170
vmovdqu64 YMMWORD PTR [rdi+2400], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rdi+3168]
vpermq ymm13, ymm5, 0
vpternlogq ymm5, ymm17, ymm29, 216
vpermq ymm16, ymm6, 170
vmovdqu64 YMMWORD PTR [rdi+2432], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rdi+3200]
vpermq ymm14, ymm6, 0
vpternlogq ymm6, ymm17, ymm29, 216
vpermq ymm16, ymm7, 170
vmovdqu64 YMMWORD PTR [rdi+2464], ymm16
vmovdqu64 ymm17, YMMWORD PTR [rdi+3232]
vpermq ymm15, ymm7, 0
vpternlogq ymm7, ymm17, ymm29, 216
call vg_p384_mul4_ifma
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
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], rax
mov QWORD PTR [rdi+896], r9
mov QWORD PTR [rdi+904], r10
mov QWORD PTR [rdi+912], rdx
mov QWORD PTR [rdi+920], r11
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
add r8, QWORD PTR [rdi+880]
adc r9, QWORD PTR [rdi+888]
adc r10, QWORD PTR [rdi+896]
adc r11, QWORD PTR [rdi+904]
adc r12, QWORD PTR [rdi+912]
adc r13, QWORD PTR [rdi+920]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+880], r8
mov QWORD PTR [rdi+888], r9
mov QWORD PTR [rdi+896], r10
mov QWORD PTR [rdi+904], r11
mov QWORD PTR [rdi+912], r12
mov QWORD PTR [rdi+920], r13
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
mov QWORD PTR [rdi+928], r8
mov QWORD PTR [rdi+936], rax
mov QWORD PTR [rdi+944], r9
mov QWORD PTR [rdi+952], r10
mov QWORD PTR [rdi+960], rdx
mov QWORD PTR [rdi+968], r11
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
add r8, QWORD PTR [rdi+928]
adc r9, QWORD PTR [rdi+936]
adc r10, QWORD PTR [rdi+944]
adc r11, QWORD PTR [rdi+952]
adc r12, QWORD PTR [rdi+960]
adc r13, QWORD PTR [rdi+968]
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
adc r11, rax
adc r12, rax
adc r13, rax
mov QWORD PTR [rdi+928], r8
mov QWORD PTR [rdi+936], r9
mov QWORD PTR [rdi+944], r10
mov QWORD PTR [rdi+952], r11
mov QWORD PTR [rdi+960], r12
mov QWORD PTR [rdi+968], r13
mov rdx, rbx
shl rdx, 8
mov rax, rbx
shl rax, 4
sub rdx, rax
add rdx, rdi
add rdx, 4336
mov rax, QWORD PTR [rdi+880]
mov QWORD PTR [rdx], rax
mov rax, QWORD PTR [rdi+888]
mov QWORD PTR [rdx+8], rax
mov rax, QWORD PTR [rdi+896]
mov QWORD PTR [rdx+16], rax
mov rax, QWORD PTR [rdi+904]
mov QWORD PTR [rdx+24], rax
mov rax, QWORD PTR [rdi+912]
mov QWORD PTR [rdx+32], rax
mov rax, QWORD PTR [rdi+920]
mov QWORD PTR [rdx+40], rax
mov rax, QWORD PTR [rdi+928]
mov QWORD PTR [rdx+48], rax
mov rax, QWORD PTR [rdi+936]
mov QWORD PTR [rdx+56], rax
mov rax, QWORD PTR [rdi+944]
mov QWORD PTR [rdx+64], rax
mov rax, QWORD PTR [rdi+952]
mov QWORD PTR [rdx+72], rax
mov rax, QWORD PTR [rdi+960]
mov QWORD PTR [rdx+80], rax
mov rax, QWORD PTR [rdi+968]
mov QWORD PTR [rdx+88], rax
test rbx, rbx
jne 25b
mov rax, QWORD PTR [rdi+736]
mov QWORD PTR [rdi+4096], rax
mov rax, QWORD PTR [rdi+744]
mov QWORD PTR [rdi+4104], rax
mov rax, QWORD PTR [rdi+752]
mov QWORD PTR [rdi+4112], rax
mov rax, QWORD PTR [rdi+760]
mov QWORD PTR [rdi+4120], rax
mov rax, QWORD PTR [rdi+768]
mov QWORD PTR [rdi+4128], rax
mov rax, QWORD PTR [rdi+776]
mov QWORD PTR [rdi+4136], rax
mov rax, QWORD PTR [rdi+784]
mov QWORD PTR [rdi+4144], rax
mov rax, QWORD PTR [rdi+792]
mov QWORD PTR [rdi+4152], rax
mov rax, QWORD PTR [rdi+800]
mov QWORD PTR [rdi+4160], rax
mov rax, QWORD PTR [rdi+808]
mov QWORD PTR [rdi+4168], rax
mov rax, QWORD PTR [rdi+816]
mov QWORD PTR [rdi+4176], rax
mov rax, QWORD PTR [rdi+824]
mov QWORD PTR [rdi+4184], rax
mov r8, QWORD PTR [rdi+1696]
mov r9, QWORD PTR [rdi+1704]
mov r10, QWORD PTR [rdi+1712]
mov r11, QWORD PTR [rdi+1720]
mov r12, QWORD PTR [rdi+1728]
mov r13, QWORD PTR [rdi+1736]
xor r14d, r14d
xor ebx, ebx
xor eax, eax
mov QWORD PTR [rdi+6400], rax
mov QWORD PTR [rdi+6408], rax
mov QWORD PTR [rdi+6416], rax
mov QWORD PTR [rdi+6424], rax
mov QWORD PTR [rdi+6432], rax
mov QWORD PTR [rdi+6440], rax
mov QWORD PTR [rdi+6448], rax
mov QWORD PTR [rdi+6456], rax
mov QWORD PTR [rdi+6464], rax
mov QWORD PTR [rdi+6472], rax
mov QWORD PTR [rdi+6480], rax
mov QWORD PTR [rdi+6488], rax
mov QWORD PTR [rdi+6496], rax
mov QWORD PTR [rdi+6504], rax
mov QWORD PTR [rdi+6512], rax
mov QWORD PTR [rdi+6520], rax
mov QWORD PTR [rdi+6528], rax
mov QWORD PTR [rdi+6536], rax
mov QWORD PTR [rdi+6544], rax
mov QWORD PTR [rdi+6552], rax
mov QWORD PTR [rdi+6560], rax
mov QWORD PTR [rdi+6568], rax
mov QWORD PTR [rdi+6576], rax
mov QWORD PTR [rdi+6584], rax
mov QWORD PTR [rdi+6592], rax
mov QWORD PTR [rdi+6600], rax
mov QWORD PTR [rdi+6608], rax
mov QWORD PTR [rdi+6616], rax
mov QWORD PTR [rdi+6624], rax
mov QWORD PTR [rdi+6632], rax
mov QWORD PTR [rdi+6640], rax
mov QWORD PTR [rdi+6648], rax
mov QWORD PTR [rdi+6656], rax
mov QWORD PTR [rdi+6664], rax
mov QWORD PTR [rdi+6672], rax
mov QWORD PTR [rdi+6680], rax
mov QWORD PTR [rdi+6688], rax
mov QWORD PTR [rdi+6696], rax
mov QWORD PTR [rdi+6704], rax
mov QWORD PTR [rdi+6712], rax
mov QWORD PTR [rdi+6720], rax
mov QWORD PTR [rdi+6728], rax
mov QWORD PTR [rdi+6736], rax
mov QWORD PTR [rdi+6744], rax
mov QWORD PTR [rdi+6752], rax
mov QWORD PTR [rdi+6760], rax
mov QWORD PTR [rdi+6768], rax
mov QWORD PTR [rdi+6776], rax
mov QWORD PTR [rdi+6784], rax
mov QWORD PTR [rdi+6792], rax
mov QWORD PTR [rdi+6800], rax
mov QWORD PTR [rdi+6808], rax
mov QWORD PTR [rdi+6816], rax
mov QWORD PTR [rdi+6824], rax
mov QWORD PTR [rdi+6832], rax
mov QWORD PTR [rdi+6840], rax
mov QWORD PTR [rdi+6848], rax
mov QWORD PTR [rdi+6856], rax
mov QWORD PTR [rdi+6864], rax
mov QWORD PTR [rdi+6872], rax
mov QWORD PTR [rdi+6880], rax
mov QWORD PTR [rdi+6888], rax
mov QWORD PTR [rdi+6896], rax
mov QWORD PTR [rdi+6904], rax
mov QWORD PTR [rdi+6912], rax
mov QWORD PTR [rdi+6920], rax
mov QWORD PTR [rdi+6928], rax
mov QWORD PTR [rdi+6936], rax
mov QWORD PTR [rdi+6944], rax
mov QWORD PTR [rdi+6952], rax
mov QWORD PTR [rdi+6960], rax
mov QWORD PTR [rdi+6968], rax
mov QWORD PTR [rdi+6976], rax
mov QWORD PTR [rdi+6984], rax
mov QWORD PTR [rdi+6992], rax
mov QWORD PTR [rdi+7000], rax
mov QWORD PTR [rdi+7008], rax
mov QWORD PTR [rdi+7016], rax
mov QWORD PTR [rdi+7024], rax
mov QWORD PTR [rdi+7032], rax
mov QWORD PTR [rdi+7040], rax
mov QWORD PTR [rdi+7048], rax
mov QWORD PTR [rdi+7056], rax
mov QWORD PTR [rdi+7064], rax
mov QWORD PTR [rdi+7072], rax
mov QWORD PTR [rdi+7080], rax
mov QWORD PTR [rdi+7088], rax
mov QWORD PTR [rdi+7096], rax
mov QWORD PTR [rdi+7104], rax
mov QWORD PTR [rdi+7112], rax
mov QWORD PTR [rdi+7120], rax
mov QWORD PTR [rdi+7128], rax
mov QWORD PTR [rdi+7136], rax
mov QWORD PTR [rdi+7144], rax
mov QWORD PTR [rdi+7152], rax
mov QWORD PTR [rdi+7160], rax
mov QWORD PTR [rdi+7168], rax
26:
mov rcx, r8
and rcx, 1
test rcx, rcx
je 27f
mov rcx, r8
and rcx, 511
cmp rcx, 256
jb 29f
sub rcx, 512
29:
mov rax, rcx
shr rax, 63
xor edx, edx
sub rdx, rax
sub r8, rcx
sbb r9, rdx
sbb r10, rdx
sbb r11, rdx
sbb r12, rdx
sbb r13, rdx
sbb r14, rdx
mov WORD PTR [rdi+rbx*2+6400], cx
shr r8, 9
mov rax, r9
shl rax, 55
or r8, rax
shr r9, 9
mov rax, r10
shl rax, 55
or r9, rax
shr r10, 9
mov rax, r11
shl rax, 55
or r10, rax
shr r11, 9
mov rax, r12
shl rax, 55
or r11, rax
shr r12, 9
mov rax, r13
shl rax, 55
or r12, rax
shr r13, 9
mov rax, r14
shl rax, 55
or r13, rax
shr r14, 9
add rbx, 9
jmp 28f
27:
shr r8, 1
mov rax, r9
shl rax, 63
or r8, rax
shr r9, 1
mov rax, r10
shl rax, 63
or r9, rax
shr r10, 1
mov rax, r11
shl rax, 63
or r10, rax
shr r11, 1
mov rax, r12
shl rax, 63
or r11, rax
shr r12, 1
mov rax, r13
shl rax, 63
or r12, rax
shr r13, 1
mov rax, r14
shl rax, 63
or r13, rax
shr r14, 1
add rbx, 1
28:
cmp rbx, 385
jb 26b
mov r8, QWORD PTR [rdi+1744]
mov r9, QWORD PTR [rdi+1752]
mov r10, QWORD PTR [rdi+1760]
mov r11, QWORD PTR [rdi+1768]
mov r12, QWORD PTR [rdi+1776]
mov r13, QWORD PTR [rdi+1784]
xor r14d, r14d
xor ebx, ebx
xor eax, eax
mov QWORD PTR [rdi+3568], rax
mov QWORD PTR [rdi+3576], rax
mov QWORD PTR [rdi+3584], rax
mov QWORD PTR [rdi+3592], rax
mov QWORD PTR [rdi+3600], rax
mov QWORD PTR [rdi+3608], rax
mov QWORD PTR [rdi+3616], rax
mov QWORD PTR [rdi+3624], rax
mov QWORD PTR [rdi+3632], rax
mov QWORD PTR [rdi+3640], rax
mov QWORD PTR [rdi+3648], rax
mov QWORD PTR [rdi+3656], rax
mov QWORD PTR [rdi+3664], rax
mov QWORD PTR [rdi+3672], rax
mov QWORD PTR [rdi+3680], rax
mov QWORD PTR [rdi+3688], rax
mov QWORD PTR [rdi+3696], rax
mov QWORD PTR [rdi+3704], rax
mov QWORD PTR [rdi+3712], rax
mov QWORD PTR [rdi+3720], rax
mov QWORD PTR [rdi+3728], rax
mov QWORD PTR [rdi+3736], rax
mov QWORD PTR [rdi+3744], rax
mov QWORD PTR [rdi+3752], rax
mov QWORD PTR [rdi+3760], rax
mov QWORD PTR [rdi+3768], rax
mov QWORD PTR [rdi+3776], rax
mov QWORD PTR [rdi+3784], rax
mov QWORD PTR [rdi+3792], rax
mov QWORD PTR [rdi+3800], rax
mov QWORD PTR [rdi+3808], rax
mov QWORD PTR [rdi+3816], rax
mov QWORD PTR [rdi+3824], rax
mov QWORD PTR [rdi+3832], rax
mov QWORD PTR [rdi+3840], rax
mov QWORD PTR [rdi+3848], rax
mov QWORD PTR [rdi+3856], rax
mov QWORD PTR [rdi+3864], rax
mov QWORD PTR [rdi+3872], rax
mov QWORD PTR [rdi+3880], rax
mov QWORD PTR [rdi+3888], rax
mov QWORD PTR [rdi+3896], rax
mov QWORD PTR [rdi+3904], rax
mov QWORD PTR [rdi+3912], rax
mov QWORD PTR [rdi+3920], rax
mov QWORD PTR [rdi+3928], rax
mov QWORD PTR [rdi+3936], rax
mov QWORD PTR [rdi+3944], rax
mov QWORD PTR [rdi+3952], rax
210:
mov rcx, r8
and rcx, 1
test rcx, rcx
je 211f
mov rcx, r8
and rcx, 31
cmp rcx, 16
jb 213f
sub rcx, 32
213:
mov rax, rcx
shr rax, 63
xor edx, edx
sub rdx, rax
sub r8, rcx
sbb r9, rdx
sbb r10, rdx
sbb r11, rdx
sbb r12, rdx
sbb r13, rdx
sbb r14, rdx
mov BYTE PTR [rdi+rbx*1+3568], cl
shr r8, 5
mov rax, r9
shl rax, 59
or r8, rax
shr r9, 5
mov rax, r10
shl rax, 59
or r9, rax
shr r10, 5
mov rax, r11
shl rax, 59
or r10, rax
shr r11, 5
mov rax, r12
shl rax, 59
or r11, rax
shr r12, 5
mov rax, r13
shl rax, 59
or r12, rax
shr r13, 5
mov rax, r14
shl rax, 59
or r13, rax
shr r14, 5
add rbx, 5
jmp 212f
211:
shr r8, 1
mov rax, r9
shl rax, 63
or r8, rax
shr r9, 1
mov rax, r10
shl rax, 63
or r9, rax
shr r10, 1
mov rax, r11
shl rax, 63
or r10, rax
shr r11, 1
mov rax, r12
shl rax, 63
or r11, rax
shr r12, 1
mov rax, r13
shl rax, 63
or r12, rax
shr r13, 1
mov rax, r14
shl rax, 63
or r13, rax
shr r14, 1
add rbx, 1
212:
cmp rbx, 385
jb 210b
movabs rax, 281341832724486
mov QWORD PTR [rdi+6016], rax
movabs rax, 281474974154751
mov QWORD PTR [rdi+6024], rax
movabs rax, 281466386776043
mov QWORD PTR [rdi+6032], rax
movabs rax, 281474976448511
mov QWORD PTR [rdi+6040], rax
movabs rax, 281462091808762
mov QWORD PTR [rdi+6048], rax
mov eax, 196607
mov QWORD PTR [rdi+6056], rax
movabs rax, 85899345932
mov QWORD PTR [rdi+6064], rax
mov eax, 1310720
mov QWORD PTR [rdi+6072], rax
mov r10, rdi
add r10, 3296
vpxorq ymm0, ymm0, ymm0
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vmovdqu64 YMMWORD PTR [rdi+2528], ymm0
vmovdqu64 YMMWORD PTR [rdi+2560], ymm0
vmovdqu64 YMMWORD PTR [rdi+2592], ymm0
vmovdqu64 YMMWORD PTR [rdi+2624], ymm0
vmovdqu64 YMMWORD PTR [rdi+2656], ymm0
vmovdqu64 YMMWORD PTR [rdi+2688], ymm0
vmovdqu64 YMMWORD PTR [rdi+2720], ymm0
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqu64 YMMWORD PTR [rdi+2784], ymm0
vmovdqu64 YMMWORD PTR [rdi+2816], ymm0
vmovdqu64 YMMWORD PTR [rdi+2848], ymm0
vmovdqu64 YMMWORD PTR [rdi+2880], ymm0
vmovdqu64 YMMWORD PTR [rdi+2912], ymm0
vmovdqu64 YMMWORD PTR [rdi+2944], ymm0
vmovdqu64 YMMWORD PTR [rdi+2976], ymm0
vmovdqu64 ymm0, YMMWORD PTR [rdi+2752]
vpermq ymm0, ymm0, 212
vmovdqu64 ymm1, YMMWORD PTR [rdi+2784]
vpermq ymm1, ymm1, 212
vmovdqu64 ymm2, YMMWORD PTR [rdi+2816]
vpermq ymm2, ymm2, 212
vmovdqu64 ymm3, YMMWORD PTR [rdi+2848]
vpermq ymm3, ymm3, 212
vmovdqu64 ymm4, YMMWORD PTR [rdi+2880]
vpermq ymm4, ymm4, 212
vmovdqu64 ymm5, YMMWORD PTR [rdi+2912]
vpermq ymm5, ymm5, 212
vmovdqu64 ymm6, YMMWORD PTR [rdi+2944]
vpermq ymm6, ymm6, 212
vmovdqu64 ymm7, YMMWORD PTR [rdi+2976]
vpermq ymm7, ymm7, 212
xor r15d, r15d
mov ebx, 385
214:
sub rbx, 1
call vg_p384_sqr4_ifma
vmovdqu64 ymm30, YMMWORD PTR [r10+144]
vmovdqu64 ymm31, YMMWORD PTR [r10+152]
vpermq ymm8, ymm0, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2496]
vmovdqu64 YMMWORD PTR [rdi+3008], ymm0
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm0, ymm0, ymm8
vpsubq ymm0, ymm0, ymm9
vmovdqu64 YMMWORD PTR [rdi+2496], ymm0
vpermq ymm8, ymm1, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2528]
vmovdqu64 YMMWORD PTR [rdi+3040], ymm1
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm1, ymm1, ymm8
vpsubq ymm1, ymm1, ymm9
vmovdqu64 YMMWORD PTR [rdi+2528], ymm1
vpermq ymm8, ymm2, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2560]
vmovdqu64 YMMWORD PTR [rdi+3072], ymm2
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm2, ymm2, ymm8
vpsubq ymm2, ymm2, ymm9
vmovdqu64 YMMWORD PTR [rdi+2560], ymm2
vpermq ymm8, ymm3, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2592]
vmovdqu64 YMMWORD PTR [rdi+3104], ymm3
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm3, ymm3, ymm8
vpsubq ymm3, ymm3, ymm9
vmovdqu64 YMMWORD PTR [rdi+2592], ymm3
vpermq ymm8, ymm4, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2624]
vmovdqu64 YMMWORD PTR [rdi+3136], ymm4
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm4, ymm4, ymm8
vpsubq ymm4, ymm4, ymm9
vmovdqu64 YMMWORD PTR [rdi+2624], ymm4
vpermq ymm8, ymm5, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2656]
vmovdqu64 YMMWORD PTR [rdi+3168], ymm5
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm5, ymm5, ymm8
vpsubq ymm5, ymm5, ymm9
vmovdqu64 YMMWORD PTR [rdi+2656], ymm5
vpermq ymm8, ymm6, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2688]
vmovdqu64 YMMWORD PTR [rdi+3200], ymm6
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm6, ymm6, ymm8
vpsubq ymm6, ymm6, ymm9
vmovdqu64 YMMWORD PTR [rdi+2688], ymm6
vpermq ymm8, ymm7, 85
vmovdqu64 ymm9, YMMWORD PTR [rdi+2720]
vmovdqu64 YMMWORD PTR [rdi+3232], ymm7
vpandq ymm8, ymm8, ymm30
vpandq ymm9, ymm9, ymm31
vpsubq ymm7, ymm7, ymm8
vpsubq ymm7, ymm7, ymm9
vmovdqu64 YMMWORD PTR [rdi+2720], ymm7
call vg_p384_sqr4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+144]
vmovdqu64 ymm31, YMMWORD PTR [r10+128]
vmovdqu64 ymm14, YMMWORD PTR [rdi+2752]
vpermq ymm10, ymm0, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3008]
vpsubq ymm8, ymm0, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2496]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3008], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm0, ymm30, 216
vmovdqa64 ymm0, ymm8
vmovdqu64 YMMWORD PTR [rdi+2496], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2784]
vpermq ymm10, ymm1, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3040]
vpsubq ymm8, ymm1, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2528]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3040], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm1, ymm30, 216
vmovdqa64 ymm1, ymm8
vmovdqu64 YMMWORD PTR [rdi+2528], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2816]
vpermq ymm10, ymm2, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3072]
vpsubq ymm8, ymm2, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2560]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3072], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm2, ymm30, 216
vmovdqa64 ymm2, ymm8
vmovdqu64 YMMWORD PTR [rdi+2560], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2848]
vpermq ymm10, ymm3, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3104]
vpsubq ymm8, ymm3, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2592]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3104], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm3, ymm30, 216
vmovdqa64 ymm3, ymm8
vmovdqu64 YMMWORD PTR [rdi+2592], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2880]
vpermq ymm10, ymm4, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3136]
vpsubq ymm8, ymm4, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2624]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3136], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm4, ymm30, 216
vmovdqa64 ymm4, ymm8
vmovdqu64 YMMWORD PTR [rdi+2624], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2912]
vpermq ymm10, ymm5, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3168]
vpsubq ymm8, ymm5, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2656]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3168], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm5, ymm30, 216
vmovdqa64 ymm5, ymm8
vmovdqu64 YMMWORD PTR [rdi+2656], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2944]
vpermq ymm10, ymm6, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3200]
vpsubq ymm8, ymm6, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2688]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3200], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm6, ymm30, 216
vmovdqa64 ymm6, ymm8
vmovdqu64 YMMWORD PTR [rdi+2688], ymm8
vmovdqu64 ymm14, YMMWORD PTR [rdi+2976]
vpermq ymm10, ymm7, 85
vmovdqu64 ymm11, YMMWORD PTR [rdi+3232]
vpsubq ymm8, ymm7, ymm14
vpermq ymm11, ymm11, 0
vpermq ymm8, ymm8, 170
vmovdqu64 ymm12, YMMWORD PTR [rdi+2720]
vpsllq ymm13, ymm10, 3
vpsubq ymm8, ymm8, ymm10
vpandq ymm12, ymm12, ymm30
vpaddq ymm13, ymm13, ymm11
vpaddq ymm9, ymm8, ymm8
vpsubq ymm13, ymm13, ymm12
vpaddq ymm8, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+3232], ymm13
vpandq ymm9, ymm9, ymm31
vpsubq ymm8, ymm8, ymm11
vpandq ymm14, ymm14, ymm29
vpaddq ymm8, ymm8, ymm9
vpaddq ymm8, ymm8, ymm14
vpternlogq ymm8, ymm7, ymm30, 216
vmovdqa64 ymm7, ymm8
vmovdqu64 YMMWORD PTR [rdi+2720], ymm8
call vg_p384_sqr4_ifma
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+168]
vpermq ymm8, ymm0, 2
vpermq ymm9, ymm0, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3008]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm0, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2752], ymm0
vmovdqa64 ymm0, ymm11
vpermq ymm8, ymm1, 2
vpermq ymm9, ymm1, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3040]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm1, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2784], ymm1
vmovdqa64 ymm1, ymm11
vpermq ymm8, ymm2, 2
vpermq ymm9, ymm2, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3072]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm2, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2816], ymm2
vmovdqa64 ymm2, ymm11
vpermq ymm8, ymm3, 2
vpermq ymm9, ymm3, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3104]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm3, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2848], ymm3
vmovdqa64 ymm3, ymm11
vpermq ymm8, ymm4, 2
vpermq ymm9, ymm4, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3136]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm4, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2880], ymm4
vmovdqa64 ymm4, ymm11
vpermq ymm8, ymm5, 2
vpermq ymm9, ymm5, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3168]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm5, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2912], ymm5
vmovdqa64 ymm5, ymm11
vpermq ymm8, ymm6, 2
vpermq ymm9, ymm6, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3200]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm6, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2944], ymm6
vmovdqa64 ymm6, ymm11
vpermq ymm8, ymm7, 2
vpermq ymm9, ymm7, 87
vmovdqu64 ymm10, YMMWORD PTR [rdi+3232]
vpsubq ymm8, ymm8, ymm9
vpsubq ymm11, ymm8, ymm10
vpaddq ymm10, ymm8, ymm8
vpaddq ymm8, ymm10, ymm10
vpaddq ymm10, ymm10, ymm8
vpternlogq ymm11, ymm10, ymm29, 216
vpternlogq ymm7, ymm11, ymm30, 216
vmovdqu64 YMMWORD PTR [rdi+2976], ymm7
vmovdqa64 ymm7, ymm11
movzx r8d, BYTE PTR [rdi+rbx*1+3568]
test r8, r8
je 215f
mov rax, r8
shr rax, 7
xor r9d, r9d
sub r9, rax
xor r8, r9
sub r8, r9
and r8, 255
mov rdx, r8
sub rdx, 1
shl rdx, 3
mov rcx, rdx
shl rdx, 4
sub rdx, rcx
add rdx, rdi
add rdx, 4096
vmovq xmm30, r9
vpermq ymm30, ymm30, 81
vmovdqu64 ymm29, YMMWORD PTR [r10+184]
vmovdqu64 ymm28, YMMWORD PTR [r10+128]
vmovdqu64 ymm27, YMMWORD PTR [r10+96]
vpandq ymm28, ymm28, ymm27
vpbroadcastq ymm0, QWORD PTR [rdx]
vpbroadcastq ymm17, QWORD PTR [rdx+48]
vpternlogq ymm0, ymm17, ymm29, 216
vpandq ymm0, ymm0, ymm28
vpxorq ymm0, ymm0, ymm30
vpsubq ymm0, ymm0, ymm30
vpbroadcastq ymm1, QWORD PTR [rdx+6]
vpbroadcastq ymm17, QWORD PTR [rdx+54]
vpternlogq ymm1, ymm17, ymm29, 216
vpandq ymm1, ymm1, ymm28
vpxorq ymm1, ymm1, ymm30
vpsubq ymm1, ymm1, ymm30
vpbroadcastq ymm2, QWORD PTR [rdx+12]
vpbroadcastq ymm17, QWORD PTR [rdx+60]
vpternlogq ymm2, ymm17, ymm29, 216
vpandq ymm2, ymm2, ymm28
vpxorq ymm2, ymm2, ymm30
vpsubq ymm2, ymm2, ymm30
vpbroadcastq ymm3, QWORD PTR [rdx+18]
vpbroadcastq ymm17, QWORD PTR [rdx+66]
vpternlogq ymm3, ymm17, ymm29, 216
vpandq ymm3, ymm3, ymm28
vpxorq ymm3, ymm3, ymm30
vpsubq ymm3, ymm3, ymm30
vpbroadcastq ymm4, QWORD PTR [rdx+24]
vpbroadcastq ymm17, QWORD PTR [rdx+72]
vpternlogq ymm4, ymm17, ymm29, 216
vpandq ymm4, ymm4, ymm28
vpxorq ymm4, ymm4, ymm30
vpsubq ymm4, ymm4, ymm30
vpbroadcastq ymm5, QWORD PTR [rdx+30]
vpbroadcastq ymm17, QWORD PTR [rdx+78]
vpternlogq ymm5, ymm17, ymm29, 216
vpandq ymm5, ymm5, ymm28
vpxorq ymm5, ymm5, ymm30
vpsubq ymm5, ymm5, ymm30
vpbroadcastq ymm6, QWORD PTR [rdx+36]
vpbroadcastq ymm17, QWORD PTR [rdx+84]
vpternlogq ymm6, ymm17, ymm29, 216
vpandq ymm6, ymm6, ymm28
vpxorq ymm6, ymm6, ymm30
vpsubq ymm6, ymm6, ymm30
vpbroadcastq ymm7, QWORD PTR [rdx+40]
vpbroadcastq ymm17, QWORD PTR [rdx+88]
vpsrlq ymm7, ymm7, 16
vpsrlq ymm17, ymm17, 16
vpternlogq ymm7, ymm17, ymm29, 216
vpandq ymm7, ymm7, ymm28
vpxorq ymm7, ymm7, ymm30
vpsubq ymm7, ymm7, ymm30
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
call vg_p384_add_ifma
215:
movzx r8d, WORD PTR [rdi+rbx*2+6400]
test r8, r8
je 216f
mov rax, r8
shr rax, 15
xor r9d, r9d
sub r9, rax
xor r8, r9
sub r8, r9
and r8, 65535
mov rax, r8
sub rax, 1
mov ecx, 96
mul rcx
lea rdx, [rip + VG_P384_GTAB]
add rdx, rax
vmovq xmm30, r9
vpermq ymm30, ymm30, 81
vmovdqu64 ymm29, YMMWORD PTR [r10+184]
vmovdqu64 ymm28, YMMWORD PTR [r10+128]
vmovdqu64 ymm27, YMMWORD PTR [r10+96]
vpandq ymm28, ymm28, ymm27
vpbroadcastq ymm0, QWORD PTR [rdx]
vpbroadcastq ymm17, QWORD PTR [rdx+48]
vpternlogq ymm0, ymm17, ymm29, 216
vpandq ymm0, ymm0, ymm28
vpxorq ymm0, ymm0, ymm30
vpsubq ymm0, ymm0, ymm30
vpbroadcastq ymm1, QWORD PTR [rdx+6]
vpbroadcastq ymm17, QWORD PTR [rdx+54]
vpternlogq ymm1, ymm17, ymm29, 216
vpandq ymm1, ymm1, ymm28
vpxorq ymm1, ymm1, ymm30
vpsubq ymm1, ymm1, ymm30
vpbroadcastq ymm2, QWORD PTR [rdx+12]
vpbroadcastq ymm17, QWORD PTR [rdx+60]
vpternlogq ymm2, ymm17, ymm29, 216
vpandq ymm2, ymm2, ymm28
vpxorq ymm2, ymm2, ymm30
vpsubq ymm2, ymm2, ymm30
vpbroadcastq ymm3, QWORD PTR [rdx+18]
vpbroadcastq ymm17, QWORD PTR [rdx+66]
vpternlogq ymm3, ymm17, ymm29, 216
vpandq ymm3, ymm3, ymm28
vpxorq ymm3, ymm3, ymm30
vpsubq ymm3, ymm3, ymm30
vpbroadcastq ymm4, QWORD PTR [rdx+24]
vpbroadcastq ymm17, QWORD PTR [rdx+72]
vpternlogq ymm4, ymm17, ymm29, 216
vpandq ymm4, ymm4, ymm28
vpxorq ymm4, ymm4, ymm30
vpsubq ymm4, ymm4, ymm30
vpbroadcastq ymm5, QWORD PTR [rdx+30]
vpbroadcastq ymm17, QWORD PTR [rdx+78]
vpternlogq ymm5, ymm17, ymm29, 216
vpandq ymm5, ymm5, ymm28
vpxorq ymm5, ymm5, ymm30
vpsubq ymm5, ymm5, ymm30
vpbroadcastq ymm6, QWORD PTR [rdx+36]
vpbroadcastq ymm17, QWORD PTR [rdx+84]
vpternlogq ymm6, ymm17, ymm29, 216
vpandq ymm6, ymm6, ymm28
vpxorq ymm6, ymm6, ymm30
vpsubq ymm6, ymm6, ymm30
vpbroadcastq ymm7, QWORD PTR [rdx+40]
vpbroadcastq ymm17, QWORD PTR [rdx+88]
vpsrlq ymm7, ymm7, 16
vpsrlq ymm17, ymm17, 16
vpternlogq ymm7, ymm17, ymm29, 216
vpandq ymm7, ymm7, ymm28
vpxorq ymm7, ymm7, ymm30
vpsubq ymm7, ymm7, ymm30
vpbroadcastq ymm8, QWORD PTR [rdi+6016]
vpbroadcastq ymm9, QWORD PTR [rdi+6024]
vpbroadcastq ymm10, QWORD PTR [rdi+6032]
vpbroadcastq ymm11, QWORD PTR [rdi+6040]
vpbroadcastq ymm12, QWORD PTR [rdi+6048]
vpbroadcastq ymm13, QWORD PTR [rdi+6056]
vpbroadcastq ymm14, QWORD PTR [rdi+6064]
vpbroadcastq ymm15, QWORD PTR [rdi+6072]
call vg_p384_mul4_ifma
vmovdqu64 YMMWORD PTR [rdi+2240], ymm0
vmovdqu64 YMMWORD PTR [rdi+2272], ymm1
vmovdqu64 YMMWORD PTR [rdi+2304], ymm2
vmovdqu64 YMMWORD PTR [rdi+2336], ymm3
vmovdqu64 YMMWORD PTR [rdi+2368], ymm4
vmovdqu64 YMMWORD PTR [rdi+2400], ymm5
vmovdqu64 YMMWORD PTR [rdi+2432], ymm6
vmovdqu64 YMMWORD PTR [rdi+2464], ymm7
call vg_p384_add_ifma
216:
test rbx, rbx
jne 214b
vmovdqu64 ymm29, YMMWORD PTR [r10+136]
vmovdqu64 ymm30, YMMWORD PTR [r10+184]
vmovdqu64 ymm16, YMMWORD PTR [rdi+2496]
vpermq ymm16, ymm16, 170
vpxorq ymm17, ymm17, ymm17
vpsubq ymm17, ymm17, ymm16
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+2752]
vpermq ymm19, ymm18, 255
vpermq ymm20, ymm18, 85
vpsubq ymm0, ymm19, ymm20
vpaddq ymm20, ymm20, ymm20
vpternlogq ymm0, ymm17, ymm29, 216
vpternlogq ymm0, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2528]
vpermq ymm16, ymm16, 170
vpxorq ymm17, ymm17, ymm17
vpsubq ymm17, ymm17, ymm16
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+2784]
vpermq ymm19, ymm18, 255
vpermq ymm20, ymm18, 85
vpsubq ymm1, ymm19, ymm20
vpaddq ymm20, ymm20, ymm20
vpternlogq ymm1, ymm17, ymm29, 216
vpternlogq ymm1, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2560]
vpermq ymm16, ymm16, 170
vpxorq ymm17, ymm17, ymm17
vpsubq ymm17, ymm17, ymm16
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+2816]
vpermq ymm19, ymm18, 255
vpermq ymm20, ymm18, 85
vpsubq ymm2, ymm19, ymm20
vpaddq ymm20, ymm20, ymm20
vpternlogq ymm2, ymm17, ymm29, 216
vpternlogq ymm2, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2592]
vpermq ymm16, ymm16, 170
vpxorq ymm17, ymm17, ymm17
vpsubq ymm17, ymm17, ymm16
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+2848]
vpermq ymm19, ymm18, 255
vpermq ymm20, ymm18, 85
vpsubq ymm3, ymm19, ymm20
vpaddq ymm20, ymm20, ymm20
vpternlogq ymm3, ymm17, ymm29, 216
vpternlogq ymm3, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2624]
vpermq ymm16, ymm16, 170
vpxorq ymm17, ymm17, ymm17
vpsubq ymm17, ymm17, ymm16
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+2880]
vpermq ymm19, ymm18, 255
vpermq ymm20, ymm18, 85
vpsubq ymm4, ymm19, ymm20
vpaddq ymm20, ymm20, ymm20
vpternlogq ymm4, ymm17, ymm29, 216
vpternlogq ymm4, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2656]
vpermq ymm16, ymm16, 170
vpxorq ymm17, ymm17, ymm17
vpsubq ymm17, ymm17, ymm16
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+2912]
vpermq ymm19, ymm18, 255
vpermq ymm20, ymm18, 85
vpsubq ymm5, ymm19, ymm20
vpaddq ymm20, ymm20, ymm20
vpternlogq ymm5, ymm17, ymm29, 216
vpternlogq ymm5, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2688]
vpermq ymm16, ymm16, 170
vpxorq ymm17, ymm17, ymm17
vpsubq ymm17, ymm17, ymm16
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+2944]
vpermq ymm19, ymm18, 255
vpermq ymm20, ymm18, 85
vpsubq ymm6, ymm19, ymm20
vpaddq ymm20, ymm20, ymm20
vpternlogq ymm6, ymm17, ymm29, 216
vpternlogq ymm6, ymm20, ymm30, 216
vmovdqu64 ymm16, YMMWORD PTR [rdi+2720]
vpermq ymm16, ymm16, 170
vpxorq ymm17, ymm17, ymm17
vpsubq ymm17, ymm17, ymm16
vpaddq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [rdi+2976]
vpermq ymm19, ymm18, 255
vpermq ymm20, ymm18, 85
vpsubq ymm7, ymm19, ymm20
vpaddq ymm20, ymm20, ymm20
vpternlogq ymm7, ymm17, ymm29, 216
vpternlogq ymm7, ymm20, ymm30, 216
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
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
mov rbp, rax
shl rbp, 1
add r8, rcx
adc r9, rdx
adc r10, rbp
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
mov r12, rsi
mov esi, 736
mov edx, 736
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r12, rsi
mov esi, 784
mov edx, 784
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov r12, rsi
mov esi, 832
mov edx, 832
mov ecx, 928
call vg_p384_mul_mod_p_adx
mov rsi, r12
mov rdx, QWORD PTR [rdi+832]
or rdx, QWORD PTR [rdi+840]
or rdx, QWORD PTR [rdi+848]
or rdx, QWORD PTR [rdi+856]
or rdx, QWORD PTR [rdi+864]
or rdx, QWORD PTR [rdi+872]
test rdx, rdx
je 217f
jmp 218f
217:
call vg_p384_joint_adx
218:
call vg_ecdsa_p384_verify_tail_adx
lea rsp, [rsp+88]
ret

.section .rodata
.p2align 6
VG_P384_GTAB:
.byte 40,181,192,73,102,117,208,61,56,206,214,160,226,120,227,32
.byte 110,77,27,84,252,58,156,135,255,14,163,89,132,134,84,100
.byte 43,222,78,97,35,247,47,129,19,21,158,41,194,173,58,77
.byte 254,164,3,75,173,61,4,35,172,169,180,123,191,168,191,161
.byte 80,176,131,46,86,231,173,139,217,255,244,104,25,82,195,198
.byte 64,168,105,57,38,2,128,221,233,197,21,90,194,171,120,43
.byte 145,222,61,120,85,158,34,200,240,83,43,2,46,143,108,142
.byte 161,72,157,255,240,230,4,53,80,127,104,240,149,20,130,218
.byte 6,181,228,45,253,164,144,156,195,96,116,66,118,183,147,219
.byte 218,191,64,49,99,132,234,66,216,204,170,194,168,228,232,232
.byte 88,130,88,220,139,241,228,21,217,186,114,81,65,254,241,9
.byte 132,230,176,0,9,67,13,7,194,240,61,18,247,71,73,227
.byte 115,64,220,193,230,219,228,5,156,119,79,240,255,169,78,197
.byte 240,204,112,161,233,52,32,107,62,108,28,213,50,215,72,58
.byte 112,164,58,38,45,126,111,227,172,195,193,231,104,254,131,210
.byte 87,225,78,192,33,72,40,126,109,227,224,122,167,137,215,146
.byte 70,116,246,78,192,99,38,19,180,208,225,210,90,45,1,104
.byte 57,179,2,81,177,104,219,246,175,146,50,152,252,101,84,70
.byte 44,143,182,235,119,132,174,10,227,33,4,238,203,76,89,48
.byte 70,172,236,10,59,21,79,46,173,0,100,115,212,88,131,7
.byte 121,217,133,214,71,246,64,251,40,146,23,52,221,230,238,207
.byte 178,3,58,155,231,232,243,84,126,201,254,123,241,183,75,231
.byte 209,42,84,76,163,97,62,142,147,198,24,4,211,98,113,20
.byte 125,1,32,56,227,185,7,230,25,243,61,48,117,104,148,80
.byte 223,240,241,104,186,94,89,187,102,52,135,204,203,192,133,193
.byte 59,112,60,41,181,177,30,127,230,5,204,170,245,44,219,96
.byte 198,228,232,226,135,185,118,198,251,143,23,29,177,38,187,225
.byte 33,250,115,112,160,75,105,43,102,69,243,114,46,110,193,34
.byte 153,91,195,1,49,27,182,128,17,4,44,152,175,127,35,75
.byte 109,35,222,36,64,148,197,230,163,228,9,226,214,201,177,77
.byte 216,218,86,125,49,201,181,126,58,65,211,57,179,84,36,203
.byte 242,87,13,88,15,147,82,236,21,96,223,27,102,246,51,42
.byte 59,211,2,43,150,106,15,79,64,12,67,240,137,225,130,196
.byte 3,130,176,167,110,177,98,63,206,77,61,91,157,198,154,115
.byte 176,51,158,183,252,191,212,139,5,111,84,27,246,229,201,147
.byte 154,85,33,223,222,142,109,88,186,158,42,175,82,33,150,201
.byte 43,34,105,125,209,185,19,223,177,116,71,135,95,65,230,76
.byte 149,170,31,33,248,220,30,115,237,83,151,101,209,21,66,95
.byte 85,223,178,157,88,219,147,248,91,2,137,28,129,159,44,147
.byte 30,166,6,119,32,178,150,9,121,28,100,168,213,73,83,19
.byte 68,8,19,80,111,215,170,101,128,247,255,1,4,124,243,15
.byte 6,7,59,105,142,35,127,245,62,155,108,175,182,22,10,217
.byte 186,203,155,221,5,10,246,35,122,88,155,174,229,109,51,158
.byte 15,227,215,147,113,46,92,28,55,219,61,79,214,235,154,29
.byte 35,100,182,22,225,95,123,28,177,217,156,52,132,241,180,93
.byte 68,90,101,230,131,254,44,13,135,94,229,183,54,187,109,131
.byte 228,134,134,125,191,84,23,112,162,187,45,164,99,50,146,233
.byte 14,207,142,196,67,217,8,112,97,239,39,13,215,109,12,60
.byte 47,185,83,35,14,32,93,47,249,228,215,63,41,135,93,227
.byte 93,116,109,169,51,72,9,38,63,255,191,60,193,29,53,220
.byte 106,77,213,218,198,100,212,38,106,108,99,83,29,29,171,92
.byte 176,192,142,177,114,48,129,242,47,170,66,215,112,226,119,55
.byte 194,167,60,3,199,97,240,39,216,208,234,104,204,172,236,166
.byte 84,167,105,238,244,41,148,125,198,245,232,49,52,99,112,231
.byte 2,156,217,200,211,57,85,132,135,103,141,229,166,169,21,42
.byte 163,95,34,171,142,54,246,233,190,202,50,235,215,18,166,84
.byte 236,69,72,92,2,70,246,194,46,33,28,219,128,82,26,169
.byte 206,95,123,230,120,31,151,187,92,232,185,19,235,48,165,3
.byte 253,171,78,121,186,192,42,89,29,253,215,207,140,27,150,129
.byte 170,184,169,71,10,55,3,62,232,116,1,200,190,149,185,110
.byte 125,140,139,182,25,139,112,199,186,122,55,68,124,7,50,69
.byte 79,214,218,108,112,103,204,13,2,102,123,20,86,191,184,1
.byte 121,29,86,240,133,152,216,248,55,196,169,123,252,233,25,156
.byte 37,186,196,189,70,177,78,118,131,75,20,172,107,228,79,96
.byte 128,231,119,138,41,19,232,60,46,104,158,254,54,15,7,46
.byte 122,40,83,58,12,29,130,65,24,249,51,53,159,47,166,154
.byte 224,61,49,112,114,71,184,61,32,4,151,93,197,140,37,212
.byte 225,254,237,200,38,237,172,3,131,125,215,53,34,180,126,246
.byte 92,180,154,207,219,64,60,82,109,178,53,156,95,65,123,98
.byte 216,94,229,139,228,69,204,250,26,101,170,39,246,10,214,128
.byte 172,2,225,208,143,132,121,140,175,213,190,102,78,74,198,64
.byte 14,47,148,247,177,234,41,3,61,175,196,249,14,67,110,12
.byte 251,189,204,117,126,235,122,155,149,154,116,246,197,40,94,178
.byte 174,212,183,51,70,142,122,138,86,189,193,217,168,3,82,219
.byte 151,223,34,237,101,114,101,210,148,60,242,140,225,86,28,181
.byte 45,129,61,108,89,148,211,244,194,224,202,135,26,143,232,216
.byte 227,15,77,207,72,42,154,120,96,141,195,254,45,172,254,183
.byte 195,14,73,59,28,189,253,129,225,121,105,204,183,173,23,70
.byte 76,36,117,143,1,229,101,88,159,144,236,1,251,37,34,208
.byte 42,92,248,177,248,26,107,202,102,113,149,136,255,5,206,68
.byte 201,192,16,87,76,153,88,128,186,177,246,50,196,39,210,70
.byte 229,104,203,3,144,74,75,190,209,153,10,115,130,139,11,84
.byte 191,187,29,225,133,133,204,30,145,182,195,217,69,83,68,114
.byte 116,10,105,19,219,36,125,100,245,173,251,222,157,131,41,68
.byte 169,244,9,71,136,216,106,68,216,171,61,236,226,16,114,43
.byte 52,123,224,80,149,241,204,131,117,48,155,120,23,9,80,89
.byte 147,89,8,235,212,31,192,15,107,2,3,73,111,210,98,251
.byte 187,137,233,111,157,204,9,35,134,213,75,20,189,156,96,97
.byte 12,97,6,222,160,211,35,75,112,244,152,216,102,40,220,221
.byte 151,87,12,64,65,252,51,135,22,39,188,208,254,198,104,90
.byte 145,237,51,124,127,138,110,218,216,210,205,14,91,251,42,153
.byte 42,101,23,121,81,101,207,55,255,213,135,40,234,99,123,49
.byte 250,195,189,19,83,95,6,55,161,186,90,67,170,150,8,161
.byte 38,202,171,239,95,97,33,155,13,240,12,35,234,221,7,235
.byte 15,65,77,21,220,113,72,145,72,225,142,200,251,189,51,179
.byte 103,25,45,167,198,5,195,81,19,37,239,129,129,180,157,101
.byte 208,60,74,75,48,225,3,137,62,244,241,143,76,234,164,62
.byte 13,161,85,246,42,63,252,230,252,254,79,82,125,115,227,123
.byte 94,69,48,83,85,40,105,159,112,206,117,228,110,22,79,82
.byte 85,240,18,108,205,105,204,63,218,192,185,213,255,182,35,78
.byte 131,241,107,51,147,105,206,73,74,80,84,74,133,109,125,248
.byte 122,103,194,179,241,93,235,37,201,100,177,85,111,152,55,172
.byte 0,39,184,229,60,231,254,93,98,102,143,243,240,211,143,25
.byte 189,13,219,46,246,200,209,59,8,159,144,121,104,106,169,85
.byte 147,22,103,85,67,50,162,104,48,112,73,103,141,93,80,87
.byte 19,69,198,117,127,113,96,138,222,167,138,247,183,103,184,84
.byte 88,152,18,65,132,235,102,194,187,217,207,164,124,252,252,111
.byte 87,167,69,41,9,106,221,155,99,190,177,126,36,11,112,145
.byte 8,76,168,186,74,237,162,130,18,201,168,65,95,204,196,34
.byte 94,173,74,21,59,156,16,202,142,83,56,252,152,18,137,35
.byte 174,2,152,83,156,99,182,179,6,215,144,3,69,31,15,250
.byte 208,33,220,176,93,142,183,70,172,46,218,195,60,45,199,168
.byte 67,246,242,111,120,179,112,145,195,48,127,182,155,121,90,63
.byte 114,182,100,130,119,220,209,21,100,119,87,233,35,123,212,161
.byte 193,14,167,148,45,10,97,173,22,29,231,145,5,242,150,205
.byte 199,255,186,140,112,102,52,113,58,240,103,212,12,255,140,247
.byte 54,201,150,45,212,141,202,152,101,52,34,95,123,223,28,29
.byte 96,219,212,96,148,24,122,226,255,40,24,50,171,70,245,37
.byte 243,77,205,220,37,251,51,153,43,19,230,255,67,166,45,66
.byte 199,187,24,71,43,183,1,94,1,251,235,82,16,216,157,171
.byte 47,206,34,4,81,94,38,8,33,158,47,221,150,212,224,136
.byte 93,247,119,97,160,138,18,48,105,190,158,189,98,171,89,46
.byte 55,229,240,93,108,15,26,27,181,18,192,218,38,198,22,171
.byte 231,93,140,0,75,33,20,128,234,123,241,56,158,10,116,170
.byte 152,144,20,138,73,187,46,38,89,205,39,133,30,17,84,180
.byte 23,88,234,172,90,209,106,38,186,204,83,19,65,79,130,33
.byte 117,183,43,38,81,83,89,79,184,37,243,22,141,120,27,152
.byte 131,215,126,146,49,120,213,204,219,31,14,190,46,71,130,195
.byte 202,31,104,240,19,139,122,253,149,144,5,105,45,136,130,224
.byte 220,31,167,250,73,48,28,77,105,108,87,201,217,47,214,249
.byte 183,55,248,203,137,180,26,123,247,252,208,64,248,237,100,199
.byte 221,156,128,21,114,132,252,80,24,132,205,143,201,105,29,103
.byte 59,104,227,18,77,231,180,209,246,142,155,86,11,210,14,153
.byte 24,10,156,66,37,221,211,185,131,23,53,42,171,184,117,28
.byte 240,50,84,144,43,202,228,97,36,242,168,238,105,106,130,128
.byte 173,171,82,236,107,58,195,127,19,72,94,166,240,163,204,11
.byte 190,206,39,165,50,161,216,122,126,44,242,234,80,137,19,240
.byte 193,24,103,86,55,36,45,40,89,37,33,226,13,203,252,157
.byte 167,22,184,250,44,39,159,37,205,175,9,216,224,184,193,32
.byte 11,147,156,64,90,4,12,84,247,194,213,155,144,97,51,86
.byte 79,215,119,202,143,110,7,56,63,114,85,252,1,249,19,79
.byte 195,16,61,189,215,50,9,137,200,126,36,218,209,42,216,152
.byte 221,130,234,75,250,121,85,223,58,173,249,160,57,116,39,232
.byte 4,233,164,102,121,168,149,19,201,2,163,37,230,8,8,21
.byte 131,59,206,88,39,114,147,30,54,251,179,60,250,13,40,187
.byte 74,23,190,226,210,243,208,87,30,190,138,32,153,27,213,155
.byte 36,128,36,222,80,171,9,56,49,115,187,165,44,110,156,194
.byte 5,79,18,97,46,253,68,153,145,227,9,144,78,188,204,131
.byte 204,163,36,148,5,143,98,1,68,67,142,234,29,245,162,214
.byte 110,201,235,76,61,26,62,218,220,9,120,233,66,251,230,31
.byte 61,71,253,42,125,25,35,100,245,147,123,137,55,27,57,176
.byte 144,11,191,35,128,219,254,110,167,164,187,176,183,151,132,128
.byte 242,144,250,3,159,48,75,241,128,187,28,9,219,91,164,55
.byte 203,93,143,138,228,74,218,237,110,109,225,149,45,66,63,219
.byte 199,36,95,111,20,185,199,37,39,167,66,157,249,45,81,93
.byte 253,8,124,105,98,8,44,191,28,36,146,240,157,138,217,71
.byte 228,102,125,70,210,130,68,160,29,41,120,77,147,18,25,207
.byte 249,150,35,72,104,65,13,142,208,20,143,209,213,226,40,114
.byte 254,88,106,156,80,141,126,47,236,90,62,55,14,120,202,232
.byte 248,233,104,27,214,209,170,66,244,248,226,105,245,215,166,88
.byte 234,27,218,49,254,173,121,215,133,90,200,56,6,84,38,125
.byte 223,60,77,212,149,113,230,103,215,78,19,197,11,10,130,23
.byte 67,70,182,115,163,250,106,199,32,18,60,123,17,180,105,65
.byte 111,44,242,143,238,11,14,85,21,62,218,164,151,197,176,143
.byte 168,42,73,78,139,47,35,216,162,161,125,211,100,87,190,85
.byte 158,127,231,40,182,137,188,241,15,238,95,135,196,105,247,159
.byte 58,152,214,58,115,212,75,24,18,193,51,176,243,230,142,196
.byte 25,131,235,248,251,119,35,121,118,129,152,231,63,202,205,5
.byte 112,20,2,211,197,106,157,1,214,67,4,120,102,107,132,37
.byte 71,118,201,85,237,21,60,206,15,235,63,14,73,45,194,61
.byte 228,38,223,167,203,183,101,32,31,234,124,24,232,10,176,200
.byte 211,222,93,134,160,132,82,26,226,61,200,32,73,22,60,41
.byte 179,81,232,204,38,141,23,171,251,5,69,64,11,177,109,142
.byte 51,32,200,144,113,126,245,246,108,241,119,89,1,28,42,29
.byte 160,206,203,208,100,52,122,106,136,99,18,19,184,216,170,118
.byte 50,50,24,10,213,159,155,81,0,177,182,254,225,171,249,21
.byte 67,65,186,133,4,153,2,112,216,13,54,196,244,168,206,146
.byte 161,72,39,193,29,93,108,220,86,177,62,221,252,238,70,24
.byte 220,65,122,212,4,221,23,49,242,103,161,246,41,27,194,150
.byte 146,86,85,39,106,68,105,245,178,140,248,0,229,146,18,148
.byte 164,6,137,124,49,137,156,163,230,30,130,158,221,236,231,182
.byte 230,79,223,240,64,131,207,46,101,73,193,83,201,125,47,212
.byte 133,130,186,227,163,81,251,26,209,5,51,10,4,196,7,108
.byte 218,193,127,18,136,50,184,218,8,75,76,55,155,105,10,188
.byte 221,32,235,66,171,155,42,64,28,122,90,4,79,70,221,215
.byte 196,236,190,54,109,13,61,91,157,161,152,99,117,62,90,71
.byte 164,100,10,140,135,43,133,173,213,121,247,8,242,76,120,13
.byte 221,177,81,198,252,185,150,24,135,220,232,18,214,83,137,186
.byte 176,207,49,166,186,101,152,58,121,61,107,98,160,164,210,93
.byte 187,32,124,104,114,188,72,17,253,43,165,242,194,223,114,163
.byte 8,253,72,148,158,95,49,119,182,119,35,10,240,6,203,75
.byte 240,79,91,179,37,39,180,115,159,169,188,170,147,173,16,197
.byte 99,186,179,47,56,58,51,97,134,60,148,91,157,13,51,223
.byte 175,243,94,149,238,199,199,187,251,158,240,96,193,31,99,218
.byte 0,196,213,65,38,98,175,104,157,62,131,108,164,151,158,204
.byte 118,94,98,58,142,62,215,127,94,229,9,194,36,97,191,19
.byte 145,11,185,72,234,124,70,8,186,10,111,187,185,110,65,138
.byte 114,16,195,184,161,147,204,111,215,218,87,144,97,43,253,167
.byte 244,91,218,42,221,9,179,128,65,140,102,45,205,194,72,6
.byte 47,16,185,171,34,7,112,69,1,82,226,180,2,193,106,157
.byte 109,62,11,213,28,188,194,126,174,124,123,160,107,94,181,205
.byte 67,57,218,134,7,218,203,235,72,127,165,248,104,220,13,71
.byte 195,87,69,85,164,24,20,158,214,178,118,138,251,12,208,2
.byte 38,7,82,97,160,80,192,3,78,210,173,253,251,238,100,169
.byte 155,236,32,55,67,181,165,88,180,47,124,45,213,0,56,187
.byte 10,189,230,221,32,134,80,74,253,131,37,160,115,98,241,101
.byte 35,133,199,79,227,216,43,131,198,123,65,233,117,159,20,214
.byte 42,181,238,61,233,38,176,254,86,9,94,165,136,128,225,12
.byte 162,146,128,152,152,137,1,80,238,94,243,40,171,159,241,34
.byte 92,211,204,82,127,135,138,172,38,63,226,48,216,138,58,177
.byte 208,142,35,49,37,170,22,242,87,183,177,112,7,38,19,74
.byte 225,124,44,92,212,128,145,163,108,96,82,171,251,183,130,159
.byte 120,110,148,38,238,250,1,111,55,29,6,131,56,100,8,22
.byte 188,119,176,15,55,223,126,89,56,129,226,214,94,188,17,29
.byte 32,253,103,193,24,148,32,16,117,86,245,51,236,88,50,106
.byte 177,1,52,183,215,238,51,223,183,133,96,128,123,136,153,246
.byte 163,97,79,228,125,213,2,2,242,14,99,181,75,112,39,64
.byte 93,74,181,245,223,226,41,161,134,43,72,151,117,10,182,172
.byte 20,113,242,126,232,237,97,146,181,88,252,222,243,40,186,30
.byte 158,88,229,139,201,192,145,108,238,75,89,20,213,67,22,47
.byte 52,160,44,93,67,18,169,46,31,125,4,148,168,73,6,181
.byte 55,163,140,99,181,203,79,40,133,191,133,254,183,7,14,250
.byte 254,143,31,137,133,205,3,71,2,119,13,28,192,67,136,1
.byte 172,190,108,173,245,82,215,243,50,251,115,129,1,207,158,71
.byte 199,72,154,188,18,68,70,107,71,177,167,29,9,150,186,71
.byte 136,52,193,171,234,38,175,145,108,224,160,225,195,131,193,135
.byte 147,107,149,68,152,71,226,218,154,127,52,72,198,225,0,243
.byte 164,32,67,151,20,227,155,18,242,24,6,82,148,102,70,31
.byte 66,14,110,80,128,79,137,125,70,44,61,142,74,36,132,217
.byte 111,0,127,43,100,223,126,109,48,98,155,222,109,205,161,54
.byte 101,6,108,183,64,80,152,201,194,31,155,184,214,244,125,88
.byte 122,174,113,106,71,56,6,76,71,71,41,232,179,10,43,123
.byte 184,83,49,181,58,85,92,52,226,159,109,67,83,228,70,182
.byte 64,3,214,28,95,53,149,26,251,104,73,7,40,193,123,45
.byte 138,195,153,147,148,198,72,96,158,53,235,27,242,63,165,67
.byte 188,62,190,96,71,254,252,134,108,33,52,49,58,188,120,174
.byte 173,169,215,22,243,28,2,59,129,110,77,106,179,177,196,81
.byte 22,216,147,181,141,205,185,84,163,163,158,166,132,204,248,29
.byte 68,183,14,55,247,135,255,152,42,170,224,96,10,10,160,99
.byte 108,110,180,222,157,44,178,219,1,187,20,169,109,43,217,223
.byte 76,209,166,188,135,142,20,173,30,32,106,69,77,210,223,65
.byte 243,104,13,168,51,41,168,115,53,160,44,133,141,108,116,137
.byte 174,113,253,149,136,119,188,227,93,36,146,218,44,205,100,135
.byte 226,35,235,130,71,44,254,162,110,157,60,15,224,98,199,90
.byte 49,111,100,33,225,12,134,87,154,88,159,79,195,214,201,189
.byte 46,39,147,209,199,82,153,103,197,241,24,235,46,112,234,130
.byte 129,184,118,93,205,86,239,24,102,108,244,93,252,46,178,49
.byte 98,126,108,235,243,196,33,75,134,76,35,143,48,42,215,63
.byte 199,150,255,255,105,225,131,233,60,89,30,60,147,180,56,116
.byte 227,232,83,165,163,35,58,134,41,145,109,121,169,155,149,13
.byte 244,173,30,218,174,202,208,37,99,119,166,234,97,251,57,231
.byte 117,113,42,71,104,149,2,80,110,187,2,240,194,41,104,219
.byte 68,109,132,0,85,147,250,55,140,188,120,5,197,47,17,9
.byte 61,148,196,57,178,245,217,218,134,189,109,65,240,245,20,115
.byte 86,251,254,1,169,149,240,92,147,179,218,34,173,139,23,53
.byte 167,241,186,54,27,252,121,207,152,84,158,116,45,228,126,27
.byte 187,20,227,237,169,138,231,188,223,40,6,189,246,224,248,170
.byte 72,249,203,21,148,176,116,169,120,43,99,201,99,31,63,143
.byte 211,0,164,54,91,14,95,28,10,179,64,242,139,175,151,174
.byte 81,155,249,248,215,74,123,118,194,54,234,129,137,40,10,213
.byte 230,92,108,152,33,42,206,4,82,211,32,163,84,119,126,156
.byte 70,131,173,187,49,99,51,195,178,143,105,241,77,42,200,124
.byte 108,173,199,5,101,23,128,198,229,168,221,39,251,138,103,71
.byte 174,67,229,2,109,9,230,173,59,215,29,42,50,142,178,95
.byte 91,218,221,79,86,17,196,212,18,145,173,115,198,101,175,212
.byte 89,143,235,57,187,224,232,255,19,207,111,141,14,12,4,176
.byte 153,181,43,31,198,192,225,153,5,52,172,178,88,200,148,156
.byte 93,216,238,110,215,120,136,143,63,202,252,81,67,245,178,98
.byte 24,105,181,229,169,68,59,235,147,78,35,183,118,102,249,22
.byte 158,241,42,189,34,119,71,23,133,164,131,219,121,41,235,66
.byte 53,244,196,159,71,215,24,166,14,209,221,73,166,251,36,159
.byte 137,215,114,180,1,107,151,96,84,159,113,87,73,99,102,146
.byte 87,18,84,0,184,157,199,217,13,237,129,148,6,169,74,55
.byte 122,45,220,127,20,177,239,96,67,134,245,236,48,12,89,161
.byte 156,132,90,24,164,152,161,215,185,74,235,20,35,128,171,25
.byte 6,13,9,236,152,89,45,200,219,199,89,226,179,158,83,252
.byte 202,104,198,240,125,143,136,111,108,198,13,95,120,136,199,101
.byte 160,7,91,95,18,133,177,191,208,172,120,216,247,191,10,120
.byte 80,249,12,87,177,33,79,80,113,51,35,218,197,55,91,234
.byte 209,126,67,34,189,232,122,72,183,249,156,36,88,23,112,156
.byte 255,52,251,152,168,98,101,248,145,252,224,101,162,161,238,223
.byte 35,252,32,46,145,6,240,238,139,42,167,223,199,254,157,172
.byte 207,246,91,179,106,128,207,60,43,12,243,231,72,141,54,45
.byte 249,190,82,234,6,78,80,79,60,47,125,58,245,31,208,64
.byte 201,27,58,231,211,197,229,98,0,116,125,174,75,121,228,102
.byte 18,243,254,95,94,98,48,61,241,221,102,167,157,96,128,69
.byte 133,185,186,4,13,161,60,92,202,162,162,157,0,202,5,38
.byte 44,70,201,181,14,176,234,72,131,165,36,38,161,66,30,39
.byte 198,54,113,105,239,58,92,250,184,111,234,165,99,175,165,142
.byte 164,101,227,66,101,21,105,166,134,51,110,91,17,108,197,71
.byte 86,63,160,206,43,131,151,17,158,234,228,80,178,11,71,11
.byte 18,87,178,19,67,199,19,49,72,125,73,210,78,23,108,141
.byte 232,235,201,73,238,134,68,252,211,189,130,127,213,237,135,36
.byte 47,190,87,91,65,100,30,119,219,43,139,226,24,197,28,45
.byte 31,45,163,251,210,99,103,169,0,249,90,203,78,254,44,23
.byte 241,195,46,203,117,214,11,81,81,0,201,195,26,185,171,190
.byte 199,122,249,70,91,117,191,156,209,80,93,58,48,232,32,168
.byte 69,69,140,48,126,241,169,131,26,70,72,48,5,199,125,223
.byte 81,177,50,15,47,100,36,97,5,228,51,147,19,68,180,193
.byte 214,247,164,19,126,250,123,111,161,194,129,113,139,250,88,111
.byte 141,172,112,32,199,202,76,44,184,34,74,236,202,192,71,25
.byte 217,120,90,140,89,251,224,165,231,77,168,65,210,232,74,70
.byte 39,188,170,218,233,22,186,61,60,203,53,79,80,74,99,22
.byte 79,200,110,177,249,139,193,173,53,221,89,115,126,6,77,50
.byte 240,67,5,87,195,192,234,218,54,125,136,60,0,64,34,11
.byte 13,26,63,55,226,137,148,198,151,13,170,203,125,4,139,81
.byte 185,1,146,111,101,104,100,143,50,98,50,107,49,75,148,138
.byte 53,253,204,166,220,209,135,86,0,124,55,229,133,170,237,11
.byte 119,125,141,205,245,72,43,37,96,54,216,49,155,13,130,75
.byte 21,127,224,202,60,175,229,169,250,185,8,18,252,48,137,10
.byte 122,59,60,237,108,22,10,109,248,170,120,127,173,174,226,144
.byte 118,222,94,110,134,101,36,34,75,253,161,203,157,51,204,197
.byte 239,73,222,251,198,221,27,59,204,21,9,138,38,124,237,218
.byte 162,34,4,15,97,16,1,11,22,75,197,167,116,92,72,207
.byte 226,170,195,21,230,196,46,100,234,131,243,224,16,143,186,168
.byte 1,133,97,149,180,84,32,42,139,250,158,8,66,100,236,235
.byte 62,168,47,78,154,161,134,87,99,153,6,57,209,26,199,210
.byte 226,101,23,72,154,61,201,173,133,148,204,126,235,227,242,237
.byte 84,108,78,131,221,58,133,17,244,251,117,33,32,21,47,171
.byte 65,90,155,60,210,11,240,207,106,74,214,171,235,52,81,7
.byte 80,97,221,170,218,117,192,72,66,148,184,124,73,166,118,69
.byte 163,237,173,52,112,118,10,52,244,209,252,119,28,87,187,141
.byte 166,78,180,147,214,121,248,11,187,68,52,209,151,221,225,26
.byte 122,183,30,123,187,134,158,110,73,41,106,144,115,182,14,66
.byte 103,51,159,6,96,95,171,188,60,236,24,23,188,34,102,253
.byte 214,66,161,227,103,120,251,164,179,174,95,8,191,216,120,96
.byte 79,85,244,96,218,191,92,250,8,212,12,105,209,213,252,179
.byte 132,120,31,40,125,238,189,78,167,99,10,24,170,35,175,130
.byte 97,159,7,61,124,16,227,141,248,52,35,190,203,181,198,23
.byte 6,250,208,151,57,231,145,106,212,238,206,20,115,37,96,116
.byte 173,205,184,235,165,80,51,72,161,186,168,199,79,91,33,212
.byte 210,253,146,230,133,199,111,139,37,202,222,209,79,186,41,38
.byte 159,167,13,130,166,30,152,233,193,108,67,230,19,169,114,119
.byte 29,180,63,85,92,35,65,209,75,246,82,200,108,158,23,40
.byte 28,194,140,235,174,161,35,182,114,181,11,73,146,97,130,5
.byte 206,73,243,38,243,255,254,86,45,184,136,15,142,100,255,49
.byte 92,134,127,249,28,166,75,177,13,139,75,105,193,228,186,115
.byte 98,191,75,172,223,103,73,161,224,70,244,155,80,209,157,30
.byte 239,206,153,28,235,243,82,192,137,193,120,122,160,127,77,129
.byte 93,176,116,171,131,164,1,161,101,123,115,161,88,194,136,119
.byte 60,161,9,232,183,186,96,13,91,29,200,115,196,123,66,143
.byte 252,193,82,41,85,48,225,210,99,223,38,75,154,59,130,10
.byte 128,225,11,125,37,92,28,148,175,133,103,196,217,249,28,52
.byte 19,250,176,21,0,220,185,218,79,175,150,79,234,180,141,165
.byte 122,200,172,87,191,32,149,158,224,114,172,102,6,236,76,16
.byte 117,230,41,25,170,123,63,159,10,56,128,250,159,172,180,184
.byte 216,87,155,86,170,87,241,181,161,88,250,9,233,153,22,225
.byte 234,251,72,85,227,149,133,192,1,169,77,121,95,153,81,43
.byte 201,100,191,39,226,124,70,175,76,151,41,249,151,104,202,223
.byte 56,39,50,92,89,59,71,100,21,227,208,30,207,23,169,150
.byte 185,77,230,13,91,67,3,55,70,182,103,146,103,57,160,155
.byte 190,47,82,58,174,42,12,223,240,239,53,179,65,183,189,65
.byte 3,151,5,123,221,46,207,172,206,60,70,40,48,75,179,111
.byte 25,202,227,217,11,186,217,150,193,85,70,80,18,111,51,255
.byte 62,84,37,196,209,213,17,199,232,96,79,251,166,173,31,166
.byte 133,159,128,235,196,213,2,4,212,204,76,215,254,194,183,132
.byte 119,82,91,165,54,167,187,97,140,150,71,206,206,128,187,149
.byte 149,123,235,22,220,42,249,9,41,170,130,230,247,244,224,240
.byte 252,32,42,173,134,11,215,172,117,131,138,148,31,165,69,187
.byte 118,230,146,72,40,59,252,41,81,79,234,180,240,27,210,141
.byte 224,166,96,252,211,31,218,72,232,65,34,34,52,90,251,84
.byte 128,224,42,119,79,227,53,96,208,130,41,51,242,127,247,95
.byte 253,81,254,0,115,70,102,35,6,160,107,239,73,160,62,201
.byte 102,18,56,125,23,241,64,102,172,244,233,106,205,50,77,57
.byte 235,3,211,112,83,136,167,230,103,87,39,229,255,25,218,13
.byte 35,109,70,1,114,199,166,176,41,152,198,31,69,17,204,196
.byte 114,247,172,245,192,77,160,73,110,71,251,193,48,151,101,30
.byte 175,185,219,7,153,116,125,12,218,33,236,191,206,241,185,3
.byte 23,209,20,75,5,183,148,209,242,237,31,86,84,10,76,203
.byte 66,77,218,33,63,61,98,175,69,193,48,214,31,155,94,95
.byte 186,10,255,217,89,158,96,101,155,35,169,43,146,8,37,61
.byte 167,250,196,130,236,36,195,202,184,70,148,20,35,204,2,9
.byte 192,137,237,170,215,230,192,197,150,24,154,20,214,234,232,108
.byte 143,159,148,140,69,247,80,122,170,113,43,110,247,53,126,205
.byte 122,159,4,154,81,158,21,246,30,45,229,241,176,240,155,28
.byte 128,44,32,24,245,193,182,59,26,123,205,30,98,95,58,141
.byte 25,127,209,136,232,52,176,59,141,4,212,151,73,189,137,220
.byte 34,223,53,55,142,123,175,245,232,137,166,160,18,55,187,82
.byte 88,178,137,142,248,228,77,237,55,154,122,41,15,152,124,149
.byte 13,88,160,248,48,61,75,224,189,183,87,202,157,25,9,163
.byte 86,77,228,59,207,135,142,252,92,14,179,209,182,90,93,79
.byte 91,50,169,48,160,198,19,178,1,188,145,240,45,197,209,15
.byte 222,254,144,16,191,187,81,254,89,226,31,48,188,202,151,109
.byte 232,63,205,94,137,39,225,62,81,202,4,148,139,112,139,136
.byte 121,150,155,131,84,148,70,142,159,39,29,13,59,164,205,190
.byte 128,60,182,237,21,220,158,207,2,240,213,189,138,236,151,69
.byte 83,34,11,101,178,80,3,139,111,38,212,95,106,58,76,184
.byte 249,121,252,48,61,216,22,14,211,149,217,58,131,135,164,182
.byte 102,194,43,222,44,75,120,171,221,102,157,136,109,61,118,25
.byte 135,240,249,200,36,108,134,162,201,177,91,165,40,37,111,234
.byte 92,11,153,82,78,182,15,182,9,185,192,153,29,105,44,226
.byte 154,137,43,73,10,193,131,153,8,173,236,93,31,54,208,172
.byte 183,190,112,56,75,22,52,171,108,170,25,239,65,200,24,52
.byte 109,51,155,32,166,3,242,108,7,137,200,194,64,208,128,165
.byte 8,69,104,42,25,253,211,78,165,174,213,176,163,49,211,111
.byte 58,108,13,215,238,128,180,146,4,93,245,7,149,190,135,178
.byte 202,114,23,139,188,92,252,110,104,79,99,11,59,221,199,234
.byte 133,97,93,165,218,94,215,101,247,216,243,110,126,99,110,85
.byte 37,157,144,144,77,62,175,249,90,3,83,225,72,202,98,228
.byte 209,158,16,10,123,59,118,82,6,93,120,66,166,177,74,16
.byte 188,228,89,63,237,53,126,26,3,192,235,198,70,183,144,89
.byte 249,197,98,19,240,107,106,9,148,73,121,172,138,203,34,131
.byte 251,194,106,40,23,170,120,175,118,135,1,230,90,123,215,47
.byte 58,146,230,127,239,13,22,164,222,95,3,6,23,189,52,238
.byte 138,8,219,139,179,194,8,85,227,65,119,58,11,19,168,246
.byte 212,199,124,121,98,214,46,192,63,114,30,107,136,230,169,89
.byte 154,204,48,112,146,232,119,66,1,202,15,126,87,73,176,41
.byte 76,143,246,9,31,214,197,217,62,102,196,47,232,176,103,212
.byte 82,39,12,103,116,223,211,248,40,94,17,161,89,40,203,92
.byte 27,152,25,15,170,200,102,204,101,253,171,37,177,200,188,212
.byte 202,60,221,79,22,238,134,44,244,53,247,163,120,93,214,89
.byte 206,85,12,124,40,222,90,3,77,153,211,69,98,157,118,87
.byte 164,35,212,43,137,228,58,209,188,102,237,130,72,238,206,10
.byte 50,122,22,115,139,158,44,111,122,189,29,39,0,1,205,251
.byte 50,138,84,55,106,11,239,188,50,122,207,148,78,212,253,237
.byte 145,109,223,12,236,138,46,156,192,163,137,20,116,147,199,164
.byte 1,65,206,162,131,111,67,216,183,121,144,170,25,65,212,43
.byte 52,42,255,155,189,21,4,159,56,229,97,103,153,176,162,226
.byte 124,90,114,140,101,214,138,204,183,182,205,207,87,118,7,196
.byte 235,109,167,211,23,153,89,92,74,159,70,199,10,245,61,68
.byte 177,252,254,239,69,206,46,196,65,20,177,171,179,49,87,191
.byte 146,10,141,229,207,21,186,147,84,172,8,53,20,222,187,39
.byte 218,93,37,254,56,55,18,43,112,205,126,83,90,170,79,11
.byte 198,131,236,221,132,208,68,106,61,82,1,8,77,60,121,134
.byte 25,227,179,37,80,40,79,21,58,55,100,206,241,218,68,33
.byte 102,149,19,7,238,36,185,189,28,208,42,115,40,234,167,249
.byte 140,104,52,100,83,64,130,102,255,78,35,155,36,90,68,244
.byte 105,147,89,63,46,126,117,16,40,243,234,148,228,235,125,59
.byte 168,172,141,5,246,80,194,42,142,136,23,101,90,212,102,9
.byte 30,59,105,231,121,204,85,117,9,55,116,215,201,157,205,153
.byte 70,119,150,171,25,54,180,199,58,173,240,195,188,248,84,120
.byte 33,250,122,9,220,172,16,176,58,77,130,54,47,29,44,49
.byte 2,167,81,216,50,92,56,67,59,150,232,29,177,169,194,169
.byte 36,155,139,223,11,35,141,91,194,49,55,45,37,169,41,144
.byte 210,167,202,232,77,176,141,176,60,103,244,43,231,131,157,184
.byte 36,68,242,225,191,57,253,168,22,214,232,225,214,182,137,159
.byte 110,33,29,79,123,200,159,175,89,90,38,146,3,30,226,4
.byte 115,99,184,135,3,116,21,11,98,161,152,124,59,175,101,111
.byte 159,189,220,19,222,76,109,18,100,75,178,225,22,197,59,127
.byte 204,165,246,80,145,31,174,2,76,220,54,92,203,32,212,64
.byte 108,79,12,193,60,142,221,160,69,62,202,67,231,186,80,202
.byte 64,43,221,239,233,190,116,240,105,209,37,113,207,109,221,53
.byte 188,34,207,19,239,201,88,36,15,237,25,202,99,229,167,90
.byte 199,133,112,189,72,114,221,185,158,171,185,53,220,214,48,172
.byte 222,3,115,134,20,64,93,107,239,183,10,66,10,196,203,200
.byte 150,154,84,145,137,207,40,91,102,143,47,57,180,49,70,93
.byte 200,181,103,243,61,226,126,74,21,122,202,230,15,174,224,161
.byte 124,162,159,19,225,94,101,42,1,185,250,80,196,194,49,165
.byte 113,237,10,67,105,171,98,103,29,46,64,240,227,57,226,100
.byte 69,228,127,149,66,0,135,215,98,101,125,65,98,216,66,253
.byte 54,227,48,66,94,119,47,251,225,116,141,12,82,122,84,140
.byte 85,206,107,149,104,252,82,69,64,133,238,218,23,56,37,167
.byte 25,162,191,144,78,67,141,139,128,123,0,97,124,185,119,230
.byte 116,188,26,247,242,230,234,191,249,99,50,96,179,140,235,150
.byte 191,85,248,228,36,154,166,167,6,221,163,27,145,161,187,65
.byte 34,238,1,25,195,45,23,100,15,184,55,57,49,28,135,231
.byte 63,26,80,42,193,52,33,159,167,147,71,51,64,155,74,17
.byte 37,97,42,33,192,182,204,39,163,120,206,152,185,48,169,12
.byte 39,38,161,40,11,6,46,116,22,152,92,250,7,54,210,99
.byte 220,145,31,236,164,203,77,119,35,29,77,243,46,126,205,52
.byte 61,60,253,73,14,133,0,21,178,207,201,48,0,149,3,221
.byte 166,65,41,87,229,195,97,206,46,253,44,48,117,16,75,212
.byte 96,11,159,219,93,20,128,60,237,28,140,104,71,33,132,71
.byte 252,189,67,183,244,143,51,211,29,25,6,165,217,117,81,211
.byte 91,229,218,117,151,15,86,161,238,57,182,77,205,30,120,2
.byte 54,229,220,35,45,48,58,153,172,234,69,44,243,191,98,108
.byte 51,0,230,188,157,12,135,196,251,164,167,196,100,142,35,132
.byte 44,143,60,78,7,3,122,212,108,189,143,174,33,84,121,62
.byte 36,194,166,233,212,217,17,202,133,69,183,195,72,194,218,44
.byte 113,85,202,4,162,1,137,229,240,1,93,209,45,49,28,73
.byte 124,203,105,112,138,129,204,179,218,18,57,213,165,69,178,35
.byte 99,177,176,166,139,131,247,48,82,85,119,50,62,235,82,160
.byte 193,94,185,238,233,67,50,64,179,46,99,8,27,48,123,97
.byte 249,129,2,243,201,102,28,148,85,178,122,29,248,40,151,75
.byte 93,65,10,173,180,36,73,25,249,209,66,14,185,198,229,35
.byte 9,54,33,177,40,100,6,73,220,161,254,81,211,198,46,221
.byte 230,172,21,167,39,140,254,32,70,50,70,164,204,104,133,30
.byte 106,126,206,252,187,19,194,0,119,99,35,217,28,127,233,152
.byte 29,100,132,100,60,144,122,188,143,230,120,19,58,6,19,36
.byte 228,138,205,238,239,181,96,185,249,166,20,6,66,187,10,83
.byte 130,246,6,219,203,211,189,60,133,135,192,134,62,71,69,222
.byte 251,27,123,224,96,53,203,216,175,56,241,234,143,17,195,242
.byte 175,111,67,159,133,138,35,17,79,52,223,124,227,194,132,9
.byte 79,88,130,195,23,60,8,225,64,162,111,115,212,20,154,149
.byte 125,99,242,24,240,210,173,86,141,39,221,229,94,122,4,1
.byte 167,6,39,174,99,141,227,93,126,184,69,151,96,183,215,157
.byte 18,42,248,136,187,197,60,120,102,200,92,236,89,159,192,232
.byte 194,208,251,203,73,16,2,214,107,33,105,237,251,93,231,135
.byte 124,252,91,48,56,208,198,223,163,190,18,127,5,36,219,230
.byte 210,162,163,183,70,225,105,100,187,7,176,75,213,57,250,132
.byte 40,81,104,96,239,4,13,228,79,153,52,167,255,111,115,237
.byte 229,127,238,254,210,123,235,105,40,13,211,188,158,165,9,96
.byte 113,64,233,68,191,240,97,142,180,94,240,210,126,132,207,68
.byte 235,148,102,74,13,170,135,132,181,170,164,199,161,140,184,238
.byte 38,137,10,82,3,170,91,194,5,120,61,192,106,177,117,160
.byte 195,112,217,19,138,164,87,195,62,100,9,96,112,19,60,78
.byte 41,4,230,73,87,169,33,207,218,188,81,34,186,98,162,10
.byte 228,120,60,86,208,124,42,183,249,28,206,105,218,254,61,119
.byte 5,205,35,99,60,44,113,60,139,133,30,105,143,11,184,148
.byte 128,219,145,199,199,189,168,100,54,233,52,57,167,203,134,38
.byte 165,4,12,116,14,182,72,176,252,183,22,13,4,92,235,0
.byte 118,130,220,77,145,216,192,128,176,181,201,215,80,184,252,159
.byte 13,158,206,28,242,114,229,20,160,69,129,141,77,227,227,135
.byte 73,253,65,67,217,171,152,220,65,185,223,58,251,111,92,62
.byte 45,118,6,155,223,44,93,147,90,37,7,130,184,187,72,33
.byte 216,83,49,5,221,202,189,123,87,106,37,115,255,170,83,217
.byte 1,111,78,17,225,143,160,176,77,77,230,70,84,2,53,200
.byte 87,193,219,0,216,186,207,231,105,233,251,113,2,174,42,57
.byte 20,227,235,11,42,167,34,116,242,82,175,44,210,85,212,195
.byte 149,81,137,226,159,131,49,162,19,242,147,201,146,141,33,108
.byte 73,180,74,217,104,66,54,199,41,70,187,29,28,24,52,18
.byte 87,43,22,11,204,148,20,54,56,248,6,10,157,34,48,158
.byte 68,126,203,132,41,108,30,230,205,207,232,183,250,72,220,148
.byte 6,104,182,137,242,68,126,13,127,179,32,171,95,95,254,164
.byte 103,121,196,1,213,16,153,122,165,225,195,160,230,112,47,163
.byte 97,223,146,44,131,110,60,20,122,133,228,141,111,25,214,67
.byte 46,55,160,74,46,160,17,79,117,119,150,16,48,71,66,89
.byte 149,145,128,139,186,193,14,223,241,58,60,154,141,146,10,243
.byte 46,107,123,56,32,3,132,196,34,187,0,165,23,52,27,28
.byte 242,102,50,191,199,230,14,105,129,150,144,167,116,109,36,24
.byte 143,168,132,249,84,36,223,222,9,159,85,231,117,65,148,49
.byte 183,77,123,14,136,129,172,189,104,254,150,233,174,111,4,159
.byte 29,137,219,209,3,235,82,219,103,98,120,35,36,30,4,240
.byte 175,155,50,50,98,5,116,119,144,148,215,237,209,64,40,120
.byte 92,150,187,65,85,248,88,241,34,121,233,89,103,35,152,147
.byte 140,119,132,227,184,204,64,75,16,205,92,47,76,56,245,166
.byte 2,67,186,248,29,124,249,7,180,36,103,62,28,101,132,66
.byte 131,89,24,238,49,166,242,26,82,61,88,49,212,111,26,196
.byte 172,212,113,45,75,9,98,12,224,99,241,75,220,159,164,24
.byte 31,114,150,0,11,243,61,70,123,91,229,200,74,100,211,103
.byte 182,226,224,25,157,210,61,214,97,115,75,22,222,5,209,208
.byte 142,24,23,2,78,92,134,229,126,207,147,32,27,183,97,120
.byte 60,37,170,45,81,240,204,101,192,228,77,11,9,1,119,20
.byte 217,98,185,64,53,36,40,29,243,55,223,184,57,233,199,1
.byte 41,16,135,167,247,205,53,155,167,107,195,243,222,73,38,103
.byte 87,142,110,110,174,106,189,40,30,211,69,208,251,9,79,179
.byte 123,126,199,61,230,215,96,181,247,215,155,150,96,183,71,67
.byte 229,150,84,94,8,26,22,47,141,237,172,254,40,174,206,35
.byte 235,219,214,19,190,202,242,82,73,114,196,41,145,51,235,222
.byte 174,236,47,114,80,95,254,239,113,54,125,235,127,71,206,159
.byte 88,8,186,156,156,64,234,93,99,63,174,20,27,66,194,53
.byte 138,97,194,187,52,229,246,164,95,79,215,66,125,151,75,176
.byte 183,62,220,89,39,56,231,231,176,35,242,139,52,82,15,235
.byte 88,81,199,15,103,81,28,153,109,44,222,63,26,129,18,208
.byte 61,52,54,146,49,179,208,9,160,203,162,99,200,224,120,203
.byte 120,132,184,154,189,179,9,11,226,198,22,241,3,199,202,71
.byte 80,228,54,16,143,229,182,145,91,245,185,241,61,188,151,143
.byte 4,182,121,223,112,85,144,38,166,181,182,199,50,141,168,184
.byte 108,245,36,231,117,236,254,78,215,21,247,222,252,203,49,16
.byte 6,35,203,45,15,214,234,170,220,148,202,38,71,100,233,206
.byte 49,210,42,71,29,135,214,164,249,145,166,168,130,160,237,61
.byte 29,141,243,144,107,193,67,94,226,111,32,26,53,11,8,62
.byte 175,128,45,227,113,77,209,235,94,103,128,83,79,194,28,27
.byte 205,66,97,177,100,71,99,28,14,176,253,124,222,69,53,122
.byte 84,81,209,207,137,22,249,45,215,162,10,67,179,85,51,129
.byte 126,202,242,133,201,226,220,22,121,187,58,224,247,3,227,217
.byte 152,102,176,60,16,168,124,254,203,13,103,113,91,66,42,87
.byte 229,104,162,144,84,57,27,199,9,157,191,102,143,243,113,192
.byte 81,82,34,116,65,160,52,177,222,160,53,228,14,247,89,66
.byte 93,139,153,37,12,251,43,46,25,209,27,173,211,10,219,244
.byte 25,237,158,207,64,191,218,137,141,222,18,121,220,2,150,237
.byte 19,146,159,193,24,109,91,88,239,137,137,64,72,43,99,120
.byte 248,202,203,205,67,242,21,125,8,220,205,235,220,249,244,3
.byte 17,218,115,219,57,198,16,96,223,236,108,156,190,65,60,132
.byte 145,60,188,13,99,242,192,15,177,203,192,155,22,202,116,159
.byte 119,137,249,14,157,123,96,74,121,43,125,162,239,11,233,11
.byte 225,35,127,173,181,11,123,37,228,209,234,47,229,47,244,184
.byte 146,181,147,95,49,228,120,222,125,97,121,253,235,231,95,80
.byte 251,249,153,221,20,63,204,69,145,181,199,59,232,100,15,140
.byte 249,147,171,85,237,77,54,101,110,40,223,66,165,75,109,187
.byte 167,187,21,29,133,147,82,220,212,64,136,20,49,30,214,143
.byte 246,8,206,82,126,89,33,238,242,138,153,129,101,76,222,38
.byte 66,235,65,151,60,164,74,203,150,139,193,57,204,220,243,139
.byte 78,152,114,216,218,213,225,102,57,124,216,125,5,36,126,80
.byte 240,228,94,48,111,57,69,133,75,37,49,200,160,158,209,249
.byte 184,128,86,93,47,132,224,206,164,52,68,90,108,251,87,178
.byte 226,84,92,127,93,3,210,124,44,73,73,74,0,219,240,193
.byte 152,143,39,101,48,62,39,143,157,157,239,111,209,30,36,16
.byte 22,150,6,172,27,229,177,135,127,128,13,23,205,26,8,140
.byte 152,181,115,28,234,81,80,0,244,91,134,214,18,85,235,228
.byte 211,93,224,48,244,78,210,215,158,163,137,120,237,228,71,203
.byte 100,105,245,196,145,36,62,76,6,48,240,196,142,183,198,131
.byte 13,224,169,176,98,34,135,210,221,246,55,219,222,13,94,240
.byte 80,44,252,37,37,212,188,177,202,15,116,151,77,27,134,202
.byte 133,64,67,92,241,128,104,110,57,236,64,15,109,199,138,69
.byte 18,228,138,132,255,148,208,95,218,210,136,112,221,4,2,215
.byte 89,157,238,84,245,145,60,0,223,18,182,255,237,166,150,123
.byte 115,32,40,38,188,125,193,73,243,33,224,255,188,4,113,167
.byte 161,132,95,176,169,53,56,110,78,23,170,65,15,158,79,187
.byte 105,164,139,112,124,23,65,27,189,248,200,121,180,230,178,185
.byte 189,214,217,130,9,174,156,212,58,34,40,187,0,95,140,100
.byte 165,196,140,93,118,133,244,4,141,163,160,129,221,150,48,254
.byte 225,71,130,112,143,19,117,102,8,234,160,209,216,89,247,214
.byte 152,13,25,118,177,147,116,31,189,99,45,50,139,105,225,3
.byte 102,64,131,1,252,196,80,163,87,46,40,175,219,196,217,249
.byte 224,16,140,51,226,52,1,16,14,197,250,85,161,149,229,176
.byte 130,99,56,171,46,77,159,65,135,242,3,47,11,211,132,216
.byte 99,81,7,246,54,89,126,74,127,153,34,73,63,114,20,138
.byte 180,198,218,51,84,211,77,42,114,79,3,117,96,146,254,16
.byte 41,185,253,74,199,236,138,138,178,252,226,3,201,144,198,237
.byte 172,222,138,155,246,198,102,142,112,109,198,80,254,245,57,181
.byte 26,251,204,46,44,205,221,115,252,92,139,139,173,31,59,215
.byte 16,135,161,71,53,148,221,156,219,20,200,123,191,146,35,126
.byte 232,116,143,108,192,147,65,145,77,192,103,29,33,220,237,255
.byte 147,134,214,10,133,65,239,31,84,128,62,245,154,29,62,167
.byte 4,193,14,66,111,101,155,144,222,225,2,23,54,45,135,115
.byte 96,248,164,15,232,46,128,3,136,76,39,231,204,31,89,41
.byte 200,99,40,187,65,98,15,28,159,49,10,185,28,255,239,123
.byte 165,215,189,221,191,20,198,39,40,155,72,57,252,131,7,24
.byte 6,158,174,121,101,175,137,42,167,59,55,27,234,186,100,84
.byte 58,2,58,186,11,94,141,158,37,229,213,190,163,189,127,164
.byte 5,81,23,56,200,143,108,76,223,165,246,38,42,210,164,96
.byte 95,93,53,33,170,171,76,210,189,2,212,175,14,177,203,221
.byte 225,29,194,41,67,209,240,211,252,132,61,242,148,90,217,26
.byte 13,83,218,227,2,121,58,17,72,16,103,100,142,168,13,89
.byte 218,240,91,146,130,130,165,244,11,110,46,230,231,228,82,26
.byte 253,77,111,216,78,187,235,151,195,209,250,88,195,209,27,96
.byte 82,5,228,45,166,213,226,214,237,219,115,114,55,113,158,12
.byte 236,16,20,144,237,108,18,103,99,250,59,160,204,100,211,207
.byte 241,44,0,131,22,249,212,61,181,8,244,217,95,231,209,151
.byte 116,18,115,244,6,79,31,56,173,221,220,57,110,117,23,113
.byte 231,138,216,150,59,241,6,226,83,47,12,35,110,221,185,163
.byte 156,95,158,156,59,60,81,243,193,237,143,235,49,7,244,245
.byte 118,127,44,78,50,52,100,176,207,4,127,55,6,103,48,237
.byte 69,40,128,229,133,25,233,230,188,1,226,166,174,214,103,195
.byte 190,35,44,221,229,48,127,7,227,117,80,39,156,243,46,134
.byte 66,101,128,26,68,117,44,2,156,208,235,153,58,62,171,208
.byte 184,40,144,217,96,239,103,125,107,19,173,169,79,54,207,165
.byte 140,255,31,169,169,35,44,55,96,37,32,71,149,122,213,211
.byte 35,25,47,21,69,241,186,206,165,115,137,109,44,231,58,204
.byte 146,225,141,19,114,60,48,61,223,79,114,157,23,91,41,161
.byte 254,199,118,119,88,128,23,160,237,93,144,54,31,15,46,68
.byte 198,138,106,250,156,23,51,38,28,94,246,191,112,241,128,179
.byte 93,21,144,213,214,206,102,175,55,125,177,129,129,75,195,7
.byte 164,240,50,70,43,152,11,30,75,24,237,10,225,71,159,6
.byte 96,201,16,191,106,29,163,181,91,29,29,151,65,145,198,241
.byte 35,63,54,244,225,232,24,215,144,20,118,79,32,30,194,115
.byte 70,93,7,160,37,236,198,39,208,64,63,117,86,244,212,204
.byte 34,22,169,96,73,76,153,80,72,11,116,63,121,77,150,119
.byte 2,237,71,246,226,85,201,244,121,61,25,228,154,199,79,132
.byte 159,63,127,162,209,116,131,72,99,148,101,184,69,173,214,149
.byte 57,142,67,199,120,159,217,225,242,237,252,42,23,167,130,81
.byte 97,113,60,68,239,49,102,162,79,4,103,154,82,116,27,216
.byte 211,218,184,123,86,48,159,88,93,11,239,175,247,227,35,27
.byte 103,184,176,76,17,74,242,130,120,65,106,193,10,47,83,42
.byte 235,60,56,64,15,23,109,39,233,188,74,110,162,218,133,169
.byte 144,83,212,102,142,30,216,132,73,2,64,60,230,181,88,60
.byte 227,221,208,30,25,179,153,116,63,48,238,154,191,144,154,98
.byte 250,177,222,178,39,46,252,14,75,24,193,60,131,53,125,156
.byte 200,189,220,168,248,197,65,88,187,58,217,240,138,165,17,169
.byte 135,248,207,185,51,140,209,60,3,36,63,241,187,39,60,110
.byte 230,58,83,234,18,23,57,91,5,76,41,84,11,217,205,53
.byte 244,218,96,245,180,127,181,45,29,65,161,245,202,51,173,117
.byte 104,117,124,127,78,154,225,135,5,119,140,25,86,108,196,244
.byte 118,247,110,144,212,70,248,147,214,56,209,133,78,57,186,164
.byte 200,36,38,141,230,26,72,206,50,55,5,117,36,201,193,189
.byte 200,77,251,234,127,214,99,250,11,189,229,131,91,106,149,38
.byte 165,227,202,112,242,112,194,250,11,129,20,255,5,235,38,84
.byte 81,65,233,118,28,121,156,191,74,86,192,117,46,39,215,97
.byte 32,66,228,105,135,175,117,183,191,8,110,16,120,249,159,197
.byte 184,116,190,5,72,183,179,141,171,95,118,0,80,128,224,8
.byte 217,127,68,80,11,114,68,103,3,190,39,199,18,32,85,39
.byte 127,102,2,139,81,123,144,195,20,239,189,185,188,170,88,161
.byte 111,197,156,244,3,250,221,170,150,251,5,227,228,190,149,16
.byte 25,38,195,147,188,84,255,162,133,38,235,74,249,225,248,204
.byte 254,217,0,35,184,71,75,198,169,157,39,8,104,119,202,9
.byte 175,226,214,57,72,101,32,46,90,69,102,93,10,55,32,13
.byte 41,129,76,80,213,9,86,43,11,183,16,151,124,227,37,251
.byte 82,106,41,216,44,253,242,131,206,93,244,98,71,113,166,180
.byte 108,106,92,161,190,185,24,168,100,76,108,11,204,28,167,22
.byte 23,106,199,46,58,228,126,62,136,70,168,202,119,104,62,71
.byte 65,33,24,124,181,158,161,185,77,32,237,69,68,185,43,248
.byte 18,218,11,155,183,134,91,248,114,53,227,187,209,22,198,210
.byte 127,210,43,133,239,21,34,231,197,127,155,19,9,91,129,233
.byte 194,160,127,141,4,219,91,74,134,169,134,255,23,205,159,134
.byte 190,246,218,145,23,82,120,50,4,77,102,214,241,7,192,185
.byte 41,32,177,231,42,114,152,105,103,187,49,252,217,222,127,191
.byte 87,119,184,49,124,209,14,61,75,148,247,85,242,61,11,161
.byte 15,40,106,172,76,107,188,235,220,108,121,55,177,154,236,49
.byte 136,253,220,134,162,64,155,85,122,135,67,87,125,169,194,67
.byte 197,59,75,110,107,215,59,229,232,240,138,180,59,66,15,248
.byte 122,204,136,212,168,150,6,57,69,79,28,43,104,39,167,244
.byte 48,213,57,133,231,141,80,218,232,165,196,77,34,117,160,108
.byte 208,172,4,98,56,103,148,73,110,100,196,11,50,26,199,12
.byte 86,143,73,52,59,103,78,170,109,69,67,160,179,247,32,145
.byte 38,136,164,38,243,104,232,51,253,107,64,50,244,204,122,169
.byte 70,7,197,35,65,42,68,132,45,152,80,115,101,105,76,39
.byte 170,158,220,149,251,183,6,49,65,226,122,236,177,29,191,62
.byte 134,91,138,132,184,57,220,0,198,46,49,246,58,52,154,223
.byte 3,31,18,207,50,158,2,117,219,17,90,207,246,189,197,192
.byte 75,193,209,204,50,210,231,9,83,68,41,126,186,45,129,109
.byte 139,128,110,219,46,210,96,64,64,237,156,17,231,221,86,46
.byte 92,171,47,129,91,164,0,39,68,152,12,106,167,187,13,164
.byte 3,99,182,156,190,124,28,10,249,226,136,233,240,20,149,180
.byte 92,22,39,193,94,22,155,129,130,131,154,38,63,76,8,254
.byte 2,196,16,201,185,245,4,125,197,102,28,88,1,39,173,192
.byte 154,85,35,7,168,231,204,253,112,208,41,162,14,179,50,149
.byte 97,121,133,254,148,82,62,97,141,115,234,154,154,116,158,173
.byte 83,186,172,35,174,107,122,81,139,86,35,120,205,116,103,242
.byte 77,17,83,174,161,103,7,148,123,5,140,235,75,58,203,198
.byte 0,246,174,6,95,192,153,109,129,132,121,178,141,155,114,166
.byte 91,88,241,191,130,101,84,122,115,151,176,130,176,154,80,112
.byte 165,252,11,8,122,171,240,40,160,117,103,64,42,212,242,209
.byte 72,36,106,142,82,218,65,37,241,58,19,35,160,245,150,68
.byte 218,72,250,190,99,189,25,157,104,237,94,74,230,123,2,184
.byte 79,104,176,150,162,213,199,8,35,222,92,221,146,148,129,7
.byte 115,253,243,157,20,184,19,172,204,1,69,180,208,36,85,243
.byte 32,238,58,150,159,57,102,153,231,247,62,74,170,134,147,171
.byte 209,216,41,115,172,149,37,115,196,188,115,171,141,7,249,89
.byte 222,157,207,33,180,231,85,205,39,171,95,135,161,11,99,164
.byte 205,244,156,236,184,127,22,19,119,5,139,153,87,92,252,210
.byte 111,27,245,95,193,96,19,118,235,156,207,6,242,150,219,178
.byte 70,143,220,153,72,166,119,214,229,183,9,145,188,202,158,235
.byte 163,183,33,146,172,177,27,154,205,165,64,138,40,54,101,177
.byte 90,241,198,243,33,166,62,27,244,138,36,16,40,159,37,211
.byte 64,75,153,184,62,160,7,175,78,254,153,148,52,30,65,205
.byte 219,148,103,152,135,103,58,160,237,15,59,47,99,249,146,243
.byte 55,18,138,192,248,102,113,243,136,195,215,84,154,61,231,137
.byte 56,200,120,55,186,111,190,204,164,221,55,76,70,122,150,60
.byte 204,14,46,83,63,89,191,97,200,164,29,154,135,117,152,83
.byte 141,250,157,24,64,186,152,81,30,171,150,168,227,22,154,140
.byte 228,68,103,186,214,213,51,108,138,119,114,119,212,251,154,194
.byte 224,247,41,147,149,60,223,101,129,219,145,56,30,63,205,121
.byte 155,1,132,215,11,143,170,202,98,142,2,233,107,79,64,245
.byte 133,137,77,174,84,122,80,149,27,242,22,183,168,57,29,156
.byte 126,91,38,248,249,13,61,71,22,9,77,198,161,237,174,17
.byte 11,114,163,33,251,18,185,83,173,15,26,42,66,165,169,137
.byte 222,236,190,76,221,224,255,223,45,129,162,54,225,135,218,227
.byte 234,172,40,126,171,221,95,218,144,56,8,132,41,182,9,209
.byte 225,62,141,114,92,9,68,119,102,153,63,41,57,105,239,240
.byte 224,76,77,235,80,116,230,108,199,175,119,16,252,127,183,2
.byte 59,115,58,97,153,221,184,246,87,125,183,191,103,28,65,20
.byte 128,11,76,12,72,152,17,21,254,24,16,42,74,125,176,70
.byte 123,144,128,234,235,195,169,20,5,68,149,66,238,5,61,75
.byte 210,24,4,85,120,253,214,212,166,130,220,33,99,79,74,142
.byte 217,185,120,161,247,215,228,27,159,140,120,112,4,186,198,131
.byte 232,247,48,159,62,175,130,90,123,68,143,73,15,171,134,138
.byte 51,207,92,194,236,188,186,3,221,138,121,26,237,98,196,116
.byte 137,89,159,217,87,237,229,249,7,85,67,161,253,219,243,146
.byte 118,39,248,166,95,56,180,189,0,90,185,76,134,244,141,35
.byte 103,49,8,95,210,32,203,81,170,103,146,173,51,17,187,180
.byte 252,91,17,79,171,19,77,191,103,101,166,200,27,149,164,85
.byte 12,33,147,94,92,226,92,4,49,110,235,212,178,219,68,149
.byte 139,9,251,60,83,157,233,185,233,43,161,247,156,156,168,73
.byte 187,68,251,60,188,184,18,150,218,106,157,113,119,86,242,112
.byte 226,20,246,70,170,101,234,80,109,53,80,52,207,168,54,148
.byte 172,3,103,3,173,235,214,122,174,72,207,69,178,218,178,3
.byte 30,6,23,65,42,61,149,33,164,85,79,237,48,183,63,223
.byte 142,171,25,225,65,54,245,236,170,135,145,33,188,65,31,85
.byte 2,88,9,176,75,167,213,124,203,92,243,114,245,191,51,137
.byte 223,108,52,222,90,28,16,238,240,245,240,217,143,253,92,19
.byte 167,12,182,119,117,124,185,69,66,101,115,77,92,212,20,156
.byte 162,37,54,181,114,5,148,69,49,111,104,76,93,203,130,238
.byte 36,118,196,176,182,54,17,170,211,150,202,191,56,235,37,21
.byte 195,185,65,79,187,44,115,249,85,248,74,224,84,103,157,249
.byte 140,127,186,175,209,164,243,189,172,236,225,197,2,54,179,7
.byte 236,1,161,236,70,50,117,247,175,4,150,86,76,250,172,42
.byte 121,98,44,82,52,143,242,238,15,30,35,116,56,230,253,150
.byte 157,240,224,214,27,177,43,169,180,93,57,15,116,78,227,187
.byte 249,60,148,191,221,89,110,170,170,213,138,1,190,189,152,86
.byte 25,197,103,164,68,42,210,136,14,11,24,173,57,227,41,158
.byte 148,47,123,54,46,131,214,243,105,128,148,227,97,42,233,199
.byte 15,3,88,130,159,253,132,228,10,248,26,242,239,165,79,15
.byte 132,57,28,124,158,68,221,192,149,81,235,24,145,56,19,243
.byte 210,22,122,119,184,170,54,3,10,114,65,194,196,28,102,166
.byte 208,172,239,167,112,185,141,103,130,227,97,100,101,104,137,34
.byte 164,199,34,160,228,160,133,93,107,42,160,52,4,30,31,176
.byte 227,28,121,165,221,238,87,38,91,172,119,162,178,202,157,35
.byte 201,81,58,22,94,51,232,238,239,10,183,46,69,150,58,176
.byte 137,57,83,173,183,37,142,209,93,237,95,204,174,61,82,71
.byte 206,21,65,21,187,182,84,244,206,145,22,54,26,42,216,130
.byte 46,236,188,239,243,15,58,177,107,1,117,40,37,132,30,195
.byte 101,218,119,1,159,227,15,186,171,234,65,137,233,133,76,135
.byte 125,35,212,183,100,169,122,66,190,48,53,185,114,101,204,53
.byte 219,193,35,252,31,153,31,156,29,13,58,155,217,122,150,13
.byte 142,193,150,38,59,32,11,59,219,243,49,32,173,175,239,125
.byte 147,100,219,195,148,132,140,146,144,146,3,143,143,103,17,236
.byte 77,208,8,213,140,25,105,152,10,159,187,228,211,233,253,46
.byte 211,57,41,80,113,156,58,95,55,196,170,208,75,139,163,112
.byte 72,174,33,95,209,109,32,255,178,25,159,248,0,125,201,251
.byte 89,135,59,183,51,52,252,148,108,168,10,173,108,169,134,147
.byte 210,7,159,250,210,174,61,86,127,245,155,231,190,186,215,46
.byte 232,125,241,46,153,28,229,130,13,240,41,211,66,27,100,249
.byte 110,64,81,224,98,4,147,84,51,205,33,6,238,88,85,137
.byte 201,104,56,14,53,228,197,30,60,30,155,182,155,151,199,31
.byte 132,254,149,231,217,110,96,239,223,48,22,171,86,164,235,2
.byte 36,196,180,138,62,157,117,115,219,79,176,213,62,33,6,188
.byte 124,84,146,166,73,186,7,139,167,147,233,206,89,1,75,117
.byte 60,217,178,115,130,54,170,233,163,37,178,99,124,88,73,145
.byte 140,80,163,124,12,164,233,236,201,165,24,203,87,184,81,33
.byte 179,30,222,149,50,121,192,26,10,224,191,162,182,121,181,155
.byte 55,146,130,55,48,226,172,244,69,91,183,177,76,105,241,109
.byte 26,158,44,61,28,44,223,219,164,159,192,192,23,99,119,120
.byte 224,16,250,122,105,31,14,155,112,84,200,30,88,117,205,45
.byte 168,192,84,146,164,237,114,121,178,137,3,217,110,151,112,41
.byte 249,70,190,80,139,50,31,131,94,18,47,52,93,38,88,153
.byte 182,171,16,181,67,45,36,138,244,93,168,228,81,105,167,120
.byte 186,169,15,59,103,3,251,202,177,221,63,136,208,220,151,211
.byte 204,92,129,0,251,157,139,26,24,48,152,93,202,174,180,44
.byte 194,122,99,141,42,7,197,49,31,57,150,6,130,58,238,221
.byte 71,253,62,180,39,173,149,20,69,146,65,203,86,15,239,7
.byte 167,204,17,83,154,185,148,23,199,10,197,121,114,238,74,12
.byte 178,12,10,239,151,84,82,56,90,142,7,137,167,83,69,170
.byte 172,207,181,180,109,75,8,118,99,12,36,99,0,101,149,249
.byte 5,191,192,55,185,167,248,88,140,161,9,54,247,5,224,217
.byte 227,11,151,29,118,102,77,98,59,105,114,210,123,220,203,150
.byte 97,93,252,10,190,59,229,59,101,193,135,188,122,65,57,7
.byte 179,185,4,129,188,146,50,50,2,3,165,255,136,154,37,67
.byte 245,150,88,50,243,170,233,243,203,91,10,204,97,162,16,183
.byte 120,75,41,50,152,215,180,224,154,200,74,114,30,86,204,24
.byte 218,71,146,202,47,132,61,135,145,28,21,145,243,17,178,106
.byte 121,40,145,222,182,15,122,45,103,27,127,159,217,168,25,98
.byte 175,218,106,52,46,127,94,180,124,38,37,215,88,3,242,185
.byte 111,217,131,248,220,178,162,74,171,229,55,128,38,151,22,159
.byte 247,220,20,228,117,140,209,106,157,16,184,55,78,48,12,251
.byte 106,110,123,208,198,82,62,57,198,105,192,153,108,33,5,252
.byte 153,192,229,85,83,114,62,219,113,94,95,190,42,160,190,134
.byte 51,206,215,181,23,97,239,62,79,254,176,210,213,53,139,2
.byte 143,6,41,151,8,165,105,146,140,164,136,38,163,59,212,188
.byte 82,68,143,204,128,177,88,170,79,227,90,186,136,3,51,154
.byte 246,204,68,149,80,70,155,4,191,189,75,102,185,161,27,82
.byte 40,27,132,176,108,15,109,147,125,49,215,64,124,136,97,249
.byte 146,182,73,63,188,182,181,173,212,18,192,34,15,164,242,86
.byte 88,7,175,246,129,119,147,111,85,64,186,129,234,168,5,102
.byte 243,125,172,198,135,80,101,242,132,102,170,49,166,3,180,240
.byte 29,15,34,56,204,33,158,110,232,30,239,48,223,30,108,221
.byte 74,197,123,87,16,102,0,56,44,119,216,23,137,125,233,17
.byte 106,111,207,230,117,15,30,75,163,253,137,89,171,44,86,17
.byte 211,17,56,162,90,94,251,52,184,28,39,76,22,114,100,20
.byte 42,30,68,245,118,234,76,72,192,134,1,1,146,252,13,183
.byte 86,34,186,225,77,236,211,210,178,86,82,210,38,237,137,143
.byte 9,93,172,236,33,77,138,86,219,228,100,42,236,168,241,132
.byte 51,89,195,43,82,148,26,236,202,223,230,32,179,222,137,136
.byte 109,75,23,255,236,247,81,131,235,167,204,88,138,22,154,76
.byte 200,55,160,195,46,62,54,25,166,161,228,183,108,118,36,235
.byte 180,215,190,202,54,169,81,96,64,216,194,90,16,91,190,255
.byte 4,123,64,149,42,91,236,116,231,145,125,104,31,240,204,227
.byte 42,117,174,203,78,22,250,145,159,4,48,86,123,20,227,74
.byte 242,202,41,167,151,17,223,51,68,127,43,193,88,206,249,163
.byte 39,10,74,156,241,103,35,241,229,127,58,90,22,12,11,169
.byte 183,57,171,215,25,174,206,19,244,181,25,88,110,28,72,104
.byte 92,132,3,171,236,5,73,41,65,195,50,250,2,158,95,76
.byte 108,168,72,232,97,154,4,161,253,219,54,128,142,39,20,56
.byte 188,250,15,188,194,110,104,81,126,222,215,24,97,212,221,135
.byte 81,57,223,222,74,4,129,96,177,96,52,243,49,70,201,253
.byte 24,102,33,214,254,112,33,1,91,158,40,80,17,26,65,31
.byte 146,47,242,217,95,219,140,181,124,99,69,169,27,211,5,3
.byte 139,201,105,80,106,171,29,158,243,246,184,11,12,38,31,84
.byte 194,185,140,188,92,160,30,6,145,2,212,61,137,138,36,2
.byte 236,69,62,79,33,112,207,123,34,119,37,101,31,217,225,202
.byte 86,118,189,174,108,179,4,209,63,1,149,49,225,37,47,236
.byte 13,246,189,239,129,205,238,20,131,25,103,29,81,112,167,119
.byte 53,255,99,115,33,118,150,244,166,225,32,52,45,97,44,83
.byte 76,83,121,40,176,84,151,210,255,64,138,223,237,3,248,208
.byte 70,130,235,150,128,162,18,10,111,193,226,44,156,105,98,248
.byte 155,130,237,56,232,203,252,251,33,215,169,71,8,149,57,198
.byte 171,11,26,172,240,155,224,232,158,220,39,238,100,250,86,31
.byte 137,86,5,192,212,15,58,163,188,249,49,185,11,182,89,122
.byte 240,86,47,91,126,218,13,100,183,69,83,15,80,251,229,95
.byte 245,23,251,198,113,162,120,234,219,32,198,235,220,185,106,15
.byte 184,164,148,213,156,169,171,10,114,190,80,83,130,124,224,71
.byte 240,169,59,244,144,55,207,208,233,191,59,44,26,57,81,173
.byte 102,75,28,106,99,108,73,123,237,79,165,113,101,128,112,108
.byte 229,109,199,84,147,77,158,244,214,151,248,110,59,62,179,196
.byte 90,133,18,227,68,112,38,242,49,178,60,242,237,153,248,24
.byte 152,68,168,180,102,22,237,94,200,99,205,182,122,52,180,139
.byte 67,226,63,12,99,69,59,245,82,206,85,234,34,196,143,220
.byte 54,235,155,96,109,84,154,48,116,234,244,234,108,79,30,72
.byte 45,51,133,176,188,103,51,58,103,168,71,180,18,237,16,207
.byte 3,243,224,83,251,4,34,29,17,89,155,167,145,130,158,243
.byte 71,167,60,202,170,121,221,86,153,49,220,20,224,26,51,54
.byte 221,208,212,121,214,120,106,80,8,80,208,203,54,243,186,149
.byte 48,151,18,121,69,9,233,241,187,205,10,24,165,60,237,235
.byte 109,228,191,22,92,149,82,120,180,250,105,56,115,120,13,225
.byte 218,37,196,112,140,9,167,40,76,85,108,194,102,111,196,236
.byte 32,23,248,55,168,188,184,132,46,123,248,237,245,51,206,177
.byte 139,148,87,208,129,83,43,175,78,94,19,247,200,119,55,232
.byte 1,56,198,18,184,30,199,60,231,168,229,12,211,236,172,200
.byte 23,9,36,215,120,54,132,89,93,103,105,209,117,73,18,71
.byte 104,177,47,78,186,143,196,187,89,202,119,9,191,171,112,169
.byte 201,93,98,203,144,29,76,186,177,138,113,3,108,20,15,91
.byte 119,29,203,167,161,210,214,56,69,76,133,31,215,0,197,128
.byte 71,156,147,4,48,85,177,2,235,252,19,8,245,40,90,132
.byte 7,83,148,135,74,131,98,137,250,76,146,23,184,80,166,39
.byte 60,23,248,70,250,244,49,193,0,192,0,232,1,219,181,227
.byte 200,251,80,161,48,92,151,111,249,100,2,253,245,139,215,228
.byte 43,46,138,207,251,67,31,245,22,40,255,114,155,162,126,240
.byte 181,90,167,227,207,25,126,100,170,21,82,151,113,240,199,152
.byte 39,86,147,184,253,184,226,214,207,240,240,164,180,100,180,154
.byte 252,8,15,63,123,223,194,128,125,11,99,56,112,68,240,115
.byte 144,241,167,228,221,19,159,198,128,240,184,88,221,200,223,10
.byte 250,120,214,143,80,182,98,95,189,105,79,1,238,14,44,221
.byte 232,93,0,241,77,5,133,100,200,203,224,141,105,161,52,163
.byte 18,141,38,246,217,231,51,56,98,248,216,134,251,235,156,150
.byte 103,122,8,81,181,215,166,221,109,121,186,113,94,156,183,88
.byte 43,143,223,23,83,215,201,123,81,0,198,108,161,61,32,225
.byte 211,22,195,199,6,254,104,183,243,35,251,58,44,201,186,116
.byte 143,140,27,142,98,176,240,28,123,59,84,83,143,230,136,36
.byte 123,88,127,163,235,101,201,156,217,164,234,87,135,161,30,58
.byte 146,166,168,248,195,92,102,204,55,242,242,111,94,92,225,75
.byte 146,214,44,188,108,229,164,139,91,173,251,48,163,117,193,243
.byte 107,137,51,74,141,23,153,107,113,138,9,155,255,237,71,207
.byte 92,3,160,234,6,213,201,60,241,167,91,55,206,94,243,245
.byte 172,161,84,118,132,244,193,202,252,252,157,25,44,206,143,68
.byte 88,202,31,76,98,163,72,101,189,90,117,73,201,9,219,3
.byte 75,77,179,92,61,176,63,48,194,89,156,113,141,43,84,88
.byte 223,238,46,247,202,248,82,210,195,169,13,229,90,156,142,54
.byte 161,188,242,103,211,21,49,99,146,113,153,1,42,244,244,110
.byte 83,250,23,238,138,131,5,233,30,4,176,65,123,0,221,100
.byte 115,249,138,116,182,208,103,248,72,130,225,172,187,160,193,189
.byte 26,177,126,116,204,183,70,174,223,175,15,159,103,61,178,232
.byte 194,132,103,149,97,161,13,235,193,1,145,87,84,203,147,147
.byte 227,183,184,106,104,224,246,120,123,44,127,156,21,227,139,91
.byte 232,175,202,3,75,66,83,158,35,160,12,254,47,52,181,238
.byte 80,184,177,110,6,102,110,126,11,125,106,120,132,224,86,190
.byte 1,139,181,14,141,136,101,223,189,24,76,14,113,68,44,221
.byte 164,6,51,68,165,20,169,111,115,66,223,199,72,62,221,184
.byte 240,211,132,171,125,232,170,113,211,84,52,177,65,54,57,125
.byte 2,235,62,15,20,40,158,189,43,10,122,22,68,213,34,228
.byte 144,157,157,102,84,132,72,68,171,146,162,193,159,146,84,131
.byte 62,251,130,81,247,243,162,231,247,238,227,13,103,191,11,143
.byte 109,92,41,41,137,61,3,248,209,198,59,5,182,116,215,172
.byte 191,147,253,60,113,52,49,68,248,12,110,144,213,57,38,181
.byte 137,139,200,234,240,169,7,87,11,237,130,163,183,16,122,6
.byte 50,142,175,160,242,225,187,172,243,170,66,156,30,243,232,54
.byte 122,42,115,38,130,12,200,72,58,229,149,45,82,224,89,139
.byte 171,89,253,155,99,57,254,231,212,96,58,207,74,84,94,100
.byte 66,105,242,92,4,112,90,102,216,37,112,230,158,134,145,74
.byte 90,142,200,175,205,100,111,208,53,4,72,160,228,200,21,195
.byte 161,7,149,109,105,210,227,60,223,15,176,102,45,172,61,80
.byte 136,81,49,53,124,193,116,56,232,88,46,74,38,239,124,160
.byte 16,170,213,107,26,80,24,102,31,214,131,229,99,60,81,149
.byte 95,101,36,121,104,151,189,185,63,8,227,203,105,37,14,120
.byte 255,134,127,249,183,122,1,210,121,222,167,31,163,105,164,38
.byte 170,25,55,208,44,212,199,15,139,57,137,19,206,237,149,149
.byte 127,187,177,133,11,176,174,33,38,22,241,31,53,6,24,167
.byte 131,244,1,99,119,77,121,141,225,183,174,65,197,41,104,94
.byte 183,20,63,200,148,145,46,220,225,232,242,109,111,79,220,174
.byte 63,111,27,148,173,16,173,181,167,236,165,241,163,127,63,147
.byte 18,247,14,15,231,231,127,197,228,175,99,16,255,30,192,198
.byte 7,119,231,184,142,7,221,85,85,200,201,62,103,53,179,100
.byte 222,46,143,64,141,120,69,63,203,95,23,64,34,18,236,220
.byte 180,186,157,118,237,189,45,81,198,45,75,108,8,203,126,177
.byte 122,88,246,77,243,120,55,143,160,238,46,144,83,205,157,127
.byte 49,249,110,27,86,237,98,115,62,184,123,16,51,118,104,62
.byte 191,59,231,151,218,140,76,253,18,205,106,76,28,204,9,113
.byte 115,24,41,52,171,33,229,66,26,81,102,204,228,81,38,97
.byte 227,244,200,234,205,110,68,197,192,126,201,189,68,39,104,67
.byte 139,184,131,111,31,217,136,52,168,80,121,98,60,51,48,167
.byte 196,72,234,7,5,68,44,102,58,109,16,235,80,185,155,126
.byte 76,235,74,246,197,183,250,151,99,136,254,107,101,192,74,76
.byte 206,245,155,42,69,79,41,56,212,152,252,200,174,208,151,151
.byte 191,207,204,70,28,41,253,173,234,94,81,154,158,149,173,93
.byte 222,155,16,86,106,242,201,119,213,79,195,96,19,50,100,158
.byte 159,180,61,11,45,103,116,127,141,65,200,173,233,117,98,2
.byte 238,196,124,254,35,101,134,24,202,106,243,187,123,49,70,53
.byte 73,240,202,128,250,19,35,40,28,217,73,154,156,92,39,8
.byte 168,194,113,171,236,146,31,228,174,90,217,29,152,70,103,181
.byte 87,220,196,168,133,118,52,130,30,253,71,168,214,35,139,247
.byte 104,248,146,182,112,240,148,129,3,173,242,165,6,238,13,254
.byte 192,64,51,200,253,106,89,215,14,227,166,17,38,96,186,93
.byte 158,170,8,74,63,96,253,199,31,153,7,19,173,245,40,233
.byte 120,162,254,119,186,64,10,148,137,201,216,40,108,136,80,172
.byte 219,220,25,251,74,11,88,222,177,128,214,201,160,44,187,193
.byte 84,4,79,24,213,227,208,199,41,77,62,136,129,27,76,236
.byte 23,27,107,110,228,119,237,26,87,205,243,0,115,53,97,113
.byte 7,51,37,180,149,29,21,60,9,116,231,107,243,61,111,24
.byte 91,229,85,134,131,50,146,149,20,55,95,84,101,170,204,66
.byte 177,251,116,120,158,59,126,241,97,153,197,127,255,105,197,73
.byte 191,6,68,73,27,153,166,62,11,14,92,91,21,79,95,17
.byte 42,193,224,51,244,240,211,91,159,78,70,100,102,47,62,27
.byte 168,38,185,168,57,229,224,36,59,173,189,65,165,223,194,47
.byte 243,244,67,29,60,8,81,201,27,45,52,140,135,172,57,171
.byte 25,112,77,151,101,102,241,247,232,168,248,26,112,126,133,110
.byte 103,129,224,220,95,255,128,49,17,155,79,81,153,252,83,148
.byte 103,191,165,104,62,187,131,21,86,192,37,242,160,167,207,31
.byte 105,93,5,230,141,103,177,221,14,73,223,102,0,175,160,148
.byte 73,173,142,181,238,74,171,193,111,250,36,95,224,86,218,37
.byte 46,230,73,183,225,134,83,241,143,1,83,91,222,185,142,124
.byte 169,152,126,133,213,72,99,122,55,14,135,5,124,224,133,150
.byte 221,84,45,181,244,96,62,187,236,59,74,246,50,24,82,13
.byte 116,188,175,170,137,160,187,226,116,133,97,49,67,140,201,8
.byte 249,114,180,74,241,81,153,42,55,169,11,80,134,95,232,41
.byte 18,198,44,11,166,33,115,192,0,34,206,249,194,166,44,124
.byte 104,149,210,211,65,242,193,145,170,42,182,189,227,44,69,30
.byte 204,77,160,169,44,239,142,220,221,129,119,83,1,87,117,70
.byte 97,76,165,142,214,4,134,179,190,142,84,240,39,182,156,91
.byte 224,40,128,240,121,115,88,94,150,92,28,173,96,246,38,64
.byte 10,87,249,1,225,99,240,158,12,219,167,109,152,232,56,0
.byte 157,253,201,126,193,16,197,105,240,185,40,213,166,119,198,84
.byte 133,242,88,74,245,237,195,191,55,126,15,12,251,226,30,88
.byte 37,68,189,62,202,212,165,81,37,48,14,193,10,179,183,213
.byte 156,17,229,25,125,176,149,237,176,47,61,121,61,216,68,59
.byte 63,104,100,183,238,169,251,172,125,233,194,157,169,241,255,155
.byte 182,16,232,180,17,178,194,29,193,218,226,122,18,112,100,2
.byte 239,238,140,35,6,242,156,212,224,7,194,162,128,151,32,128
.byte 84,91,27,237,174,100,90,178,79,117,136,99,148,229,96,15
.byte 233,205,193,73,3,196,53,151,140,229,61,96,105,193,21,105
.byte 68,103,48,142,15,177,116,205,219,91,148,141,167,65,149,167
.byte 65,231,129,79,202,88,106,189,185,22,161,107,177,81,224,229
.byte 252,151,126,185,136,86,127,170,247,211,8,254,162,231,186,225
.byte 62,26,250,157,203,100,224,237,27,204,226,75,209,163,152,41
.byte 110,36,184,237,230,156,76,191,228,45,141,38,208,129,200,207
.byte 155,34,5,84,238,212,27,249,40,100,88,88,90,216,202,250
.byte 113,152,149,225,221,38,134,104,196,7,3,8,31,69,68,115
.byte 77,182,193,61,191,233,27,51,83,12,163,190,36,238,3,21
.byte 130,76,160,7,44,246,117,172,34,19,173,218,249,54,129,222
.byte 168,111,72,135,42,200,104,69,117,167,214,51,146,196,102,69
.byte 216,197,113,113,244,135,34,105,23,253,85,222,193,134,62,50
.byte 113,1,251,84,209,202,104,204,205,30,247,112,74,20,68,8
.byte 199,23,127,68,197,198,241,102,121,33,49,136,7,35,136,19
.byte 10,58,68,65,232,210,242,94,156,197,172,255,128,82,3,135
.byte 18,219,200,81,102,182,98,87,4,147,94,177,9,173,238,17
.byte 7,168,112,34,162,184,1,137,60,44,163,22,162,81,73,184
.byte 50,59,179,195,83,223,40,91,136,254,160,199,240,229,19,43
.byte 150,131,153,243,93,88,2,220,141,4,27,82,52,102,36,218
.byte 167,52,188,236,190,144,158,4,165,189,230,86,46,49,66,59
.byte 35,189,40,9,96,95,129,80,24,166,207,187,103,198,179,166
.byte 237,124,174,115,164,111,206,210,0,16,146,18,11,234,51,17
.byte 10,238,220,41,136,23,26,141,105,36,121,17,53,175,218,195
.byte 18,18,87,219,241,45,179,205,164,17,42,188,212,3,234,57
.byte 43,6,36,127,82,249,58,72,0,216,35,227,152,198,105,101
.byte 244,103,1,223,72,181,66,56,85,32,208,194,189,248,150,97
.byte 47,11,218,189,157,224,91,107,83,143,221,235,0,36,62,24
.byte 211,148,100,154,145,220,110,177,65,96,79,159,130,137,202,220
.byte 171,44,210,26,172,70,41,146,198,154,213,231,180,216,38,21
.byte 120,253,113,94,108,77,234,213,230,86,199,215,44,130,205,121
.byte 147,71,150,88,102,146,115,40,187,48,135,186,115,186,19,58
.byte 184,227,228,239,142,73,41,249,71,172,112,53,61,36,239,49
.byte 120,162,136,184,32,200,14,112,241,103,248,207,143,142,65,41
.byte 136,116,104,67,164,194,134,86,7,245,49,191,118,4,16,94
.byte 151,1,61,57,187,233,243,175,227,126,7,41,145,33,49,84
.byte 94,138,77,6,63,191,8,162,125,91,217,197,243,30,133,212
.byte 20,217,121,158,247,10,121,126,172,15,187,23,88,146,220,66
.byte 210,105,102,34,78,40,126,247,73,16,193,54,71,203,93,123
.byte 213,72,139,207,28,205,108,15,150,158,17,32,116,238,11,143
.byte 141,2,120,36,43,66,226,161,159,194,31,154,99,13,238,133
.byte 17,17,192,227,123,22,139,206,36,101,4,171,70,229,138,40
.byte 16,80,92,202,117,197,222,51,232,69,148,16,176,127,161,124
.byte 110,51,171,147,79,118,173,187,103,60,106,178,188,74,36,94
.byte 91,5,143,181,135,132,173,104,255,139,85,173,106,180,21,134
.byte 71,95,106,76,159,242,37,205,200,83,88,17,75,228,63,68
.byte 109,68,6,30,27,218,58,46,182,23,149,43,185,244,195,52
.byte 158,213,230,185,26,222,151,162,69,235,92,219,194,164,213,90
.byte 167,7,254,172,156,167,251,166,247,128,123,89,58,201,1,162
.byte 183,235,109,165,230,59,15,53,165,186,116,97,69,200,106,139
.byte 121,131,9,114,45,193,173,46,33,233,30,124,166,59,236,233
.byte 145,64,47,8,139,9,54,16,59,77,216,90,241,202,218,162
.byte 31,155,223,77,64,234,224,166,212,224,111,53,233,224,177,57
.byte 78,3,191,56,116,31,179,204,67,11,145,234,189,177,149,177
.byte 26,100,199,45,20,135,39,197,239,3,133,124,194,44,63,210
.byte 206,102,95,156,250,170,115,42,68,176,60,62,216,192,213,104
.byte 11,95,136,78,220,193,199,11,199,207,137,255,151,206,67,241
.byte 191,136,202,18,253,154,66,84,114,234,237,98,203,166,156,202
.byte 169,31,196,191,5,71,207,196,94,229,107,47,230,14,181,188
.byte 40,183,122,50,145,222,236,10,174,143,120,194,120,83,19,113
.byte 71,2,85,86,97,58,235,193,19,143,102,127,114,186,226,87
.byte 192,39,37,145,226,66,132,226,123,77,241,165,200,169,234,95
.byte 167,217,172,8,50,208,135,73,211,233,224,12,126,11,213,56
.byte 133,11,218,21,243,252,129,32,29,55,78,154,121,152,219,0
.byte 165,5,96,161,174,40,240,213,192,232,29,194,88,86,77,57
.byte 204,118,173,222,244,175,180,179,251,2,67,164,214,167,147,210
.byte 79,111,118,47,57,24,208,186,47,61,108,165,38,129,155,218
.byte 171,83,24,232,230,219,240,101,83,170,219,179,77,231,44,84
.byte 177,133,120,145,255,223,213,234,40,200,137,186,63,71,191,35
.byte 209,210,65,255,37,209,2,32,35,189,27,86,108,239,136,215
.byte 84,241,20,143,191,201,176,11,23,228,248,20,90,68,252,164
.byte 70,223,26,115,84,69,226,185,231,70,68,11,49,96,198,174
.byte 244,218,142,215,86,182,213,147,243,28,127,124,143,122,163,42
.byte 213,198,206,174,169,232,195,170,155,114,105,239,233,248,219,250
.byte 165,239,43,59,171,12,156,191,105,21,16,233,168,17,27,18
.byte 182,125,149,30,159,227,225,66,105,148,83,8,125,91,144,91
.byte 69,171,128,204,24,145,165,27,234,234,2,30,190,124,148,170
.byte 119,157,147,245,160,109,49,48,208,147,49,255,94,220,8,200
.byte 108,112,100,107,254,240,239,117,197,47,97,197,242,95,76,246
.byte 14,59,92,84,124,29,126,9,224,197,173,114,54,63,2,105
.byte 54,245,97,180,128,156,204,46,245,180,231,84,40,155,24,124
.byte 176,85,131,162,251,75,227,170,65,239,234,246,171,164,225,163
.byte 9,79,170,66,153,4,209,181,61,122,117,143,209,174,67,190
.byte 14,1,237,198,204,75,118,165,227,233,202,143,209,187,47,118
.byte 126,212,214,177,226,111,245,67,174,163,26,200,155,186,94,57
.byte 187,84,152,92,184,171,127,2,210,33,68,174,152,192,253,227
.byte 54,112,95,62,80,151,94,52,127,171,178,233,25,172,46,219
.byte 216,223,45,205,57,198,44,107,112,5,133,164,31,8,170,178
.byte 246,212,96,167,232,39,28,220,130,253,79,162,237,160,204,159
.byte 158,255,136,27,31,108,153,80,111,192,140,41,4,115,42,225
.byte 156,146,14,227,140,193,26,90,125,177,208,157,44,161,51,208
.byte 42,88,54,129,47,124,39,76,239,233,163,26,118,84,79,64
.byte 250,138,162,253,14,17,70,171,32,78,250,166,225,83,238,130
.byte 71,229,117,226,212,38,232,10,7,43,181,254,94,62,57,214
.byte 171,157,151,56,43,72,73,211,153,76,131,23,176,52,5,20
.byte 215,118,57,172,244,53,140,23,74,201,42,226,115,84,102,149
.byte 139,100,136,78,7,142,77,2,61,108,88,78,239,194,174,37
.byte 60,177,88,192,108,202,81,232,183,94,186,236,94,119,32,180
.byte 179,65,173,116,1,123,130,81,160,207,90,149,252,168,45,16
.byte 57,44,112,116,19,226,189,177,78,39,121,123,143,156,18,92
.byte 7,23,73,138,56,110,114,214,111,136,86,36,143,91,242,197
.byte 200,49,135,39,237,129,21,136,9,210,120,165,242,116,150,135
.byte 51,51,253,140,61,60,214,62,235,118,55,202,53,146,255,195
.byte 195,255,79,194,61,206,73,254,37,90,76,251,29,250,109,116
.byte 98,106,197,41,76,255,8,136,137,242,243,231,177,80,251,54
.byte 37,244,150,63,228,110,94,12,238,3,126,76,176,181,38,169
.byte 202,73,247,98,39,135,226,60,166,79,169,67,227,44,63,229
.byte 145,184,163,90,197,193,126,110,173,48,212,194,219,58,27,65
.byte 63,210,157,157,137,178,81,200,99,143,51,25,114,16,103,209
.byte 251,60,169,50,181,57,180,123,189,17,176,252,59,68,168,119
.byte 19,38,34,72,202,48,188,154,114,176,141,221,224,10,18,209
.byte 115,221,113,146,64,247,137,97,203,214,147,155,249,164,220,74
.byte 58,216,71,167,60,210,122,0,61,40,0,48,209,15,77,176
.byte 151,34,123,243,35,17,111,137,58,136,190,188,130,196,179,114
.byte 170,190,205,78,143,77,114,144,158,82,152,175,166,135,183,156
.byte 185,228,33,191,241,47,0,45,147,217,57,41,113,64,97,167
.byte 199,25,220,170,175,219,157,114,254,22,94,165,16,214,34,40
.byte 21,140,147,231,231,101,86,56,182,116,64,48,231,23,92,122
.byte 7,59,106,191,159,199,214,146,212,26,185,9,3,243,132,189
.byte 11,102,232,123,110,10,106,86,188,165,37,185,180,196,56,61
.byte 230,150,210,82,233,138,203,206,2,124,141,68,94,20,241,85
.byte 214,222,42,95,217,119,158,89,132,28,95,167,182,155,71,228
.byte 182,25,252,116,194,128,115,196,167,55,49,203,160,199,71,30
.byte 10,239,117,25,83,177,252,98,45,6,56,224,10,180,233,151
.byte 3,92,227,191,204,151,137,13,214,177,154,76,180,135,13,53
.byte 211,115,95,101,156,168,98,113,180,200,127,9,64,200,144,236
.byte 8,90,199,138,70,53,197,94,190,115,83,26,189,219,241,90
.byte 25,23,53,0,69,117,212,102,189,30,97,101,49,248,32,116
.byte 50,146,150,192,68,41,28,151,236,67,7,17,189,111,172,50
.byte 46,134,151,10,44,160,138,182,48,203,137,242,131,42,117,201
.byte 55,225,15,106,40,222,78,134,224,48,104,3,64,252,209,37
.byte 196,163,226,0,61,85,32,212,242,148,45,6,61,158,172,250
.byte 209,83,85,221,164,97,197,161,133,60,133,215,236,207,31,8
.byte 241,221,153,123,30,112,224,186,234,84,208,217,222,254,184,50
.byte 34,16,21,180,159,149,195,44,3,253,255,68,90,46,78,122
.byte 224,241,29,189,115,174,142,51,237,227,243,232,174,187,119,31
.byte 105,104,95,15,184,159,70,121,226,164,216,115,122,246,174,57
.byte 219,52,20,116,101,78,167,218,2,92,214,206,145,238,96,71
.byte 66,68,137,59,5,138,158,159,151,2,185,191,231,61,216,31
.byte 186,188,213,176,210,226,161,42,150,12,198,249,7,175,8,197
.byte 67,35,170,239,111,215,83,39,150,208,92,84,127,109,96,93
.byte 143,14,117,140,194,86,63,124,223,192,137,205,16,200,243,139
.byte 187,135,240,213,0,32,147,118,18,7,232,233,173,253,239,90
.byte 61,80,73,191,58,188,152,216,205,21,102,232,213,56,177,89
.byte 23,68,91,130,150,64,70,181,187,186,5,60,51,224,202,1
.byte 210,25,165,35,22,217,84,12,219,28,34,237,141,10,31,21
.byte 133,237,109,208,185,114,169,138,135,245,224,110,234,241,25,71
.byte 86,42,43,82,137,15,148,5,37,94,13,214,43,149,142,147
.byte 97,65,13,215,199,89,187,225,103,128,113,159,237,96,221,133
.byte 122,215,135,152,106,97,207,93,111,120,71,140,39,23,154,15
.byte 34,238,171,34,6,28,54,97,112,164,66,47,188,35,33,232
.byte 244,239,108,60,161,221,151,44,83,4,203,173,31,162,238,194
.byte 255,201,142,199,7,68,42,223,53,199,37,150,85,124,85,84
.byte 10,12,68,124,133,201,147,198,193,34,102,229,36,115,142,145
.byte 15,144,240,165,43,13,153,143,239,234,174,198,147,209,183,165
.byte 227,86,4,69,149,61,5,159,241,142,65,173,28,59,120,223
.byte 196,149,223,121,190,36,103,243,229,30,102,90,147,210,169,241
.byte 193,15,180,209,182,170,98,38,47,106,27,36,26,213,167,109
.byte 176,164,79,205,41,119,219,75,172,62,67,65,169,118,203,22
.byte 202,92,116,107,71,71,96,125,9,250,167,113,211,96,235,69
.byte 136,5,77,236,250,150,56,96,189,105,23,209,190,189,40,199
.byte 103,81,98,83,90,146,133,239,233,33,215,42,205,129,133,244
.byte 104,43,109,225,16,172,118,48,163,16,111,141,193,168,117,92
.byte 17,207,155,188,246,150,2,202,12,2,110,151,79,120,30,143
.byte 33,198,91,134,172,50,128,182,14,13,255,200,104,19,209,148
.byte 110,168,235,50,184,214,140,178,17,244,25,254,227,41,119,191
.byte 6,159,228,212,120,200,240,57,190,150,57,130,53,111,97,170
.byte 12,36,192,234,64,207,0,239,186,84,57,38,74,12,174,56
.byte 104,149,4,39,13,61,205,195,206,101,50,78,105,239,77,30
.byte 207,187,106,126,233,222,175,105,158,105,97,210,89,134,55,206
.byte 71,253,187,109,255,193,245,111,102,254,196,253,155,237,31,181
.byte 60,233,231,44,43,183,42,152,156,88,102,152,157,212,229,21
.byte 185,42,189,147,141,246,5,219,230,81,196,94,83,35,135,83
.byte 113,150,18,191,193,200,180,100,124,203,79,89,145,146,105,45
.byte 169,212,55,30,1,168,49,108,232,246,44,119,24,140,199,209
.byte 88,85,88,60,89,111,73,241,233,51,90,95,80,98,66,244
.byte 191,56,135,233,173,86,240,189,130,187,123,34,176,150,117,251
.byte 128,186,31,208,210,162,10,28,197,160,137,200,54,106,52,236
.byte 199,211,239,74,167,193,68,219,205,248,48,61,75,138,217,9
.byte 21,221,23,78,160,124,58,74,145,183,95,164,148,145,168,133
.byte 202,230,46,181,171,89,193,186,99,105,35,78,148,90,215,34
.byte 127,195,148,31,29,114,117,194,131,231,141,128,177,251,94,102
.byte 240,146,134,1,244,150,172,124,66,45,246,230,249,92,181,197
.byte 199,53,77,2,62,65,19,74,33,36,155,104,208,39,244,145
.byte 5,168,58,40,115,50,244,72,160,88,222,169,241,97,184,47
.byte 109,64,242,175,197,121,202,251,226,97,141,245,230,231,117,87
.byte 8,132,142,181,21,210,59,75,108,73,104,120,12,197,112,96
.byte 5,19,2,132,59,159,129,132,159,47,20,198,52,248,166,224
.byte 214,26,69,43,48,125,194,82,176,115,111,6,94,127,230,67
.byte 10,231,65,24,76,232,170,68,5,245,36,121,106,187,7,19
.byte 64,89,43,225,104,185,42,208,33,22,129,102,139,197,254,53
.byte 64,104,165,45,221,32,237,43,81,49,190,156,159,166,39,253
.byte 127,241,100,133,31,158,137,107,44,121,250,25,1,220,166,95
.byte 83,131,0,103,157,159,44,76,54,139,12,68,182,72,63,246
.byte 198,15,32,241,129,99,239,158,53,139,1,191,157,213,80,235
.byte 57,43,24,33,183,165,163,126,204,237,90,180,138,246,195,16
.byte 238,162,255,158,66,172,122,158,30,59,188,204,107,139,206,188
.byte 177,235,46,208,98,50,119,101,160,147,211,95,239,250,105,204
.byte 106,84,151,189,223,112,21,161,224,236,170,113,158,101,108,255
.byte 180,154,55,130,244,125,110,70,110,3,173,165,77,93,104,66
.byte 151,164,186,25,70,190,154,112,30,207,193,122,98,35,90,124
.byte 249,229,205,217,39,13,109,189,251,144,195,178,242,147,187,236
.byte 58,138,6,224,38,53,244,202,50,210,14,200,41,180,229,147
.byte 246,75,7,107,116,197,28,176,172,252,183,10,124,70,229,2
.byte 196,106,236,44,7,22,244,155,157,71,118,169,57,131,7,117
.byte 46,26,139,89,155,174,116,189,227,73,205,108,133,42,143,134
.byte 56,28,110,245,135,86,34,219,250,114,122,224,56,207,27,75
.byte 79,111,167,229,68,69,244,187,14,56,202,56,26,171,146,18
.byte 189,81,0,78,212,128,99,6,102,12,81,216,48,239,82,158
.byte 37,93,88,245,189,114,16,255,227,126,20,90,239,215,130,62
.byte 42,137,232,147,185,83,187,193,210,30,13,14,130,37,183,2
.byte 234,176,173,240,154,53,164,241,43,205,80,183,208,67,241,130
.byte 16,121,144,240,48,88,161,38,204,186,120,56,231,173,99,104
.byte 188,201,221,221,44,146,123,203,218,203,123,175,198,206,236,2
.byte 149,166,237,64,236,176,119,61,164,82,3,154,254,239,102,92
.byte 78,13,42,3,110,239,208,135,84,45,69,8,224,206,210,141
.byte 118,66,189,98,29,68,213,195,107,252,223,166,114,19,124,103
.byte 212,228,75,99,229,109,76,230,75,150,213,82,129,21,8,203
.byte 52,245,176,156,216,120,152,12,80,157,34,29,71,6,185,128
.byte 115,213,9,238,98,115,217,249,129,171,124,222,48,176,140,75
.byte 71,230,126,104,187,55,163,138,30,50,11,188,105,232,136,62
.byte 222,121,186,177,59,246,56,65,50,207,239,73,188,196,165,139
.byte 178,142,33,168,37,62,140,189,95,95,232,45,49,134,72,39
.byte 206,121,135,55,106,120,40,17,111,240,133,64,129,214,143,88
.byte 116,122,247,27,184,74,66,34,42,216,119,234,21,15,137,234
.byte 196,197,223,105,40,204,93,231,140,213,234,164,21,204,204,223
.byte 201,234,37,38,128,3,199,138,228,51,15,50,236,84,174,9
.byte 51,25,229,66,64,118,207,195,4,221,15,65,71,71,25,100
.byte 115,202,51,22,193,90,209,219,79,39,123,122,224,111,167,150
.byte 54,234,4,1,234,200,31,229,60,66,145,184,123,159,254,52
.byte 205,35,112,21,147,136,208,116,126,101,115,111,43,203,110,182
.byte 165,4,73,88,130,37,80,62,76,95,3,37,243,251,95,71
.byte 228,125,135,182,107,196,50,116,30,254,221,60,152,92,250,27
.byte 38,9,123,217,92,118,101,247,161,186,98,91,106,88,3,246
.byte 200,30,98,222,41,133,16,64,29,53,233,186,100,244,251,1
.byte 217,63,138,87,254,181,144,95,131,195,50,83,109,10,110,244
.byte 68,35,133,161,99,204,168,162,188,134,67,98,199,106,104,192
.byte 164,50,254,246,36,139,187,60,32,169,136,40,137,179,106,89
.byte 249,6,145,106,173,34,221,134,102,33,171,220,173,235,176,234
.byte 45,238,72,149,18,26,235,74,29,229,234,98,75,195,165,194
.byte 135,227,152,244,122,95,216,168,210,185,230,52,72,47,63,132
.byte 216,20,147,126,33,75,154,60,207,7,161,211,128,23,192,25
.byte 205,82,215,195,107,246,19,240,154,124,157,132,173,103,4,148
.byte 132,241,185,242,224,71,62,94,175,115,191,151,247,26,130,3
.byte 238,135,27,186,85,197,220,133,169,8,8,157,46,183,138,7
.byte 8,220,199,127,12,15,41,199,222,144,121,241,189,203,120,66
.byte 79,221,173,105,128,239,37,76,46,132,222,117,30,172,153,68
.byte 101,3,48,184,216,103,164,40,138,200,143,236,46,212,178,163
.byte 224,206,203,43,48,102,192,216,188,192,36,143,22,130,24,159
.byte 208,198,56,13,86,61,184,186,46,129,66,247,142,224,130,171
.byte 74,10,62,85,147,229,42,110,44,32,251,167,165,29,119,119
.byte 137,118,109,23,122,218,44,5,168,218,47,82,97,83,255,11
.byte 228,95,216,64,227,215,74,206,171,175,16,198,101,130,52,88
.byte 161,147,41,240,133,144,107,42,59,45,224,221,43,232,11,34
.byte 228,39,81,79,191,58,58,170,11,253,106,37,110,218,246,163
.byte 92,234,154,223,211,42,67,7,46,245,245,177,182,93,56,159
.byte 100,60,212,46,219,235,191,198,30,93,89,4,1,35,214,166
.byte 192,133,107,32,186,183,63,207,134,1,19,15,46,43,162,244
.byte 218,239,226,168,211,195,46,48,92,151,152,145,41,186,115,227
.byte 129,233,123,81,13,233,217,58,146,172,21,178,16,60,128,102
.byte 143,119,11,17,1,87,182,80,104,32,120,108,152,28,29,253
.byte 206,17,116,186,194,204,29,205,158,5,138,144,99,236,81,149
.byte 87,117,104,83,64,140,12,252,243,166,5,35,250,219,71,43
.byte 94,39,170,224,172,104,202,16,69,38,55,87,209,53,1,160
.byte 51,28,204,111,30,19,196,85,211,128,103,164,245,7,151,41
.byte 67,212,194,126,50,253,95,137,22,222,47,134,137,128,237,66
.byte 253,162,37,92,176,200,63,217,35,180,60,58,77,106,87,11
.byte 187,238,203,95,102,100,255,114,209,91,133,121,248,200,174,20
.byte 103,134,51,79,183,83,160,218,149,88,119,15,120,243,181,179
.byte 156,46,237,160,176,195,132,200,167,172,183,212,103,191,0,247
.byte 247,209,194,247,186,193,188,62,199,220,228,178,113,170,73,200
.byte 21,252,147,103,151,190,245,163,105,145,90,18,130,228,227,179
.byte 160,52,126,212,146,100,153,173,175,187,217,107,173,240,164,24
.byte 112,206,245,144,80,54,192,86,100,50,120,116,53,30,230,168
.byte 176,228,211,183,30,249,210,41,202,155,249,155,130,14,160,86
.byte 202,13,189,116,1,206,21,184,83,51,14,127,219,60,58,86
.byte 129,81,224,140,101,216,249,91,102,108,129,236,192,116,31,24
.byte 148,13,39,141,244,214,105,242,163,106,122,154,10,140,94,63
.byte 170,197,39,219,239,135,36,20,233,90,104,249,6,39,82,198
.byte 117,55,90,41,222,238,5,196,212,28,8,147,233,57,48,114
.byte 73,212,112,220,66,97,92,68,18,56,21,53,109,234,131,78
.byte 96,24,74,175,114,167,40,174,75,153,76,207,110,214,5,249
.byte 111,180,4,134,39,198,214,62,107,7,138,197,104,107,106,72
.byte 159,104,50,198,239,82,175,243,34,248,251,134,183,5,243,12
.byte 215,14,71,141,203,125,26,40,83,191,113,243,120,182,106,117
.byte 186,136,226,91,218,56,51,81,221,20,199,39,160,221,175,13
.byte 122,48,152,15,97,43,181,217,120,220,53,20,136,246,208,88
.byte 41,107,127,233,47,162,101,156,67,56,101,91,125,219,123,52
.byte 147,58,36,18,27,139,0,177,93,232,188,203,26,164,131,198
.byte 155,9,33,192,246,210,229,161,97,72,41,247,233,21,156,173
.byte 196,20,138,194,96,20,175,18,213,116,244,226,216,55,60,237
.byte 244,73,4,249,94,101,170,100,2,248,223,23,244,61,50,125
.byte 23,41,215,42,26,165,115,57,157,213,199,255,181,38,55,82
.byte 225,22,236,235,11,101,25,251,132,252,74,119,106,109,61,34
.byte 218,145,106,168,46,82,139,199,188,83,44,154,65,11,205,111
.byte 65,179,34,50,124,23,234,20,76,198,187,110,182,63,164,70
.byte 4,115,126,64,187,47,115,29,211,179,161,95,254,5,250,242
.byte 165,157,87,95,114,197,229,165,21,29,242,165,205,94,53,11
.byte 139,88,176,211,117,190,43,178,86,149,90,46,177,56,70,179
.byte 94,248,242,51,169,142,16,190,244,207,195,42,73,222,100,119
.byte 157,207,70,30,10,239,109,102,140,80,209,72,242,221,131,218
.byte 201,88,147,142,226,135,91,242,20,8,220,193,171,46,212,112
.byte 6,193,210,146,38,145,120,171,230,153,219,206,17,33,4,97
.byte 242,89,74,60,240,29,116,253,180,60,252,3,154,71,55,186
.byte 148,91,217,142,60,191,52,89,194,128,96,94,220,77,200,35
.byte 72,195,23,122,104,78,184,211,87,212,161,142,45,181,225,102
.byte 16,64,178,227,206,96,136,105,94,233,196,56,125,154,2,221
.byte 71,58,160,186,93,210,50,49,192,178,201,125,96,148,165,169
.byte 127,126,161,153,148,70,43,209,168,154,7,38,53,83,72,250
.byte 19,193,3,58,184,134,225,152,166,40,155,229,139,96,232,23
.byte 218,250,60,229,201,115,181,27,172,100,56,58,112,57,238,83
.byte 12,119,31,151,68,231,17,196,187,92,160,119,77,167,201,101
.byte 104,24,166,187,147,230,67,233,205,14,67,115,135,28,229,103
.byte 73,61,165,235,161,172,75,186,172,179,155,246,91,65,51,154
.byte 234,114,24,196,40,162,33,245,198,157,106,9,47,88,148,25
.byte 43,198,196,189,88,142,127,248,118,213,241,34,82,235,111,133
.byte 7,10,192,18,236,241,61,30,131,192,224,156,198,62,170,226
.byte 9,131,120,30,159,188,227,145,146,71,166,187,111,8,213,37
.byte 36,21,154,254,179,98,148,65,227,77,43,205,48,106,163,208
.byte 93,44,96,3,133,196,200,211,183,133,65,83,160,149,87,239
.byte 133,41,235,158,164,190,165,96,124,197,78,7,123,182,1,146
.byte 19,28,36,166,128,74,7,131,253,230,59,243,50,49,25,132
.byte 75,208,69,215,61,136,123,66,4,229,106,159,98,88,254,81
.byte 145,201,222,94,108,203,156,165,252,60,13,149,159,64,250,242
.byte 137,220,7,171,136,198,114,215,164,26,67,108,179,240,174,125
.byte 222,23,131,6,161,12,113,248,123,32,128,33,128,42,97,143
.byte 39,53,13,24,26,133,74,89,131,254,216,80,144,109,161,37
.byte 229,22,245,66,122,230,75,62,142,172,160,54,76,117,157,35
.byte 231,65,208,139,197,195,100,153,38,78,184,148,157,86,174,96
.byte 126,35,83,226,57,64,142,72,19,47,42,41,123,173,194,223
.byte 78,166,122,231,24,24,82,50,22,195,220,1,58,173,28,57
.byte 113,145,210,234,187,75,203,76,123,92,105,29,12,74,174,234
.byte 8,3,48,242,49,217,161,139,153,151,212,92,203,4,53,155
.byte 68,123,146,140,38,229,175,46,167,139,179,61,199,25,132,110
.byte 32,133,54,183,17,232,87,139,75,24,141,207,141,181,27,61
.byte 119,177,185,116,199,161,202,156,222,12,33,102,119,206,215,223
.byte 85,124,79,62,232,240,254,49,198,9,10,253,212,143,253,238
.byte 125,25,11,213,92,227,226,99,59,198,186,155,221,85,113,68
.byte 191,208,135,6,193,94,32,115,154,243,54,144,228,194,165,21
.byte 74,4,232,69,200,140,175,170,74,58,190,133,209,183,127,224
.byte 197,65,162,94,128,236,8,53,200,132,146,140,170,74,38,246
.byte 84,3,177,85,129,247,207,93,60,253,110,7,205,135,235,184
.byte 33,50,108,190,19,206,210,8,234,36,6,156,76,130,83,15
.byte 18,84,162,93,68,167,60,173,204,167,254,147,65,138,179,236
.byte 196,35,166,203,216,56,232,138,34,82,216,65,165,141,92,167
.byte 200,7,8,41,40,184,72,159,106,171,244,34,9,95,247,77
.byte 169,130,171,124,62,26,81,2,78,53,218,33,195,45,5,204
.byte 233,115,202,3,243,193,182,125,78,36,153,203,121,66,29,202
.byte 26,89,112,160,78,107,116,160,135,216,112,239,109,164,180,204
.byte 98,132,10,197,99,152,148,225,141,233,40,227,225,89,15,252
.byte 248,67,196,121,36,57,255,78,185,197,230,7,249,152,194,183
.byte 249,38,251,10,180,220,88,208,78,62,229,146,33,38,31,139
.byte 253,105,42,231,71,51,154,206,119,164,23,55,138,130,176,63
.byte 19,94,190,237,90,118,191,155,96,38,62,248,159,186,7,243
.byte 115,151,53,249,228,153,15,60,236,175,153,62,147,34,251,77
.byte 92,115,190,96,137,225,168,192,22,146,247,240,243,187,170,159
.byte 159,243,6,149,135,129,22,201,163,199,242,20,81,123,80,190
.byte 114,44,173,170,245,64,238,84,147,235,185,252,254,239,17,144
.byte 124,33,10,229,73,99,173,14,189,152,249,195,110,220,49,109
.byte 218,176,61,157,164,158,95,170,22,240,62,200,141,195,2,141
.byte 58,225,172,157,31,156,43,95,154,9,170,232,98,93,219,137
.byte 82,60,99,62,52,1,192,54,154,207,36,247,20,243,180,237
.byte 117,73,116,176,147,124,6,17,151,255,108,1,104,187,207,174
.byte 40,89,59,172,250,143,42,183,154,95,124,208,29,149,195,225
.byte 109,210,129,136,220,138,243,176,155,99,171,108,31,186,194,201
.byte 239,45,183,206,115,17,26,171,13,116,27,103,146,185,229,134
.byte 38,72,238,83,54,150,45,34,198,159,107,68,95,141,22,51
.byte 122,244,146,192,194,60,240,195,209,27,143,80,109,189,206,96
.byte 38,39,117,166,234,166,84,195,53,85,61,102,196,143,176,150
.byte 225,92,27,131,153,39,216,114,160,59,96,228,244,65,178,196
.byte 127,41,2,180,132,135,239,52,86,31,0,247,148,128,62,72
.byte 106,87,226,139,53,9,207,101,227,215,68,75,174,80,115,17
.byte 158,138,43,224,83,44,253,197,20,7,109,80,163,168,222,47
.byte 240,3,186,46,16,215,46,108,203,43,127,154,148,215,77,88
.byte 165,80,90,193,44,149,134,24,175,129,105,81,125,51,155,130
.byte 3,118,148,200,46,203,58,121,63,145,188,122,241,225,20,14
.byte 235,177,86,156,9,159,155,88,102,6,238,63,37,102,18,33
.byte 252,164,104,186,226,24,204,120,81,129,226,160,144,116,239,126
.byte 70,77,2,206,7,38,162,87,170,53,206,129,35,254,88,178
.byte 82,248,154,11,205,193,249,104,196,85,130,73,152,95,143,201
.byte 48,77,214,45,112,167,252,168,129,108,188,192,49,172,12,156
.byte 45,136,197,223,159,116,201,224,209,204,113,156,91,244,20,142
.byte 18,64,67,147,236,106,242,139,243,3,192,71,159,28,125,123
.byte 231,129,106,151,16,31,194,173,26,81,11,6,69,20,146,225
.byte 186,99,97,144,239,23,191,32,163,143,29,172,61,116,98,166
.byte 211,53,219,68,165,248,98,138,49,96,78,179,173,240,193,65
.byte 236,12,27,41,238,59,101,243,226,194,125,11,79,53,183,188
.byte 59,50,88,34,108,28,22,105,181,227,240,161,8,159,122,40
.byte 238,167,82,169,26,225,253,110,161,146,7,120,116,12,144,52
.byte 37,159,157,52,177,32,19,187,212,33,132,255,57,27,202,222
.byte 166,28,63,243,121,126,228,228,84,218,15,178,64,75,126,213
.byte 168,190,17,178,122,200,124,206,66,217,28,36,170,11,136,216
.byte 217,98,177,28,177,255,164,9,188,98,198,227,237,93,170,223
.byte 228,233,63,67,133,28,51,76,52,80,210,178,20,83,15,243
.byte 123,246,175,114,141,0,185,106,229,251,94,220,135,57,22,128
.byte 228,243,97,203,64,61,176,22,249,13,130,156,141,54,127,119
.byte 151,0,152,176,197,197,91,162,87,69,226,182,226,7,245,19
.byte 169,190,124,155,132,74,44,21,225,184,146,251,9,33,86,15
.byte 45,142,159,118,163,36,237,116,191,159,253,75,47,182,11,108
.byte 150,90,42,168,176,211,49,75,164,194,249,163,29,219,252,38
.byte 137,90,28,207,251,85,92,171,215,18,66,100,208,156,53,200
.byte 149,251,209,201,133,254,167,141,13,86,192,121,121,37,178,224
.byte 123,179,129,100,47,47,241,91,245,166,30,28,192,174,18,87
.byte 2,215,174,250,218,61,30,52,53,240,14,194,135,217,128,217
.byte 70,243,5,232,129,60,55,89,86,181,102,54,120,67,48,193
.byte 48,167,130,221,129,115,193,110,123,73,61,69,74,132,10,124
.byte 98,33,158,255,247,110,158,247,2,151,96,169,230,154,96,29
.byte 22,223,147,26,120,20,155,180,20,194,79,104,132,17,198,42
.byte 34,221,112,202,204,178,77,160,107,115,44,85,107,105,20,113
.byte 195,86,222,185,190,250,120,154,125,101,124,46,136,68,27,196
.byte 122,220,2,13,23,41,202,249,42,242,99,166,248,2,41,187
.byte 30,43,42,115,166,84,26,71,78,134,174,211,11,79,238,129
.byte 4,73,137,49,26,254,250,218,74,67,37,47,190,137,242,169
.byte 43,213,86,242,54,94,152,116,37,177,123,91,116,225,45,168
.byte 125,180,239,57,161,76,225,128,161,163,4,230,96,194,42,245
.byte 244,185,39,209,51,234,166,23,61,148,138,193,185,139,159,29
.byte 191,52,100,122,110,230,174,217,94,99,154,209,7,179,206,3
.byte 249,246,53,233,158,189,152,222,96,145,198,152,102,127,38,97
.byte 251,154,189,163,104,129,47,194,199,130,236,244,99,249,179,221
.byte 78,214,153,73,87,19,239,253,237,194,129,192,160,81,112,83
.byte 74,34,21,80,181,103,27,146,198,56,192,225,28,126,16,177
.byte 106,253,107,39,116,196,131,5,115,99,140,120,135,201,117,81
.byte 53,21,233,180,102,203,70,236,135,215,23,197,60,65,135,203
.byte 118,46,53,153,188,76,35,36,86,29,74,94,208,19,184,163
.byte 31,206,205,161,187,148,219,204,62,70,132,26,96,175,9,211
.byte 106,70,78,227,116,24,180,207,192,52,69,40,147,117,137,96
.byte 182,156,161,109,201,19,73,233,206,123,207,244,47,107,248,136
.byte 79,144,52,3,225,109,112,18,122,205,140,18,223,33,250,146
.byte 192,163,59,151,223,74,170,97,216,96,214,142,138,120,16,67
.byte 34,25,12,190,243,192,168,25,164,221,207,230,106,2,106,175
.byte 111,34,72,146,135,39,247,97,46,49,87,113,234,33,96,162
.byte 28,191,4,71,182,26,228,52,90,104,2,40,194,61,62,37
.byte 58,176,176,111,151,24,223,251,164,42,209,213,107,94,100,60
.byte 152,236,125,183,94,213,232,214,32,1,112,252,206,109,5,179
.byte 166,159,226,67,129,230,252,51,244,178,153,237,142,86,130,239
.byte 248,167,185,166,50,84,151,53,181,111,89,153,71,159,73,49
.byte 35,237,80,135,130,103,103,217,114,193,101,60,230,155,147,161
.byte 114,89,33,185,41,60,1,112,58,207,203,128,179,6,73,98
.byte 109,104,112,210,7,82,226,74,75,132,53,228,28,81,34,50
.byte 127,91,122,254,124,95,96,245,180,146,180,131,102,120,186,47
.byte 252,106,201,4,27,148,62,191,115,115,26,20,54,248,66,3
.byte 176,98,158,130,163,4,24,42,51,6,191,5,183,218,94,28
.byte 246,220,177,105,180,95,170,28,198,230,196,14,5,19,115,249
.byte 23,63,153,128,109,143,192,196,197,85,252,223,244,210,248,54
.byte 96,25,145,254,70,179,112,153,200,91,182,159,115,62,21,152
.byte 87,102,80,57,0,75,120,144,170,250,210,30,197,5,248,130
.byte 56,118,44,198,79,91,47,51,127,22,82,54,75,13,187,197
.byte 69,47,169,45,204,63,232,86,21,31,224,212,182,136,146,72
.byte 210,154,210,122,26,204,234,76,190,182,87,207,129,252,2,70
.byte 32,168,24,68,208,190,78,4,86,51,43,34,148,64,248,16
.byte 252,176,94,93,115,156,140,227,158,200,194,149,105,37,176,12
.byte 19,99,224,199,23,19,74,188,235,221,219,22,85,255,1,254
.byte 109,201,236,160,84,167,213,147,70,6,3,116,45,15,126,183
.byte 232,179,67,141,146,211,139,1,233,98,186,250,218,147,190,191
.byte 199,128,169,221,86,183,238,157,141,170,159,118,136,213,44,112
.byte 175,255,203,36,194,9,105,105,248,38,33,232,70,120,155,255
.byte 246,235,26,189,75,93,11,219,243,159,236,244,86,202,14,44
.byte 102,198,155,142,28,208,8,130,230,92,213,252,1,55,228,56
.byte 133,34,51,85,224,200,105,206,24,133,21,165,84,189,221,159
.byte 147,248,16,67,158,66,106,26,167,210,219,234,32,53,18,6
.byte 109,24,56,90,166,236,110,111,255,196,254,28,113,122,237,145
.byte 215,26,232,182,22,74,206,32,199,62,104,145,104,202,5,207
.byte 131,154,8,152,58,17,221,33,51,2,1,18,245,255,46,2
.byte 140,72,3,7,27,67,232,82,35,15,150,216,107,115,23,37
.byte 65,217,66,74,114,200,146,136,233,48,130,12,6,203,199,220
.byte 73,112,148,251,148,123,221,63,78,79,91,189,31,105,9,160
.byte 163,228,21,234,169,218,245,77,127,143,30,122,183,68,61,242
.byte 254,227,22,161,125,194,230,90,22,131,48,188,104,246,174,250
.byte 58,212,49,135,250,250,132,67,15,182,11,93,175,248,44,144
.byte 178,121,239,3,81,168,123,77,82,18,219,98,139,80,142,43
.byte 24,177,162,218,118,55,216,33,32,68,163,76,225,92,106,254
.byte 38,189,144,239,18,97,98,82,248,186,50,112,87,116,8,224
.byte 124,243,186,109,229,253,21,76,243,3,75,211,89,14,253,102
.byte 15,236,193,26,170,146,195,191,119,176,113,218,156,12,199,115
.byte 60,166,206,210,97,14,251,119,183,37,31,93,80,72,155,21
.byte 167,151,11,29,72,244,252,106,32,41,43,164,165,62,203,198
.byte 249,82,186,80,13,184,2,7,85,139,136,63,190,42,248,146
.byte 252,52,143,246,77,27,70,225,74,77,189,197,233,93,253,173
.byte 91,197,209,49,5,162,7,186,100,249,174,223,203,129,104,61
.byte 228,87,172,111,1,20,179,124,79,71,6,110,239,167,106,254
.byte 101,218,139,1,156,235,156,203,160,153,81,77,158,180,182,221
.byte 79,113,56,111,87,77,0,115,37,186,94,129,123,4,69,217
.byte 77,215,69,1,255,70,232,9,171,17,1,41,8,30,157,162
.byte 189,220,127,198,221,82,190,208,19,105,215,129,19,68,98,69
.byte 98,146,9,165,96,28,5,105,164,157,104,173,169,90,79,97
.byte 247,49,14,194,46,0,211,113,148,44,108,26,14,116,13,90
.byte 23,58,47,188,57,189,130,110,228,90,221,95,88,91,188,169
.byte 96,99,217,109,230,214,116,174,56,249,254,216,41,29,198,204
.byte 226,93,178,110,83,82,187,183,193,84,74,123,86,222,209,48
.byte 191,78,12,67,155,9,39,42,227,201,183,230,209,130,39,16
.byte 93,19,188,82,182,44,253,3,110,128,221,188,186,105,64,36
.byte 132,29,55,119,169,8,255,254,68,9,221,38,139,80,198,239
.byte 196,237,105,212,250,142,196,13,15,52,31,230,50,108,157,125
.byte 76,144,120,128,142,144,108,120,225,30,78,11,123,213,38,18
.byte 203,205,157,80,13,57,239,61,236,96,199,81,190,151,233,243
.byte 153,97,36,125,77,172,136,31,74,219,83,225,109,236,41,32
.byte 99,69,1,191,171,62,71,11,16,241,77,226,57,126,171,97
.byte 156,27,186,104,236,189,80,239,158,99,245,208,150,140,118,226
.byte 42,152,119,162,236,181,112,155,107,51,92,188,254,18,137,254
.byte 79,163,2,251,54,12,122,97,2,14,158,153,102,68,94,114
.byte 145,163,93,124,134,204,234,15,254,21,99,69,71,177,234,51
.byte 144,132,83,248,88,81,107,210,42,5,139,131,38,198,106,169
.byte 135,69,42,153,28,174,16,98,173,60,15,146,20,142,194,122
.byte 12,153,86,33,162,161,14,190,87,232,247,203,50,224,69,247
.byte 33,172,45,143,232,33,130,197,30,25,187,108,92,57,27,27
.byte 11,156,89,68,127,30,220,95,188,207,236,183,195,161,191,127
.byte 191,44,69,166,26,157,32,142,166,253,99,161,209,84,36,238
.byte 66,43,100,163,79,59,49,64,194,239,118,197,69,156,38,130
.byte 9,157,107,37,143,90,183,210,100,26,64,228,242,57,228,3
.byte 75,234,149,58,61,225,144,93,227,253,242,36,162,200,0,49
.byte 71,166,162,54,209,246,97,166,225,82,78,80,138,213,18,249
.byte 142,166,29,189,135,250,244,215,235,126,220,131,202,24,104,148
.byte 177,50,196,163,200,202,178,160,182,140,26,10,64,28,179,229
.byte 175,41,126,5,175,132,47,29,40,222,58,201,212,67,63,149
.byte 64,7,173,176,167,19,96,19,44,82,174,155,50,81,66,218
.byte 236,230,181,222,165,37,234,183,154,58,126,208,59,37,208,35
.byte 24,233,83,54,58,108,234,27,121,153,200,234,172,182,46,121
.byte 165,88,23,10,48,252,114,146,130,184,35,4,58,77,85,100
.byte 76,154,21,131,53,27,7,21,163,65,207,108,139,233,217,124
.byte 6,10,15,215,55,72,166,107,250,17,97,174,186,129,233,32
.byte 13,154,54,254,25,242,151,113,72,17,196,245,147,86,108,136
.byte 104,217,202,102,83,239,168,205,239,95,37,163,190,84,205,27
.byte 241,212,134,2,137,45,212,211,207,99,227,223,125,59,144,245
.byte 146,0,192,83,163,221,42,143,127,134,195,64,76,21,37,20
.byte 35,117,111,190,64,191,244,137,77,12,35,211,33,152,4,190
.byte 83,119,112,30,106,171,76,82,129,166,7,58,87,6,116,21
.byte 50,218,199,195,7,237,32,250,161,221,57,105,136,236,151,99
.byte 2,128,174,6,159,212,12,52,157,57,220,243,186,119,155,107
.byte 192,58,117,239,134,211,113,161,192,209,216,157,137,176,56,207
.byte 24,14,25,212,49,247,66,250,31,126,195,148,71,80,181,3
.byte 33,97,45,125,67,138,15,4,174,98,189,175,183,139,163,113
.byte 53,139,140,241,54,82,139,109,255,110,205,55,134,24,60,207
.byte 2,235,176,180,246,60,111,55,13,169,89,179,102,12,169,85
.byte 82,207,223,145,64,88,35,196,77,56,178,77,248,12,31,51
.byte 161,77,229,106,66,91,122,154,34,176,64,112,171,218,202,207
.byte 97,14,159,61,142,67,57,117,226,194,40,227,25,103,60,1
.byte 145,248,203,204,108,112,74,127,40,45,90,115,130,171,53,163
.byte 36,65,152,61,240,78,105,70,55,179,102,193,171,223,11,14
.byte 228,71,61,66,139,237,84,157,128,145,76,244,203,168,117,128
.byte 132,179,233,171,132,177,245,212,117,220,171,65,11,208,77,66
.section .note.GNU-stack,"",@progbits
