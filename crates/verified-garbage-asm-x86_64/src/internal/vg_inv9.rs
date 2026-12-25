//! Prototype (measurement only, bench/ branch): `vg_inv9` with the update in
//! IFMA lanes, spread among the divsteps. Never merged.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_inv9() {
    core::arch::naked_asm!(
        r#"push rbx
push rbp
push r12
push r13
push r14
push r15
movabs rax, 2251799813685248
mov QWORD PTR [rdi+5568], rax
movabs rax, 4503599627370495
mov QWORD PTR [rdi+5576], rax
vpbroadcastq ymm14, QWORD PTR [rdi+5576]
movabs rcx, 4503599627370495
movabs r8, 2251799813685248
mov rax, QWORD PTR [rdi+1288]
and rax, rcx
mov QWORD PTR [rdi+5056], rax
mov rax, QWORD PTR [rdi+1360]
and rax, rcx
mov QWORD PTR [rdi+5064], rax
mov rax, QWORD PTR [rdi+2224]
and rax, rcx
mov QWORD PTR [rdi+5080], rax
xor eax, eax
mov QWORD PTR [rdi+5072], rax
mov rax, QWORD PTR [rdi+1296]
mov rdx, QWORD PTR [rdi+1288]
shrd rdx, rax, 52
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5088], rax
mov rax, QWORD PTR [rdi+1368]
mov rdx, QWORD PTR [rdi+1360]
shrd rdx, rax, 52
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5096], rax
mov rax, QWORD PTR [rdi+2232]
mov rdx, QWORD PTR [rdi+2224]
shrd rdx, rax, 52
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5112], rax
xor eax, eax
mov QWORD PTR [rdi+5104], rax
mov rax, QWORD PTR [rdi+1304]
mov rdx, QWORD PTR [rdi+1296]
shrd rdx, rax, 40
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5120], rax
mov rax, QWORD PTR [rdi+1376]
mov rdx, QWORD PTR [rdi+1368]
shrd rdx, rax, 40
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5128], rax
mov rax, QWORD PTR [rdi+2240]
mov rdx, QWORD PTR [rdi+2232]
shrd rdx, rax, 40
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5144], rax
xor eax, eax
mov QWORD PTR [rdi+5136], rax
mov rax, QWORD PTR [rdi+1312]
mov rdx, QWORD PTR [rdi+1304]
shrd rdx, rax, 28
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5152], rax
mov rax, QWORD PTR [rdi+1384]
mov rdx, QWORD PTR [rdi+1376]
shrd rdx, rax, 28
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5160], rax
mov rax, QWORD PTR [rdi+2248]
mov rdx, QWORD PTR [rdi+2240]
shrd rdx, rax, 28
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5176], rax
xor eax, eax
mov QWORD PTR [rdi+5168], rax
mov rax, QWORD PTR [rdi+1320]
mov rdx, QWORD PTR [rdi+1312]
shrd rdx, rax, 16
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5184], rax
mov rax, QWORD PTR [rdi+1392]
mov rdx, QWORD PTR [rdi+1384]
shrd rdx, rax, 16
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5192], rax
mov rax, QWORD PTR [rdi+2256]
mov rdx, QWORD PTR [rdi+2248]
shrd rdx, rax, 16
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5208], rax
xor eax, eax
mov QWORD PTR [rdi+5200], rax
mov rax, QWORD PTR [rdi+1320]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+5216], rax
mov rax, QWORD PTR [rdi+1392]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+5224], rax
mov rax, QWORD PTR [rdi+2256]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+5240], rax
xor eax, eax
mov QWORD PTR [rdi+5232], rax
mov rax, QWORD PTR [rdi+1328]
mov rdx, QWORD PTR [rdi+1320]
shrd rdx, rax, 56
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5248], rax
mov rax, QWORD PTR [rdi+1400]
mov rdx, QWORD PTR [rdi+1392]
shrd rdx, rax, 56
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5256], rax
mov rax, QWORD PTR [rdi+2264]
mov rdx, QWORD PTR [rdi+2256]
shrd rdx, rax, 56
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5272], rax
xor eax, eax
mov QWORD PTR [rdi+5264], rax
mov rax, QWORD PTR [rdi+1336]
mov rdx, QWORD PTR [rdi+1328]
shrd rdx, rax, 44
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5280], rax
mov rax, QWORD PTR [rdi+1408]
mov rdx, QWORD PTR [rdi+1400]
shrd rdx, rax, 44
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5288], rax
mov rax, QWORD PTR [rdi+2272]
mov rdx, QWORD PTR [rdi+2264]
shrd rdx, rax, 44
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5304], rax
xor eax, eax
mov QWORD PTR [rdi+5296], rax
mov rax, QWORD PTR [rdi+1344]
mov rdx, QWORD PTR [rdi+1336]
shrd rdx, rax, 32
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5312], rax
mov rax, QWORD PTR [rdi+1416]
mov rdx, QWORD PTR [rdi+1408]
shrd rdx, rax, 32
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5320], rax
mov rax, QWORD PTR [rdi+2280]
mov rdx, QWORD PTR [rdi+2272]
shrd rdx, rax, 32
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5336], rax
xor eax, eax
mov QWORD PTR [rdi+5328], rax
mov rax, QWORD PTR [rdi+1352]
mov rdx, QWORD PTR [rdi+1344]
shrd rdx, rax, 20
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5344], rax
mov rax, QWORD PTR [rdi+1424]
mov rdx, QWORD PTR [rdi+1416]
shrd rdx, rax, 20
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5352], rax
mov rax, QWORD PTR [rdi+2288]
mov rdx, QWORD PTR [rdi+2280]
shrd rdx, rax, 20
mov rax, rdx
and rax, rcx
mov QWORD PTR [rdi+5368], rax
xor eax, eax
mov QWORD PTR [rdi+5360], rax
mov rax, QWORD PTR [rdi+1352]
shr rax, 8
add rax, r8
mov QWORD PTR [rdi+5376], rax
mov rax, QWORD PTR [rdi+1424]
shr rax, 8
add rax, r8
mov QWORD PTR [rdi+5384], rax
mov rax, QWORD PTR [rdi+2288]
shr rax, 8
add rax, r8
mov QWORD PTR [rdi+5400], rax
mov QWORD PTR [rdi+5392], r8
vmovdqu64 ymm16, YMMWORD PTR [rdi+5056]
vmovdqu64 ymm17, YMMWORD PTR [rdi+5088]
vmovdqu64 ymm18, YMMWORD PTR [rdi+5120]
vmovdqu64 ymm19, YMMWORD PTR [rdi+5152]
vmovdqu64 ymm20, YMMWORD PTR [rdi+5184]
vmovdqu64 ymm21, YMMWORD PTR [rdi+5216]
vmovdqu64 ymm22, YMMWORD PTR [rdi+5248]
vmovdqu64 ymm23, YMMWORD PTR [rdi+5280]
vmovdqu64 ymm24, YMMWORD PTR [rdi+5312]
vmovdqu64 ymm25, YMMWORD PTR [rdi+5344]
vmovdqu64 ymm26, YMMWORD PTR [rdi+5376]
vmovdqu64 YMMWORD PTR [rdi+5440], ymm16
vmovdqu64 YMMWORD PTR [rdi+5472], ymm17
vmovdqu64 YMMWORD PTR [rdi+5504], ymm18
mov rax, QWORD PTR [rdi+5056]
mov QWORD PTR [rdi+5072], rax
mov QWORD PTR [rdi+5080], rax
xor eax, eax
mov QWORD PTR [rdi+5056], rax
mov QWORD PTR [rdi+5064], rax
mov rax, QWORD PTR [rdi+5088]
mov QWORD PTR [rdi+5104], rax
mov QWORD PTR [rdi+5112], rax
xor eax, eax
mov QWORD PTR [rdi+5088], rax
mov QWORD PTR [rdi+5096], rax
mov rax, QWORD PTR [rdi+5120]
mov QWORD PTR [rdi+5136], rax
mov QWORD PTR [rdi+5144], rax
xor eax, eax
mov QWORD PTR [rdi+5120], rax
mov QWORD PTR [rdi+5128], rax
mov rax, QWORD PTR [rdi+5152]
mov QWORD PTR [rdi+5168], rax
mov QWORD PTR [rdi+5176], rax
xor eax, eax
mov QWORD PTR [rdi+5152], rax
mov QWORD PTR [rdi+5160], rax
mov rax, QWORD PTR [rdi+5184]
mov QWORD PTR [rdi+5200], rax
mov QWORD PTR [rdi+5208], rax
xor eax, eax
mov QWORD PTR [rdi+5184], rax
mov QWORD PTR [rdi+5192], rax
mov rax, QWORD PTR [rdi+5216]
mov QWORD PTR [rdi+5232], rax
mov QWORD PTR [rdi+5240], rax
xor eax, eax
mov QWORD PTR [rdi+5216], rax
mov QWORD PTR [rdi+5224], rax
mov rax, QWORD PTR [rdi+5248]
mov QWORD PTR [rdi+5264], rax
mov QWORD PTR [rdi+5272], rax
xor eax, eax
mov QWORD PTR [rdi+5248], rax
mov QWORD PTR [rdi+5256], rax
mov rax, QWORD PTR [rdi+5280]
mov QWORD PTR [rdi+5296], rax
mov QWORD PTR [rdi+5304], rax
xor eax, eax
mov QWORD PTR [rdi+5280], rax
mov QWORD PTR [rdi+5288], rax
mov rax, QWORD PTR [rdi+5312]
mov QWORD PTR [rdi+5328], rax
mov QWORD PTR [rdi+5336], rax
xor eax, eax
mov QWORD PTR [rdi+5312], rax
mov QWORD PTR [rdi+5320], rax
mov rax, QWORD PTR [rdi+5344]
mov QWORD PTR [rdi+5360], rax
mov QWORD PTR [rdi+5368], rax
xor eax, eax
mov QWORD PTR [rdi+5344], rax
mov QWORD PTR [rdi+5352], rax
mov rax, QWORD PTR [rdi+5376]
sub rax, r8
mov QWORD PTR [rdi+5392], rax
mov QWORD PTR [rdi+5400], rax
xor eax, eax
mov QWORD PTR [rdi+5376], rax
mov QWORD PTR [rdi+5384], rax
mov rax, QWORD PTR [rdi+4024]
mov QWORD PTR [rdi+5424], rax
mov QWORD PTR [rdi+5432], rax
xor eax, eax
mov QWORD PTR [rdi+5408], rax
mov QWORD PTR [rdi+5416], rax
movabs r9, 2251799813685248
mov r12, r9
xor r10d, r10d
xor r11d, r11d
mov rcx, QWORD PTR [rdi+5440]
mov rax, QWORD PTR [rdi+5472]
mov rdx, rax
shl rax, 52
or rcx, rax
mov QWORD PTR [rdi+5536], rcx
shr rdx, 12
mov rax, QWORD PTR [rdi+5504]
shl rax, 40
or rdx, rax
mov QWORD PTR [rdi+5544], rdx
mov rcx, QWORD PTR [rdi+5448]
mov rax, QWORD PTR [rdi+5480]
mov rdx, rax
shl rax, 52
or rcx, rax
mov QWORD PTR [rdi+5552], rcx
shr rdx, 12
mov rax, QWORD PTR [rdi+5512]
shl rax, 40
or rdx, rax
mov QWORD PTR [rdi+5560], rdx
mov rcx, QWORD PTR [rdi+5536]
mov rax, r9
mul rcx
mov rsi, rax
mov r8, rdx
mov rax, QWORD PTR [rdi+5544]
imul rax, r9
add r8, rax
mov rax, r9
sar rax, 63
and rax, rcx
sub r8, rax
mov rcx, QWORD PTR [rdi+5552]
mov rax, r10
mul rcx
add rsi, rax
adc r8, rdx
mov rax, QWORD PTR [rdi+5560]
imul rax, r10
add r8, rax
mov rax, r10
sar rax, 63
and rax, rcx
sub r8, rax
shld r8, rsi, 13
neg r8
mov r14, r8
mov rcx, QWORD PTR [rdi+5536]
mov rax, r11
mul rcx
mov rsi, rax
mov r8, rdx
mov rax, QWORD PTR [rdi+5544]
imul rax, r11
add r8, rax
mov rax, r11
sar rax, 63
and rax, rcx
sub r8, rax
mov rcx, QWORD PTR [rdi+5552]
mov rax, r12
mul rcx
add rsi, rax
adc r8, rdx
mov rax, QWORD PTR [rdi+5560]
imul rax, r12
add r8, rax
mov rax, r12
sar rax, 63
and rax, rcx
sub r8, rax
shld r8, rsi, 13
neg r8
mov r15, r8
neg r9
neg r10
neg r11
neg r12
vmovq xmm9, r9
vmovq xmm11, r12
vpermq ymm12, ymm11, 0x51
vporq ymm12, ymm12, ymm9
vpermq ymm9, ymm9, 0x44
vpermq ymm11, ymm11, 0x11
vporq ymm9, ymm9, ymm11
vpaddq ymm27, ymm9, ymm12
vmovq xmm9, r10
vmovq xmm11, r11
vpermq ymm12, ymm11, 0x51
vporq ymm12, ymm12, ymm9
vpermq ymm9, ymm9, 0x44
vpermq ymm11, ymm11, 0x11
vporq ymm9, ymm9, ymm11
vpaddq ymm28, ymm9, ymm12
vpsraq ymm29, ymm27, 63
vpsraq ymm30, ymm28, 63
vpaddq ymm12, ymm27, ymm28
vpsraq ymm13, ymm12, 1
vpbroadcastq ymm9, QWORD PTR [rdi+5568]
vpsubq ymm13, ymm13, ymm9
vpsllq ymm12, ymm12, 63
vpsrlq ymm12, ymm12, 12
vmovdqu64 YMMWORD PTR [rdi+5592], ymm12
mov ebx, 1
mov eax, 23
mov QWORD PTR [rdi+5584], rax
1:
xor rbx, -1
vpermq ymm6, ymm16, 0xb1
mov r8, r14
and r8, 32767
movabs rax, 2147483648
add r8, rax
mov r13, r15
vmovdqa64 ymm12, ymm14
and r13, 32767
movabs rax, 140737488355328
add r13, rax
lea rax, [r13+r8]
mov rdx, r13
vpmadd52luq ymm12, ymm27, ymm16
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpmadd52luq ymm12, ymm28, ymm6
shl rsi, 63
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpsrlq ymm8, ymm12, 52
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vmovdqu64 ymm31, YMMWORD PTR [rdi+5408]
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpmadd52luq ymm31, ymm12, YMMWORD PTR [rdi+5408]
shl rsi, 62
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
vpandq ymm9, ymm16, ymm29
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpandq ymm12, ymm6, ymm30
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpaddq ymm9, ymm9, ymm12
shl rsi, 61
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpxorq ymm7, ymm7, ymm7
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpxorq ymm15, ymm15, ymm15
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpmadd52huq ymm7, ymm27, ymm16
shl rsi, 60
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
vpmadd52huq ymm15, ymm28, ymm6
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5056]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpermq ymm11, ymm17, 0xb1
shl rsi, 59
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpmadd52luq ymm15, ymm27, ymm17
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpmadd52luq ymm7, ymm28, ymm11
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5088]
shl rsi, 58
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
vpaddq ymm7, ymm7, ymm15
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpsubq ymm7, ymm7, ymm9
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpaddq ymm7, ymm7, ymm8
shl rsi, 57
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpsraq ymm8, ymm7, 52
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpandq ymm16, ymm7, ymm14
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpandq ymm9, ymm17, ymm29
shl rsi, 56
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpandq ymm12, ymm11, ymm30
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpaddq ymm9, ymm9, ymm12
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpxorq ymm7, ymm7, ymm7
shl rsi, 55
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpxorq ymm15, ymm15, ymm15
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpmadd52huq ymm7, ymm27, ymm17
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52huq ymm15, ymm28, ymm11
mov rsi, rax
shl rsi, 54
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5088]
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpermq ymm6, ymm18, 0xb1
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm15, ymm27, ymm18
mov rsi, r13
shl rsi, 53
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpmadd52luq ymm7, ymm28, ymm6
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5120]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpaddq ymm7, ymm7, ymm15
mov rsi, rax
shl rsi, 52
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpsubq ymm7, ymm7, ymm9
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpaddq ymm7, ymm7, ymm8
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpsraq ymm8, ymm7, 52
mov rsi, r13
shl rsi, 51
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpandq ymm17, ymm7, ymm14
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpandq ymm9, ymm18, ymm29
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpandq ymm12, ymm6, ymm30
mov rsi, rax
shl rsi, 50
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpaddq ymm9, ymm9, ymm12
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpxorq ymm7, ymm7, ymm7
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpxorq ymm15, ymm15, ymm15
mov rsi, r13
shl rsi, 49
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpmadd52huq ymm7, ymm27, ymm18
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpmadd52huq ymm15, ymm28, ymm6
mov r13, rax
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
mov rcx, r8
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5120]
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
vpermq ymm11, ymm19, 0xb1
sub r8, 16384
mov rsi, r13
shr rsi, 47
sub rsi, 16384
shl r13, 17
vpmadd52luq ymm15, ymm27, ymm19
shr r13, 48
sub r13, 16384
mov rax, r14
imul rax, r8
mov rdx, r15
vpmadd52luq ymm7, ymm28, ymm11
imul rdx, rcx
add rax, rdx
shr rax, 15
imul r14, r13
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5152]
imul r15, rsi
add r15, r14
shr r15, 15
mov r14, rax
mov r9, r8
vpaddq ymm7, ymm7, ymm15
mov r10, rcx
mov r11, r13
mov r12, rsi
mov r8, r14
and r8, 32767
vpsubq ymm7, ymm7, ymm9
movabs rax, 2147483648
add r8, rax
mov r13, r15
and r13, 32767
vpaddq ymm7, ymm7, ymm8
movabs rax, 140737488355328
add r13, rax
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpsraq ymm8, ymm7, 52
mov rcx, -2
sub rcx, rbx
mov rsi, r13
shl rsi, 63
cmove rax, r13
vpandq ymm18, ymm7, ymm14
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpandq ymm9, ymm19, ymm29
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
vpandq ymm12, ymm11, ymm30
mov rcx, -2
sub rcx, rbx
mov rsi, rax
shl rsi, 62
vpaddq ymm9, ymm9, ymm12
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpxorq ymm7, ymm7, ymm7
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpxorq ymm15, ymm15, ymm15
mov rcx, -2
sub rcx, rbx
mov rsi, r13
shl rsi, 61
vpmadd52huq ymm7, ymm27, ymm19
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpmadd52huq ymm15, ymm28, ymm11
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5152]
mov rcx, -2
sub rcx, rbx
mov rsi, rax
shl rsi, 60
vpermq ymm6, ymm20, 0xb1
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpmadd52luq ymm15, ymm27, ymm20
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpmadd52luq ymm7, ymm28, ymm6
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
shl rsi, 59
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5184]
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpaddq ymm7, ymm7, ymm15
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpsubq ymm7, ymm7, ymm9
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
shl rsi, 58
vpaddq ymm7, ymm7, ymm8
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpsraq ymm8, ymm7, 52
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpandq ymm19, ymm7, ymm14
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
shl rsi, 57
vpandq ymm9, ymm20, ymm29
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpandq ymm12, ymm6, ymm30
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpaddq ymm9, ymm9, ymm12
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
shl rsi, 56
vpxorq ymm7, ymm7, ymm7
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
vpxorq ymm15, ymm15, ymm15
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpmadd52huq ymm7, ymm27, ymm20
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
shl rsi, 55
vpmadd52huq ymm15, ymm28, ymm6
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5184]
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpermq ymm11, ymm21, 0xb1
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
shl rsi, 54
vpmadd52luq ymm15, ymm27, ymm21
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
vpmadd52luq ymm7, ymm28, ymm11
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5216]
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpaddq ymm7, ymm7, ymm15
shl rsi, 53
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpsubq ymm7, ymm7, ymm9
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpaddq ymm7, ymm7, ymm8
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpsraq ymm8, ymm7, 52
shl rsi, 52
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
vpandq ymm20, ymm7, ymm14
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpandq ymm9, ymm21, ymm29
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpandq ymm12, ymm11, ymm30
shl rsi, 51
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpaddq ymm9, ymm9, ymm12
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpxorq ymm7, ymm7, ymm7
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpxorq ymm15, ymm15, ymm15
shl rsi, 50
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
vpmadd52huq ymm7, ymm27, ymm21
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpmadd52huq ymm15, ymm28, ymm11
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5216]
shl rsi, 49
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpermq ymm6, ymm22, 0xb1
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
vpmadd52luq ymm15, ymm27, ymm22
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
mov rcx, r8
shr rcx, 47
vpmadd52luq ymm7, ymm28, ymm6
sub rcx, 16384
shl r8, 17
shr r8, 48
sub r8, 16384
mov rsi, r13
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5248]
shr rsi, 47
sub rsi, 16384
shl r13, 17
shr r13, 48
vpaddq ymm7, ymm7, ymm15
sub r13, 16384
mov rax, r14
imul rax, r8
mov rdx, r15
imul rdx, rcx
vpsubq ymm7, ymm7, ymm9
add rax, rdx
shr rax, 15
imul r14, r13
imul r15, rsi
add r15, r14
vpaddq ymm7, ymm7, ymm8
shr r15, 15
mov r14, rax
mov rax, r13
imul rax, r9
vpsraq ymm8, ymm7, 52
imul r9, r8
mov rdx, rcx
imul rdx, r11
add r9, rdx
imul r11, rsi
vpandq ymm21, ymm7, ymm14
add r11, rax
mov rax, r13
imul rax, r10
imul r10, r8
vpandq ymm9, ymm22, ymm29
mov rdx, rcx
imul rdx, r12
add r10, rdx
imul r12, rsi
add r12, rax
vpandq ymm12, ymm6, ymm30
mov r8, r14
and r8, 32767
movabs rax, 2147483648
add r8, rax
mov r13, r15
vpaddq ymm9, ymm9, ymm12
and r13, 32767
movabs rax, 140737488355328
add r13, rax
lea rax, [r13+r8]
vpxorq ymm7, ymm7, ymm7
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpxorq ymm15, ymm15, ymm15
shl rsi, 63
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpmadd52huq ymm7, ymm27, ymm22
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpmadd52huq ymm15, ymm28, ymm6
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5248]
shl rsi, 62
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpermq ymm11, ymm23, 0xb1
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpmadd52luq ymm15, ymm27, ymm23
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpmadd52luq ymm7, ymm28, ymm11
shl rsi, 61
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5280]
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpaddq ymm7, ymm7, ymm15
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpsubq ymm7, ymm7, ymm9
shl rsi, 60
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpaddq ymm7, ymm7, ymm8
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpsraq ymm8, ymm7, 52
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpandq ymm22, ymm7, ymm14
shl rsi, 59
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpandq ymm9, ymm23, ymm29
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpandq ymm12, ymm11, ymm30
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpaddq ymm9, ymm9, ymm12
mov rsi, rax
shl rsi, 58
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpxorq ymm7, ymm7, ymm7
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpxorq ymm15, ymm15, ymm15
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52huq ymm7, ymm27, ymm23
mov rsi, r13
shl rsi, 57
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpmadd52huq ymm15, ymm28, ymm11
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5280]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpermq ymm6, ymm24, 0xb1
mov rsi, rax
shl rsi, 56
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpmadd52luq ymm15, ymm27, ymm24
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpmadd52luq ymm7, ymm28, ymm6
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5312]
mov rsi, r13
shl rsi, 55
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpaddq ymm7, ymm7, ymm15
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpsubq ymm7, ymm7, ymm9
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpaddq ymm7, ymm7, ymm8
mov rsi, rax
shl rsi, 54
cmove r13, rax
add rsi, rbx
cmovb r13, rdx
vpsraq ymm8, ymm7, 52
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpandq ymm23, ymm7, ymm14
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpandq ymm9, ymm24, ymm29
mov rsi, r13
shl rsi, 53
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpandq ymm12, ymm6, ymm30
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpaddq ymm9, ymm9, ymm12
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpxorq ymm7, ymm7, ymm7
mov rsi, rax
shl rsi, 52
cmove r13, rax
add rsi, rbx
vpxorq ymm15, ymm15, ymm15
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpmadd52huq ymm7, ymm27, ymm24
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52huq ymm15, ymm28, ymm6
mov rsi, r13
shl rsi, 51
cmove rax, r13
add rsi, rbx
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5312]
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpermq ymm11, ymm25, 0xb1
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm15, ymm27, ymm25
mov rsi, rax
shl rsi, 50
cmove r13, rax
add rsi, rbx
vpmadd52luq ymm7, ymm28, ymm11
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5344]
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpaddq ymm7, ymm7, ymm15
sub rcx, rbx
mov rsi, r13
shl rsi, 49
cmove rax, r13
add rsi, rbx
vpsubq ymm7, ymm7, ymm9
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpaddq ymm7, ymm7, ymm8
mov r13, rax
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
vpsraq ymm8, ymm7, 52
mov rcx, r8
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
vpandq ymm24, ymm7, ymm14
sub r8, 16384
mov rsi, r13
shr rsi, 47
sub rsi, 16384
shl r13, 17
vpandq ymm9, ymm25, ymm29
shr r13, 48
sub r13, 16384
mov rax, r14
imul rax, r8
vpandq ymm12, ymm11, ymm30
mov rdx, r15
imul rdx, rcx
add rax, rdx
shr rax, 15
imul r14, r13
vpaddq ymm9, ymm9, ymm12
imul r15, rsi
add r15, r14
shr r15, 15
mov r14, rax
mov rax, r13
vpxorq ymm7, ymm7, ymm7
imul rax, r9
imul r9, r8
mov rdx, rcx
imul rdx, r11
vpxorq ymm15, ymm15, ymm15
add r9, rdx
imul r11, rsi
add r11, rax
mov rax, r13
imul rax, r10
vpmadd52huq ymm7, ymm27, ymm25
imul r10, r8
mov rdx, rcx
imul rdx, r12
add r10, rdx
vpmadd52huq ymm15, ymm28, ymm11
imul r12, rsi
add r12, rax
mov r8, r14
and r8, 32767
movabs rax, 2147483648
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5344]
add r8, rax
mov r13, r15
and r13, 32767
movabs rax, 140737488355328
add r13, rax
vpermq ymm6, ymm26, 0xb1
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpmadd52luq ymm15, ymm27, ymm26
sub rcx, rbx
mov rsi, r13
shl rsi, 63
cmove rax, r13
add rsi, rbx
vpmadd52luq ymm7, ymm28, ymm6
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5376]
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
vpaddq ymm7, ymm7, ymm15
sub rcx, rbx
mov rsi, rax
shl rsi, 62
cmove r13, rax
add rsi, rbx
vpsubq ymm7, ymm7, ymm9
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpsubq ymm7, ymm7, YMMWORD PTR [rdi+5592]
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpaddq ymm7, ymm7, ymm8
sub rcx, rbx
mov rsi, r13
shl rsi, 61
cmove rax, r13
add rsi, rbx
vpsraq ymm8, ymm7, 52
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
vpandq ymm25, ymm7, ymm14
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
vpandq ymm9, ymm26, ymm29
sub rcx, rbx
mov rsi, rax
shl rsi, 60
cmove r13, rax
add rsi, rbx
vpandq ymm12, ymm6, ymm30
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpaddq ymm9, ymm9, ymm12
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpxorq ymm7, ymm7, ymm7
sub rcx, rbx
mov rsi, r13
shl rsi, 59
cmove rax, r13
add rsi, rbx
vpxorq ymm15, ymm15, ymm15
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
vpmadd52huq ymm7, ymm27, ymm26
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
vpmadd52huq ymm15, ymm28, ymm6
sub rcx, rbx
mov rsi, rax
shl rsi, 58
cmove r13, rax
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5376]
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpaddq ymm7, ymm7, ymm15
sub rbx, 2
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
mov rcx, r8
vpsubq ymm7, ymm7, ymm9
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
vpsubq ymm7, ymm7, ymm13
sub r8, 16384
mov rsi, r13
shr rsi, 47
sub rsi, 16384
shl r13, 17
vpaddq ymm26, ymm7, ymm8
shr r13, 48
sub r13, 16384
mov rax, r13
imul rax, r9
imul r9, r8
vmovdqu64 YMMWORD PTR [rdi+5440], ymm16
mov rdx, rcx
imul rdx, r11
add r9, rdx
imul r11, rsi
vmovdqu64 YMMWORD PTR [rdi+5472], ymm17
add r11, rax
mov rax, r13
imul rax, r10
imul r10, r8
mov rdx, rcx
vmovdqu64 YMMWORD PTR [rdi+5504], ymm18
imul rdx, r12
add r10, rdx
imul r12, rsi
add r12, rax
xor rbx, -1
mov rcx, QWORD PTR [rdi+5440]
mov rax, QWORD PTR [rdi+5472]
mov rdx, rax
shl rax, 52
or rcx, rax
mov QWORD PTR [rdi+5536], rcx
shr rdx, 12
mov rax, QWORD PTR [rdi+5504]
shl rax, 40
or rdx, rax
mov QWORD PTR [rdi+5544], rdx
mov rcx, QWORD PTR [rdi+5448]
mov rax, QWORD PTR [rdi+5480]
mov rdx, rax
shl rax, 52
or rcx, rax
mov QWORD PTR [rdi+5552], rcx
shr rdx, 12
mov rax, QWORD PTR [rdi+5512]
shl rax, 40
or rdx, rax
mov QWORD PTR [rdi+5560], rdx
mov rcx, QWORD PTR [rdi+5536]
mov rax, r9
mul rcx
mov rsi, rax
mov r8, rdx
mov rax, QWORD PTR [rdi+5544]
imul rax, r9
add r8, rax
mov rax, r9
sar rax, 63
and rax, rcx
sub r8, rax
mov rcx, QWORD PTR [rdi+5552]
mov rax, r10
mul rcx
add rsi, rax
adc r8, rdx
mov rax, QWORD PTR [rdi+5560]
imul rax, r10
add r8, rax
mov rax, r10
sar rax, 63
and rax, rcx
sub r8, rax
shld r8, rsi, 13
neg r8
mov r14, r8
mov rcx, QWORD PTR [rdi+5536]
mov rax, r11
mul rcx
mov rsi, rax
mov r8, rdx
mov rax, QWORD PTR [rdi+5544]
imul rax, r11
add r8, rax
mov rax, r11
sar rax, 63
and rax, rcx
sub r8, rax
mov rcx, QWORD PTR [rdi+5552]
mov rax, r12
mul rcx
add rsi, rax
adc r8, rdx
mov rax, QWORD PTR [rdi+5560]
imul rax, r12
add r8, rax
mov rax, r12
sar rax, 63
and rax, rcx
sub r8, rax
shld r8, rsi, 13
neg r8
mov r15, r8
neg r9
neg r10
neg r11
neg r12
vmovq xmm9, r9
vmovq xmm11, r12
vpermq ymm12, ymm11, 0x51
vporq ymm12, ymm12, ymm9
vpermq ymm9, ymm9, 0x44
vpermq ymm11, ymm11, 0x11
vporq ymm9, ymm9, ymm11
vpaddq ymm27, ymm9, ymm12
vmovq xmm9, r10
vmovq xmm11, r11
vpermq ymm12, ymm11, 0x51
vporq ymm12, ymm12, ymm9
vpermq ymm9, ymm9, 0x44
vpermq ymm11, ymm11, 0x11
vporq ymm9, ymm9, ymm11
vpaddq ymm28, ymm9, ymm12
vpsraq ymm29, ymm27, 63
vpsraq ymm30, ymm28, 63
vpaddq ymm12, ymm27, ymm28
vpsraq ymm13, ymm12, 1
vpbroadcastq ymm9, QWORD PTR [rdi+5568]
vpsubq ymm13, ymm13, ymm9
vpsllq ymm12, ymm12, 63
vpsrlq ymm12, ymm12, 12
vmovdqu64 YMMWORD PTR [rdi+5592], ymm12
mov rax, QWORD PTR [rdi+5584]
sub rax, 1
mov QWORD PTR [rdi+5584], rax
jne 1b
xor rbx, -1
vpermq ymm6, ymm16, 0xb1
mov r8, r14
and r8, 32767
movabs rax, 2147483648
vmovdqa64 ymm12, ymm14
add r8, rax
mov r13, r15
vpmadd52luq ymm12, ymm27, ymm16
and r13, 32767
movabs rax, 140737488355328
add r13, rax
vpmadd52luq ymm12, ymm28, ymm6
lea rax, [r13+r8]
mov rdx, r13
vpsrlq ymm8, ymm12, 52
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vmovdqu64 ymm31, YMMWORD PTR [rdi+5408]
mov rsi, r13
shl rsi, 63
vpmadd52luq ymm31, ymm12, YMMWORD PTR [rdi+5408]
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpandq ymm9, ymm16, ymm29
cmovb r8, r13
cmovb rbx, rcx
vpandq ymm12, ymm6, ymm30
add r8, r8
sub rbx, 2
vpaddq ymm9, ymm9, ymm12
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
vpxorq ymm7, ymm7, ymm7
mov rcx, -2
sub rcx, rbx
vpxorq ymm15, ymm15, ymm15
mov rsi, rax
shl rsi, 62
cmove r13, rax
vpmadd52huq ymm7, ymm27, ymm16
add rsi, rbx
cmovb r13, rdx
vpmadd52huq ymm15, ymm28, ymm6
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5056]
sub rbx, 2
lea rax, [r13+r8]
vpermq ymm11, ymm17, 0xb1
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpmadd52luq ymm15, ymm27, ymm17
sub rcx, rbx
mov rsi, r13
vpmadd52luq ymm7, ymm28, ymm11
shl rsi, 61
cmove rax, r13
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5088]
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpaddq ymm7, ymm7, ymm15
cmovb rbx, rcx
add r8, r8
vpsubq ymm7, ymm7, ymm9
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpaddq ymm7, ymm7, ymm8
sub rdx, r8
mov rcx, -2
vpsraq ymm8, ymm7, 52
sub rcx, rbx
mov rsi, rax
shl rsi, 60
vpandq ymm16, ymm7, ymm14
cmove r13, rax
add rsi, rbx
vpandq ymm9, ymm17, ymm29
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpandq ymm12, ymm11, ymm30
add r8, r8
sub rbx, 2
vpaddq ymm9, ymm9, ymm12
lea rax, [r13+r8]
mov rdx, r13
vpxorq ymm7, ymm7, ymm7
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpxorq ymm15, ymm15, ymm15
mov rsi, r13
shl rsi, 59
vpmadd52huq ymm7, ymm27, ymm17
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpmadd52huq ymm15, ymm28, ymm11
cmovb r8, r13
cmovb rbx, rcx
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5088]
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpermq ymm6, ymm18, 0xb1
mov rdx, rax
sub rdx, r8
vpmadd52luq ymm15, ymm27, ymm18
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm7, ymm28, ymm6
mov rsi, rax
shl rsi, 58
cmove r13, rax
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5120]
add rsi, rbx
cmovb r13, rdx
vpaddq ymm7, ymm7, ymm15
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpsubq ymm7, ymm7, ymm9
sub rbx, 2
lea rax, [r13+r8]
vpaddq ymm7, ymm7, ymm8
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpsraq ymm8, ymm7, 52
sub rcx, rbx
mov rsi, r13
vpandq ymm17, ymm7, ymm14
shl rsi, 57
cmove rax, r13
add rsi, rbx
vpandq ymm9, ymm18, ymm29
cmovb rax, rdx
cmovb r8, r13
vpandq ymm12, ymm6, ymm30
cmovb rbx, rcx
add r8, r8
vpaddq ymm9, ymm9, ymm12
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpxorq ymm7, ymm7, ymm7
sub rdx, r8
mov rcx, -2
vpxorq ymm15, ymm15, ymm15
sub rcx, rbx
mov rsi, rax
shl rsi, 56
vpmadd52huq ymm7, ymm27, ymm18
cmove r13, rax
add rsi, rbx
vpmadd52huq ymm15, ymm28, ymm6
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5120]
add r8, r8
sub rbx, 2
vpermq ymm11, ymm19, 0xb1
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpmadd52luq ymm15, ymm27, ymm19
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm7, ymm28, ymm11
mov rsi, r13
shl rsi, 55
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5152]
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpaddq ymm7, ymm7, ymm15
cmovb r8, r13
cmovb rbx, rcx
vpsubq ymm7, ymm7, ymm9
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpaddq ymm7, ymm7, ymm8
mov rdx, rax
sub rdx, r8
vpsraq ymm8, ymm7, 52
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpandq ymm18, ymm7, ymm14
shl rsi, 54
cmove r13, rax
vpandq ymm9, ymm19, ymm29
add rsi, rbx
cmovb r13, rdx
vpandq ymm12, ymm11, ymm30
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpaddq ymm9, ymm9, ymm12
sub rbx, 2
lea rax, [r13+r8]
vpxorq ymm7, ymm7, ymm7
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpxorq ymm15, ymm15, ymm15
sub rcx, rbx
mov rsi, r13
vpmadd52huq ymm7, ymm27, ymm19
shl rsi, 53
cmove rax, r13
add rsi, rbx
vpmadd52huq ymm15, ymm28, ymm11
cmovb rax, rdx
cmovb r8, r13
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5152]
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpermq ymm6, ymm20, 0xb1
lea r13, [rax+r8]
mov rdx, rax
vpmadd52luq ymm15, ymm27, ymm20
sub rdx, r8
mov rcx, -2
vpmadd52luq ymm7, ymm28, ymm6
sub rcx, rbx
mov rsi, rax
shl rsi, 52
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5184]
cmove r13, rax
add rsi, rbx
vpaddq ymm7, ymm7, ymm15
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpsubq ymm7, ymm7, ymm9
add r8, r8
sub rbx, 2
vpaddq ymm7, ymm7, ymm8
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpsraq ymm8, ymm7, 52
mov rcx, -2
sub rcx, rbx
vpandq ymm19, ymm7, ymm14
mov rsi, r13
shl rsi, 51
cmove rax, r13
vpandq ymm9, ymm20, ymm29
add rsi, rbx
cmovb rax, rdx
vpandq ymm12, ymm6, ymm30
cmovb r8, r13
cmovb rbx, rcx
vpaddq ymm9, ymm9, ymm12
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpxorq ymm7, ymm7, ymm7
mov rdx, rax
sub rdx, r8
vpxorq ymm15, ymm15, ymm15
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpmadd52huq ymm7, ymm27, ymm20
shl rsi, 50
cmove r13, rax
vpmadd52huq ymm15, ymm28, ymm6
add rsi, rbx
cmovb r13, rdx
cmovb r8, rax
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5184]
cmovb rbx, rcx
add r8, r8
vpermq ymm11, ymm21, 0xb1
sub rbx, 2
lea rax, [r13+r8]
vpmadd52luq ymm15, ymm27, ymm21
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpmadd52luq ymm7, ymm28, ymm11
sub rcx, rbx
mov rsi, r13
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5216]
shl rsi, 49
cmove rax, r13
add rsi, rbx
vpaddq ymm7, ymm7, ymm15
cmovb rax, rdx
cmovb r8, r13
vpsubq ymm7, ymm7, ymm9
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpaddq ymm7, ymm7, ymm8
mov r13, rax
movabs rcx, 2305878194659524608
vpsraq ymm8, ymm7, 52
add r8, rcx
add r13, rcx
mov rcx, r8
vpandq ymm20, ymm7, ymm14
shr rcx, 47
sub rcx, 16384
vpandq ymm9, ymm21, ymm29
shl r8, 17
shr r8, 48
vpandq ymm12, ymm11, ymm30
sub r8, 16384
mov rsi, r13
shr rsi, 47
vpaddq ymm9, ymm9, ymm12
sub rsi, 16384
shl r13, 17
vpxorq ymm7, ymm7, ymm7
shr r13, 48
sub r13, 16384
mov rax, r14
vpxorq ymm15, ymm15, ymm15
imul rax, r8
mov rdx, r15
vpmadd52huq ymm7, ymm27, ymm21
imul rdx, rcx
add rax, rdx
shr rax, 15
vpmadd52huq ymm15, ymm28, ymm11
imul r14, r13
imul r15, rsi
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5216]
add r15, r14
shr r15, 15
mov r14, rax
vpermq ymm6, ymm22, 0xb1
mov r9, r8
mov r10, rcx
vpmadd52luq ymm15, ymm27, ymm22
mov r11, r13
mov r12, rsi
vpmadd52luq ymm7, ymm28, ymm6
mov r8, r14
and r8, 32767
movabs rax, 2147483648
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5248]
add r8, rax
mov r13, r15
vpaddq ymm7, ymm7, ymm15
and r13, 32767
movabs rax, 140737488355328
add r13, rax
vpsubq ymm7, ymm7, ymm9
lea rax, [r13+r8]
mov rdx, r13
vpaddq ymm7, ymm7, ymm8
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpsraq ymm8, ymm7, 52
mov rsi, r13
shl rsi, 63
vpandq ymm21, ymm7, ymm14
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpandq ymm9, ymm22, ymm29
cmovb r8, r13
cmovb rbx, rcx
vpandq ymm12, ymm6, ymm30
add r8, r8
sub rbx, 2
vpaddq ymm9, ymm9, ymm12
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
vpxorq ymm7, ymm7, ymm7
mov rcx, -2
sub rcx, rbx
vpxorq ymm15, ymm15, ymm15
mov rsi, rax
shl rsi, 62
cmove r13, rax
vpmadd52huq ymm7, ymm27, ymm22
add rsi, rbx
cmovb r13, rdx
vpmadd52huq ymm15, ymm28, ymm6
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5248]
sub rbx, 2
lea rax, [r13+r8]
vpermq ymm11, ymm23, 0xb1
mov rdx, r13
sub rdx, r8
vpmadd52luq ymm15, ymm27, ymm23
mov rcx, -2
sub rcx, rbx
mov rsi, r13
vpmadd52luq ymm7, ymm28, ymm11
shl rsi, 61
cmove rax, r13
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5280]
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpaddq ymm7, ymm7, ymm15
cmovb rbx, rcx
add r8, r8
vpsubq ymm7, ymm7, ymm9
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpaddq ymm7, ymm7, ymm8
sub rdx, r8
mov rcx, -2
vpsraq ymm8, ymm7, 52
sub rcx, rbx
mov rsi, rax
shl rsi, 60
vpandq ymm22, ymm7, ymm14
cmove r13, rax
add rsi, rbx
vpandq ymm9, ymm23, ymm29
cmovb r13, rdx
cmovb r8, rax
vpandq ymm12, ymm11, ymm30
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpaddq ymm9, ymm9, ymm12
lea rax, [r13+r8]
mov rdx, r13
vpxorq ymm7, ymm7, ymm7
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpxorq ymm15, ymm15, ymm15
mov rsi, r13
shl rsi, 59
vpmadd52huq ymm7, ymm27, ymm23
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpmadd52huq ymm15, ymm28, ymm11
cmovb r8, r13
cmovb rbx, rcx
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5280]
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpermq ymm6, ymm24, 0xb1
mov rdx, rax
sub rdx, r8
vpmadd52luq ymm15, ymm27, ymm24
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm7, ymm28, ymm6
mov rsi, rax
shl rsi, 58
cmove r13, rax
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5312]
add rsi, rbx
cmovb r13, rdx
vpaddq ymm7, ymm7, ymm15
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpsubq ymm7, ymm7, ymm9
sub rbx, 2
lea rax, [r13+r8]
vpaddq ymm7, ymm7, ymm8
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpsraq ymm8, ymm7, 52
sub rcx, rbx
mov rsi, r13
vpandq ymm23, ymm7, ymm14
shl rsi, 57
cmove rax, r13
vpandq ymm9, ymm24, ymm29
add rsi, rbx
cmovb rax, rdx
cmovb r8, r13
vpandq ymm12, ymm6, ymm30
cmovb rbx, rcx
add r8, r8
vpaddq ymm9, ymm9, ymm12
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpxorq ymm7, ymm7, ymm7
sub rdx, r8
mov rcx, -2
vpxorq ymm15, ymm15, ymm15
sub rcx, rbx
mov rsi, rax
shl rsi, 56
vpmadd52huq ymm7, ymm27, ymm24
cmove r13, rax
add rsi, rbx
vpmadd52huq ymm15, ymm28, ymm6
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5312]
add r8, r8
sub rbx, 2
vpermq ymm11, ymm25, 0xb1
lea rax, [r13+r8]
mov rdx, r13
vpmadd52luq ymm15, ymm27, ymm25
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm7, ymm28, ymm11
mov rsi, r13
shl rsi, 55
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5344]
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpaddq ymm7, ymm7, ymm15
cmovb r8, r13
cmovb rbx, rcx
vpsubq ymm7, ymm7, ymm9
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpaddq ymm7, ymm7, ymm8
mov rdx, rax
sub rdx, r8
vpsraq ymm8, ymm7, 52
mov rcx, -2
sub rcx, rbx
mov rsi, rax
vpandq ymm24, ymm7, ymm14
shl rsi, 54
cmove r13, rax
vpandq ymm9, ymm25, ymm29
add rsi, rbx
cmovb r13, rdx
vpandq ymm12, ymm11, ymm30
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpaddq ymm9, ymm9, ymm12
sub rbx, 2
lea rax, [r13+r8]
vpxorq ymm7, ymm7, ymm7
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpxorq ymm15, ymm15, ymm15
sub rcx, rbx
mov rsi, r13
vpmadd52huq ymm7, ymm27, ymm25
shl rsi, 53
cmove rax, r13
add rsi, rbx
vpmadd52huq ymm15, ymm28, ymm11
cmovb rax, rdx
cmovb r8, r13
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5344]
cmovb rbx, rcx
add r8, r8
vpermq ymm6, ymm26, 0xb1
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpmadd52luq ymm15, ymm27, ymm26
sub rdx, r8
mov rcx, -2
vpmadd52luq ymm7, ymm28, ymm6
sub rcx, rbx
mov rsi, rax
shl rsi, 52
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5376]
cmove r13, rax
add rsi, rbx
vpaddq ymm7, ymm7, ymm15
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpsubq ymm7, ymm7, ymm9
add r8, r8
sub rbx, 2
vpsubq ymm7, ymm7, YMMWORD PTR [rdi+5592]
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpaddq ymm7, ymm7, ymm8
mov rcx, -2
sub rcx, rbx
vpsraq ymm8, ymm7, 52
mov rsi, r13
shl rsi, 51
vpandq ymm25, ymm7, ymm14
cmove rax, r13
add rsi, rbx
cmovb rax, rdx
vpandq ymm9, ymm26, ymm29
cmovb r8, r13
cmovb rbx, rcx
vpandq ymm12, ymm6, ymm30
add r8, r8
sub rbx, 2
mov r13, rax
vpaddq ymm9, ymm9, ymm12
movabs rcx, 2305878194659524608
add r8, rcx
vpxorq ymm7, ymm7, ymm7
add r13, rcx
mov rcx, r8
shr rcx, 47
vpxorq ymm15, ymm15, ymm15
sub rcx, 16384
shl r8, 17
vpmadd52huq ymm7, ymm27, ymm26
shr r8, 48
sub r8, 16384
mov rsi, r13
vpmadd52huq ymm15, ymm28, ymm6
shr rsi, 47
sub rsi, 16384
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5376]
shl r13, 17
shr r13, 48
vpaddq ymm7, ymm7, ymm15
sub r13, 16384
mov rax, r13
imul rax, r9
vpsubq ymm7, ymm7, ymm9
imul r9, r8
mov rdx, rcx
vpsubq ymm7, ymm7, ymm13
imul rdx, r11
add r9, rdx
imul r11, rsi
vpaddq ymm26, ymm7, ymm8
add r11, rax
mov rax, r13
vmovdqu64 YMMWORD PTR [rdi+5440], ymm16
imul rax, r10
imul r10, r8
mov rdx, rcx
vmovdqu64 YMMWORD PTR [rdi+5472], ymm17
imul rdx, r12
add r10, rdx
vmovdqu64 YMMWORD PTR [rdi+5504], ymm18
imul r12, rsi
add r12, rax
xor rbx, -1
shl r9, 23
shl r10, 23
shl r11, 23
shl r12, 23
neg r9
neg r10
neg r11
neg r12
vmovq xmm9, r9
vmovq xmm11, r12
vpermq ymm12, ymm11, 0x51
vporq ymm12, ymm12, ymm9
vpermq ymm9, ymm9, 0x44
vpermq ymm11, ymm11, 0x11
vporq ymm9, ymm9, ymm11
vpaddq ymm27, ymm9, ymm12
vmovq xmm9, r10
vmovq xmm11, r11
vpermq ymm12, ymm11, 0x51
vporq ymm12, ymm12, ymm9
vpermq ymm9, ymm9, 0x44
vpermq ymm11, ymm11, 0x11
vporq ymm9, ymm9, ymm11
vpaddq ymm28, ymm9, ymm12
vpsraq ymm29, ymm27, 63
vpsraq ymm30, ymm28, 63
vpaddq ymm12, ymm27, ymm28
vpsraq ymm13, ymm12, 1
vpbroadcastq ymm9, QWORD PTR [rdi+5568]
vpsubq ymm13, ymm13, ymm9
vpsllq ymm12, ymm12, 63
vpsrlq ymm12, ymm12, 12
vmovdqu64 YMMWORD PTR [rdi+5592], ymm12
vpermq ymm6, ymm16, 0xb1
vmovdqa64 ymm12, ymm14
vpmadd52luq ymm12, ymm27, ymm16
vpmadd52luq ymm12, ymm28, ymm6
vpsrlq ymm8, ymm12, 52
vmovdqu64 ymm31, YMMWORD PTR [rdi+5408]
vpmadd52luq ymm31, ymm12, YMMWORD PTR [rdi+5408]
vpandq ymm9, ymm16, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm16
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5056]
vpermq ymm11, ymm17, 0xb1
vpmadd52luq ymm15, ymm27, ymm17
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5088]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm16, ymm7, ymm14
vpandq ymm9, ymm17, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm17
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5088]
vpermq ymm6, ymm18, 0xb1
vpmadd52luq ymm15, ymm27, ymm18
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5120]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm17, ymm7, ymm14
vpandq ymm9, ymm18, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm18
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5120]
vpermq ymm11, ymm19, 0xb1
vpmadd52luq ymm15, ymm27, ymm19
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5152]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm18, ymm7, ymm14
vpandq ymm9, ymm19, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm19
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5152]
vpermq ymm6, ymm20, 0xb1
vpmadd52luq ymm15, ymm27, ymm20
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5184]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm19, ymm7, ymm14
vpandq ymm9, ymm20, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm20
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5184]
vpermq ymm11, ymm21, 0xb1
vpmadd52luq ymm15, ymm27, ymm21
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5216]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm20, ymm7, ymm14
vpandq ymm9, ymm21, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm21
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5216]
vpermq ymm6, ymm22, 0xb1
vpmadd52luq ymm15, ymm27, ymm22
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5248]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm21, ymm7, ymm14
vpandq ymm9, ymm22, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm22
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5248]
vpermq ymm11, ymm23, 0xb1
vpmadd52luq ymm15, ymm27, ymm23
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5280]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm22, ymm7, ymm14
vpandq ymm9, ymm23, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm23
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5280]
vpermq ymm6, ymm24, 0xb1
vpmadd52luq ymm15, ymm27, ymm24
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5312]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm23, ymm7, ymm14
vpandq ymm9, ymm24, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm24
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5312]
vpermq ymm11, ymm25, 0xb1
vpmadd52luq ymm15, ymm27, ymm25
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5344]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm24, ymm7, ymm14
vpandq ymm9, ymm25, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm25
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5344]
vpermq ymm6, ymm26, 0xb1
vpmadd52luq ymm15, ymm27, ymm26
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5376]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpsubq ymm7, ymm7, YMMWORD PTR [rdi+5592]
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm25, ymm7, ymm14
vpandq ymm9, ymm26, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm26
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5376]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpsubq ymm7, ymm7, ymm13
vpaddq ymm26, ymm7, ymm8
vmovdqu64 YMMWORD PTR [rdi+5440], ymm26
mov r10, QWORD PTR [rdi+5440]
sub r10, QWORD PTR [rdi+5568]
add r10, 1
mov rax, r10
neg rax
or rax, r10
sar rax, 63
xor rax, -1
mov QWORD PTR [rdi+5624], rax
movabs rax, 4096
mov QWORD PTR [rdi+5632], rax
vpbroadcastq ymm27, QWORD PTR [rdi+5632]
vpxorq ymm28, ymm28, ymm28
vpxorq ymm29, ymm29, ymm29
vpxorq ymm30, ymm30, ymm30
vpsraq ymm13, ymm27, 1
vpbroadcastq ymm9, QWORD PTR [rdi+5568]
vpsubq ymm13, ymm13, ymm9
vpxorq ymm12, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+5592], ymm12
vpermq ymm6, ymm16, 0xb1
vmovdqa64 ymm12, ymm14
vpmadd52luq ymm12, ymm27, ymm16
vpmadd52luq ymm12, ymm28, ymm6
vpsrlq ymm8, ymm12, 52
vmovdqu64 ymm31, YMMWORD PTR [rdi+5408]
vpmadd52luq ymm31, ymm12, YMMWORD PTR [rdi+5408]
vpandq ymm9, ymm16, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm16
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5056]
vpermq ymm11, ymm17, 0xb1
vpmadd52luq ymm15, ymm27, ymm17
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5088]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm16, ymm7, ymm14
vpandq ymm9, ymm17, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm17
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5088]
vpermq ymm6, ymm18, 0xb1
vpmadd52luq ymm15, ymm27, ymm18
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5120]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm17, ymm7, ymm14
vpandq ymm9, ymm18, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm18
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5120]
vpermq ymm11, ymm19, 0xb1
vpmadd52luq ymm15, ymm27, ymm19
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5152]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm18, ymm7, ymm14
vpandq ymm9, ymm19, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm19
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5152]
vpermq ymm6, ymm20, 0xb1
vpmadd52luq ymm15, ymm27, ymm20
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5184]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm19, ymm7, ymm14
vpandq ymm9, ymm20, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm20
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5184]
vpermq ymm11, ymm21, 0xb1
vpmadd52luq ymm15, ymm27, ymm21
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5216]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm20, ymm7, ymm14
vpandq ymm9, ymm21, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm21
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5216]
vpermq ymm6, ymm22, 0xb1
vpmadd52luq ymm15, ymm27, ymm22
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5248]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm21, ymm7, ymm14
vpandq ymm9, ymm22, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm22
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5248]
vpermq ymm11, ymm23, 0xb1
vpmadd52luq ymm15, ymm27, ymm23
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5280]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm22, ymm7, ymm14
vpandq ymm9, ymm23, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm23
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5280]
vpermq ymm6, ymm24, 0xb1
vpmadd52luq ymm15, ymm27, ymm24
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5312]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm23, ymm7, ymm14
vpandq ymm9, ymm24, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm24
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5312]
vpermq ymm11, ymm25, 0xb1
vpmadd52luq ymm15, ymm27, ymm25
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5344]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm24, ymm7, ymm14
vpandq ymm9, ymm25, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm25
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5344]
vpermq ymm6, ymm26, 0xb1
vpmadd52luq ymm15, ymm27, ymm26
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5376]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpsubq ymm7, ymm7, YMMWORD PTR [rdi+5592]
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm25, ymm7, ymm14
vpandq ymm9, ymm26, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm26
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5376]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpsubq ymm7, ymm7, ymm13
vpaddq ymm26, ymm7, ymm8
movabs rax, 4096
mov QWORD PTR [rdi+5632], rax
vpbroadcastq ymm27, QWORD PTR [rdi+5632]
vpxorq ymm28, ymm28, ymm28
vpxorq ymm29, ymm29, ymm29
vpxorq ymm30, ymm30, ymm30
vpsraq ymm13, ymm27, 1
vpbroadcastq ymm9, QWORD PTR [rdi+5568]
vpsubq ymm13, ymm13, ymm9
vpxorq ymm12, ymm12, ymm12
vmovdqu64 YMMWORD PTR [rdi+5592], ymm12
vpermq ymm6, ymm16, 0xb1
vmovdqa64 ymm12, ymm14
vpmadd52luq ymm12, ymm27, ymm16
vpmadd52luq ymm12, ymm28, ymm6
vpsrlq ymm8, ymm12, 52
vmovdqu64 ymm31, YMMWORD PTR [rdi+5408]
vpmadd52luq ymm31, ymm12, YMMWORD PTR [rdi+5408]
vpandq ymm9, ymm16, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm16
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5056]
vpermq ymm11, ymm17, 0xb1
vpmadd52luq ymm15, ymm27, ymm17
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5088]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm16, ymm7, ymm14
vpandq ymm9, ymm17, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm17
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5088]
vpermq ymm6, ymm18, 0xb1
vpmadd52luq ymm15, ymm27, ymm18
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5120]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm17, ymm7, ymm14
vpandq ymm9, ymm18, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm18
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5120]
vpermq ymm11, ymm19, 0xb1
vpmadd52luq ymm15, ymm27, ymm19
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5152]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm18, ymm7, ymm14
vpandq ymm9, ymm19, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm19
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5152]
vpermq ymm6, ymm20, 0xb1
vpmadd52luq ymm15, ymm27, ymm20
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5184]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm19, ymm7, ymm14
vpandq ymm9, ymm20, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm20
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5184]
vpermq ymm11, ymm21, 0xb1
vpmadd52luq ymm15, ymm27, ymm21
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5216]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm20, ymm7, ymm14
vpandq ymm9, ymm21, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm21
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5216]
vpermq ymm6, ymm22, 0xb1
vpmadd52luq ymm15, ymm27, ymm22
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5248]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm21, ymm7, ymm14
vpandq ymm9, ymm22, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm22
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5248]
vpermq ymm11, ymm23, 0xb1
vpmadd52luq ymm15, ymm27, ymm23
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5280]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm22, ymm7, ymm14
vpandq ymm9, ymm23, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm23
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5280]
vpermq ymm6, ymm24, 0xb1
vpmadd52luq ymm15, ymm27, ymm24
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5312]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm23, ymm7, ymm14
vpandq ymm9, ymm24, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm24
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5312]
vpermq ymm11, ymm25, 0xb1
vpmadd52luq ymm15, ymm27, ymm25
vpmadd52luq ymm7, ymm28, ymm11
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5344]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm24, ymm7, ymm14
vpandq ymm9, ymm25, ymm29
vpandq ymm12, ymm11, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm25
vpmadd52huq ymm15, ymm28, ymm11
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5344]
vpermq ymm6, ymm26, 0xb1
vpmadd52luq ymm15, ymm27, ymm26
vpmadd52luq ymm7, ymm28, ymm6
vpmadd52luq ymm15, ymm31, YMMWORD PTR [rdi+5376]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpsubq ymm7, ymm7, YMMWORD PTR [rdi+5592]
vpaddq ymm7, ymm7, ymm8
vpsraq ymm8, ymm7, 52
vpandq ymm25, ymm7, ymm14
vpandq ymm9, ymm26, ymm29
vpandq ymm12, ymm6, ymm30
vpaddq ymm9, ymm9, ymm12
vpxorq ymm7, ymm7, ymm7
vpxorq ymm15, ymm15, ymm15
vpmadd52huq ymm7, ymm27, ymm26
vpmadd52huq ymm15, ymm28, ymm6
vpmadd52huq ymm7, ymm31, YMMWORD PTR [rdi+5376]
vpaddq ymm7, ymm7, ymm15
vpsubq ymm7, ymm7, ymm9
vpsubq ymm7, ymm7, ymm13
vpaddq ymm26, ymm7, ymm8
vmovdqu64 YMMWORD PTR [rdi+5056], ymm16
vmovdqu64 YMMWORD PTR [rdi+5088], ymm17
vmovdqu64 YMMWORD PTR [rdi+5120], ymm18
vmovdqu64 YMMWORD PTR [rdi+5152], ymm19
vmovdqu64 YMMWORD PTR [rdi+5184], ymm20
vmovdqu64 YMMWORD PTR [rdi+5216], ymm21
vmovdqu64 YMMWORD PTR [rdi+5248], ymm22
vmovdqu64 YMMWORD PTR [rdi+5280], ymm23
vmovdqu64 YMMWORD PTR [rdi+5312], ymm24
vmovdqu64 YMMWORD PTR [rdi+5344], ymm25
vmovdqu64 YMMWORD PTR [rdi+5376], ymm26
vzeroupper
mov rax, QWORD PTR [rdi+5072]
mov rbx, rax
mov rax, QWORD PTR [rdi+5104]
shl rax, 52
or rbx, rax
mov rax, QWORD PTR [rdi+5104]
shr rax, 12
mov rbp, rax
mov rax, QWORD PTR [rdi+5136]
shl rax, 40
or rbp, rax
mov rax, QWORD PTR [rdi+5136]
shr rax, 24
mov rsi, rax
mov rax, QWORD PTR [rdi+5168]
shl rax, 28
or rsi, rax
mov rax, QWORD PTR [rdi+5168]
shr rax, 36
mov r8, rax
mov rax, QWORD PTR [rdi+5200]
shl rax, 16
or r8, rax
mov rax, QWORD PTR [rdi+5200]
shr rax, 48
mov r9, rax
mov rax, QWORD PTR [rdi+5232]
shl rax, 4
or r9, rax
mov rax, QWORD PTR [rdi+5264]
shl rax, 56
or r9, rax
mov rax, QWORD PTR [rdi+5264]
shr rax, 8
mov r10, rax
mov rax, QWORD PTR [rdi+5296]
shl rax, 44
or r10, rax
mov rax, QWORD PTR [rdi+5296]
shr rax, 20
mov r11, rax
mov rax, QWORD PTR [rdi+5328]
shl rax, 32
or r11, rax
mov rax, QWORD PTR [rdi+5328]
shr rax, 32
mov r12, rax
mov rax, QWORD PTR [rdi+5360]
shl rax, 20
or r12, rax
mov rax, QWORD PTR [rdi+5360]
shr rax, 44
mov r13, rax
mov rax, QWORD PTR [rdi+5392]
sub rax, QWORD PTR [rdi+5568]
shl rax, 8
or r13, rax
mov rax, QWORD PTR [rdi+5392]
sub rax, QWORD PTR [rdi+5568]
sar rax, 56
mov r14, rax
mov r15, QWORD PTR [rdi+5624]
xor rbx, r15
xor rbp, r15
xor rsi, r15
xor r8, r15
xor r9, r15
xor r10, r15
xor r11, r15
xor r12, r15
xor r13, r15
xor r14, r15
and r15, 1
add rbx, r15
adc rbp, 0
adc rsi, 0
adc r8, 0
adc r9, 0
adc r10, 0
adc r11, 0
adc r12, 0
adc r13, 0
adc r14, 0
mov rax, QWORD PTR [rdi+1288]
shl rax, 1
mov QWORD PTR [rdi+5056], rax
mov rax, QWORD PTR [rdi+1296]
mov rdx, QWORD PTR [rdi+1288]
shld rax, rdx, 1
mov QWORD PTR [rdi+5064], rax
mov rax, QWORD PTR [rdi+1304]
mov rdx, QWORD PTR [rdi+1296]
shld rax, rdx, 1
mov QWORD PTR [rdi+5072], rax
mov rax, QWORD PTR [rdi+1312]
mov rdx, QWORD PTR [rdi+1304]
shld rax, rdx, 1
mov QWORD PTR [rdi+5080], rax
mov rax, QWORD PTR [rdi+1320]
mov rdx, QWORD PTR [rdi+1312]
shld rax, rdx, 1
mov QWORD PTR [rdi+5088], rax
mov rax, QWORD PTR [rdi+1328]
mov rdx, QWORD PTR [rdi+1320]
shld rax, rdx, 1
mov QWORD PTR [rdi+5096], rax
mov rax, QWORD PTR [rdi+1336]
mov rdx, QWORD PTR [rdi+1328]
shld rax, rdx, 1
mov QWORD PTR [rdi+5104], rax
mov rax, QWORD PTR [rdi+1344]
mov rdx, QWORD PTR [rdi+1336]
shld rax, rdx, 1
mov QWORD PTR [rdi+5112], rax
mov rax, QWORD PTR [rdi+1352]
mov rdx, QWORD PTR [rdi+1344]
shld rax, rdx, 1
mov QWORD PTR [rdi+5120], rax
mov rax, QWORD PTR [rdi+1352]
shr rax, 63
mov QWORD PTR [rdi+5128], rax
add rbx, QWORD PTR [rdi+5056]
adc rbp, QWORD PTR [rdi+5064]
adc rsi, QWORD PTR [rdi+5072]
adc r8, QWORD PTR [rdi+5080]
adc r9, QWORD PTR [rdi+5088]
adc r10, QWORD PTR [rdi+5096]
adc r11, QWORD PTR [rdi+5104]
adc r12, QWORD PTR [rdi+5112]
adc r13, QWORD PTR [rdi+5120]
adc r14, QWORD PTR [rdi+5128]
mov QWORD PTR [rdi+5056], rbx
mov QWORD PTR [rdi+5064], rbp
mov QWORD PTR [rdi+5072], rsi
mov QWORD PTR [rdi+5080], r8
mov QWORD PTR [rdi+5088], r9
mov QWORD PTR [rdi+5096], r10
mov QWORD PTR [rdi+5104], r11
mov QWORD PTR [rdi+5112], r12
mov QWORD PTR [rdi+5120], r13
mov QWORD PTR [rdi+5128], r14
sub rbx, QWORD PTR [rdi+1288]
sbb rbp, QWORD PTR [rdi+1296]
sbb rsi, QWORD PTR [rdi+1304]
sbb r8, QWORD PTR [rdi+1312]
sbb r9, QWORD PTR [rdi+1320]
sbb r10, QWORD PTR [rdi+1328]
sbb r11, QWORD PTR [rdi+1336]
sbb r12, QWORD PTR [rdi+1344]
sbb r13, QWORD PTR [rdi+1352]
sbb r14, 0
test r14, r14
cmovs rbx, QWORD PTR [rdi+5056]
cmovs rbp, QWORD PTR [rdi+5064]
cmovs rsi, QWORD PTR [rdi+5072]
cmovs r8, QWORD PTR [rdi+5080]
cmovs r9, QWORD PTR [rdi+5088]
cmovs r10, QWORD PTR [rdi+5096]
cmovs r11, QWORD PTR [rdi+5104]
cmovs r12, QWORD PTR [rdi+5112]
cmovs r13, QWORD PTR [rdi+5120]
cmovs r14, QWORD PTR [rdi+5128]
mov QWORD PTR [rdi+5056], rbx
mov QWORD PTR [rdi+5064], rbp
mov QWORD PTR [rdi+5072], rsi
mov QWORD PTR [rdi+5080], r8
mov QWORD PTR [rdi+5088], r9
mov QWORD PTR [rdi+5096], r10
mov QWORD PTR [rdi+5104], r11
mov QWORD PTR [rdi+5112], r12
mov QWORD PTR [rdi+5120], r13
mov QWORD PTR [rdi+5128], r14
sub rbx, QWORD PTR [rdi+1288]
sbb rbp, QWORD PTR [rdi+1296]
sbb rsi, QWORD PTR [rdi+1304]
sbb r8, QWORD PTR [rdi+1312]
sbb r9, QWORD PTR [rdi+1320]
sbb r10, QWORD PTR [rdi+1328]
sbb r11, QWORD PTR [rdi+1336]
sbb r12, QWORD PTR [rdi+1344]
sbb r13, QWORD PTR [rdi+1352]
sbb r14, 0
test r14, r14
cmovs rbx, QWORD PTR [rdi+5056]
cmovs rbp, QWORD PTR [rdi+5064]
cmovs rsi, QWORD PTR [rdi+5072]
cmovs r8, QWORD PTR [rdi+5080]
cmovs r9, QWORD PTR [rdi+5088]
cmovs r10, QWORD PTR [rdi+5096]
cmovs r11, QWORD PTR [rdi+5104]
cmovs r12, QWORD PTR [rdi+5112]
cmovs r13, QWORD PTR [rdi+5120]
cmovs r14, QWORD PTR [rdi+5128]
mov QWORD PTR [rdi+2152], rbx
mov QWORD PTR [rdi+2160], rbp
mov QWORD PTR [rdi+2168], rsi
mov QWORD PTR [rdi+2176], r8
mov QWORD PTR [rdi+2184], r9
mov QWORD PTR [rdi+2192], r10
mov QWORD PTR [rdi+2200], r11
mov QWORD PTR [rdi+2208], r12
mov QWORD PTR [rdi+2216], r13
pop r15
pop r14
pop r13
pop r12
pop rbp
pop rbx
ret
"#,
    )
}
