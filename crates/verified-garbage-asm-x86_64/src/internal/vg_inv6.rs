//! Prototype (measurement only, bench/ branch): `vg_inv6` with the update in
//! IFMA lanes, spread among the divsteps. Never merged.
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_inv6() {
    core::arch::naked_asm!(
        r#"push rbx
push rbp
push rsi
push r12
push r13
push r14
push r15
movabs rax, 2251799813685248
mov QWORD PTR [rdi+3816], rax
movabs rax, 4503599627370495
mov QWORD PTR [rdi+3824], rax
vpbroadcastq ymm4, QWORD PTR [rdi+3824]
movabs rcx, 4503599627370495
mov edx, 1048575
movabs r8, 2251799813685248
mov rax, QWORD PTR [rdi+880]
and rax, rcx
mov QWORD PTR [rdi+3400], rax
mov rax, QWORD PTR [rdi+928]
and rax, rcx
mov QWORD PTR [rdi+3408], rax
mov rax, QWORD PTR [rdi+1504]
and rax, rcx
mov QWORD PTR [rdi+3424], rax
xor eax, eax
mov QWORD PTR [rdi+3416], rax
mov rax, QWORD PTR [rdi+886]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3432], rax
mov rax, QWORD PTR [rdi+934]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3440], rax
mov rax, QWORD PTR [rdi+1510]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3456], rax
xor eax, eax
mov QWORD PTR [rdi+3448], rax
mov rax, QWORD PTR [rdi+893]
and rax, rcx
mov QWORD PTR [rdi+3464], rax
mov rax, QWORD PTR [rdi+941]
and rax, rcx
mov QWORD PTR [rdi+3472], rax
mov rax, QWORD PTR [rdi+1517]
and rax, rcx
mov QWORD PTR [rdi+3488], rax
xor eax, eax
mov QWORD PTR [rdi+3480], rax
mov rax, QWORD PTR [rdi+899]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3496], rax
mov rax, QWORD PTR [rdi+947]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3504], rax
mov rax, QWORD PTR [rdi+1523]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3520], rax
xor eax, eax
mov QWORD PTR [rdi+3512], rax
mov rax, QWORD PTR [rdi+906]
and rax, rcx
mov QWORD PTR [rdi+3528], rax
mov rax, QWORD PTR [rdi+954]
and rax, rcx
mov QWORD PTR [rdi+3536], rax
mov rax, QWORD PTR [rdi+1530]
and rax, rcx
mov QWORD PTR [rdi+3552], rax
xor eax, eax
mov QWORD PTR [rdi+3544], rax
mov rax, QWORD PTR [rdi+912]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3560], rax
mov rax, QWORD PTR [rdi+960]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3568], rax
mov rax, QWORD PTR [rdi+1536]
shr rax, 4
and rax, rcx
mov QWORD PTR [rdi+3584], rax
xor eax, eax
mov QWORD PTR [rdi+3576], rax
mov rax, QWORD PTR [rdi+919]
and rax, rcx
mov QWORD PTR [rdi+3592], rax
mov rax, QWORD PTR [rdi+967]
and rax, rcx
mov QWORD PTR [rdi+3600], rax
mov rax, QWORD PTR [rdi+1543]
and rax, rcx
mov QWORD PTR [rdi+3616], rax
xor eax, eax
mov QWORD PTR [rdi+3608], rax
mov rax, QWORD PTR [rdi+925]
shr rax, 4
and rax, rdx
add rax, r8
mov QWORD PTR [rdi+3624], rax
mov rax, QWORD PTR [rdi+973]
shr rax, 4
and rax, rdx
add rax, r8
mov QWORD PTR [rdi+3632], rax
mov rax, QWORD PTR [rdi+1549]
shr rax, 4
and rax, rdx
add rax, r8
mov QWORD PTR [rdi+3648], rax
mov QWORD PTR [rdi+3640], r8
vmovdqu64 ymm16, YMMWORD PTR [rdi+3400]
vmovdqu64 ymm17, YMMWORD PTR [rdi+3432]
vmovdqu64 ymm18, YMMWORD PTR [rdi+3464]
vmovdqu64 ymm19, YMMWORD PTR [rdi+3496]
vmovdqu64 ymm20, YMMWORD PTR [rdi+3528]
vmovdqu64 ymm21, YMMWORD PTR [rdi+3560]
vmovdqu64 ymm22, YMMWORD PTR [rdi+3592]
vmovdqu64 ymm23, YMMWORD PTR [rdi+3624]
vmovdqu64 YMMWORD PTR [rdi+3688], ymm16
vmovdqu64 YMMWORD PTR [rdi+3720], ymm17
vmovdqu64 YMMWORD PTR [rdi+3752], ymm18
mov rax, QWORD PTR [rdi+3400]
mov QWORD PTR [rdi+3416], rax
mov QWORD PTR [rdi+3424], rax
xor eax, eax
mov QWORD PTR [rdi+3400], rax
mov QWORD PTR [rdi+3408], rax
mov rax, QWORD PTR [rdi+3432]
mov QWORD PTR [rdi+3448], rax
mov QWORD PTR [rdi+3456], rax
xor eax, eax
mov QWORD PTR [rdi+3432], rax
mov QWORD PTR [rdi+3440], rax
mov rax, QWORD PTR [rdi+3464]
mov QWORD PTR [rdi+3480], rax
mov QWORD PTR [rdi+3488], rax
xor eax, eax
mov QWORD PTR [rdi+3464], rax
mov QWORD PTR [rdi+3472], rax
mov rax, QWORD PTR [rdi+3496]
mov QWORD PTR [rdi+3512], rax
mov QWORD PTR [rdi+3520], rax
xor eax, eax
mov QWORD PTR [rdi+3496], rax
mov QWORD PTR [rdi+3504], rax
mov rax, QWORD PTR [rdi+3528]
mov QWORD PTR [rdi+3544], rax
mov QWORD PTR [rdi+3552], rax
xor eax, eax
mov QWORD PTR [rdi+3528], rax
mov QWORD PTR [rdi+3536], rax
mov rax, QWORD PTR [rdi+3560]
mov QWORD PTR [rdi+3576], rax
mov QWORD PTR [rdi+3584], rax
xor eax, eax
mov QWORD PTR [rdi+3560], rax
mov QWORD PTR [rdi+3568], rax
mov rax, QWORD PTR [rdi+3592]
mov QWORD PTR [rdi+3608], rax
mov QWORD PTR [rdi+3616], rax
xor eax, eax
mov QWORD PTR [rdi+3592], rax
mov QWORD PTR [rdi+3600], rax
mov rax, QWORD PTR [rdi+3624]
sub rax, r8
mov QWORD PTR [rdi+3640], rax
mov QWORD PTR [rdi+3648], rax
xor eax, eax
mov QWORD PTR [rdi+3624], rax
mov QWORD PTR [rdi+3632], rax
mov rax, QWORD PTR [rdi+4048]
mov QWORD PTR [rdi+3672], rax
mov QWORD PTR [rdi+3680], rax
xor eax, eax
mov QWORD PTR [rdi+3656], rax
mov QWORD PTR [rdi+3664], rax
movabs r9, 2251799813685248
mov r12, r9
xor r10d, r10d
xor r11d, r11d
mov rcx, QWORD PTR [rdi+3688]
mov rax, QWORD PTR [rdi+3720]
mov rdx, rax
shl rax, 52
or rcx, rax
mov QWORD PTR [rdi+3784], rcx
shr rdx, 12
mov rax, QWORD PTR [rdi+3752]
shl rax, 40
or rdx, rax
mov QWORD PTR [rdi+3792], rdx
mov rcx, QWORD PTR [rdi+3696]
mov rax, QWORD PTR [rdi+3728]
mov rdx, rax
shl rax, 52
or rcx, rax
mov QWORD PTR [rdi+3800], rcx
shr rdx, 12
mov rax, QWORD PTR [rdi+3760]
shl rax, 40
or rdx, rax
mov QWORD PTR [rdi+3808], rdx
mov rax, r9
mul QWORD PTR [rdi+3784]
mov rcx, rax
mov rbp, rdx
mov rax, QWORD PTR [rdi+3792]
imul rax, r9
add rbp, rax
mov rax, r9
sar rax, 63
and rax, QWORD PTR [rdi+3784]
sub rbp, rax
mov rax, r10
mul QWORD PTR [rdi+3800]
add rcx, rax
adc rbp, rdx
mov rax, QWORD PTR [rdi+3808]
imul rax, r10
add rbp, rax
mov rax, r10
sar rax, 63
and rax, QWORD PTR [rdi+3800]
sub rbp, rax
shld rbp, rcx, 13
neg rbp
mov rsi, rbp
mov rax, r11
mul QWORD PTR [rdi+3784]
mov rcx, rax
mov rbp, rdx
mov rax, QWORD PTR [rdi+3792]
imul rax, r11
add rbp, rax
mov rax, r11
sar rax, 63
and rax, QWORD PTR [rdi+3784]
sub rbp, rax
mov rax, r12
mul QWORD PTR [rdi+3800]
add rcx, rax
adc rbp, rdx
mov rax, QWORD PTR [rdi+3808]
imul rax, r12
add rbp, rax
mov rax, r12
sar rax, 63
and rax, QWORD PTR [rdi+3800]
sub rbp, rax
shld rbp, rcx, 13
neg rbp
mov r15, rbp
imul r9, r9, -2
imul r10, r10, -2
imul r11, r11, -2
imul r12, r12, -2
vmovq xmm0, r9
vmovq xmm1, r12
vpermq ymm0, ymm0, 0x44
vpermq ymm1, ymm1, 0x11
vporq ymm24, ymm0, ymm1
vmovq xmm0, r10
vmovq xmm1, r11
vpermq ymm0, ymm0, 0x44
vpermq ymm1, ymm1, 0x11
vporq ymm25, ymm0, ymm1
vpsraq ymm26, ymm24, 63
vpsraq ymm27, ymm25, 63
vpaddq ymm3, ymm24, ymm25
vpsraq ymm3, ymm3, 1
vpbroadcastq ymm0, QWORD PTR [rdi+3816]
vpsubq ymm3, ymm3, ymm0
mov ebx, 1
mov r14d, 18
1:
xor rbx, -1
vpermq ymm29, ymm16, 0xb1
mov r8, rsi
and r8, 32767
movabs rax, 2147483648
add r8, rax
mov r13, r15
and r13, 32767
movabs rax, 140737488355328
vmovdqa64 ymm2, ymm4
add r13, rax
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm2, ymm24, ymm16
mov rbp, r13
shl rbp, 63
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpmadd52luq ymm2, ymm25, ymm29
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
vpsrlq ymm31, ymm2, 52
sub rcx, rbx
mov rbp, rax
shl rbp, 62
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
vmovdqu64 ymm28, YMMWORD PTR [rdi+3656]
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpmadd52luq ymm28, ymm2, YMMWORD PTR [rdi+3656]
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 61
cmove rax, r13
add rbp, rbx
vpandq ymm0, ymm16, ymm26
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpandq ymm2, ymm29, ymm27
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 60
cmove r13, rax
vpaddq ymm0, ymm0, ymm2
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpxorq ymm30, ymm30, ymm30
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
vpxorq ymm5, ymm5, ymm5
shl rbp, 59
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
vpmadd52huq ymm30, ymm24, ymm16
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52huq ymm5, ymm25, ymm29
mov rbp, rax
shl rbp, 58
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3400]
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpermq ymm1, ymm17, 0xb1
sub rcx, rbx
mov rbp, r13
shl rbp, 57
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
vpmadd52luq ymm5, ymm24, ymm17
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpmadd52luq ymm30, ymm25, ymm1
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 56
cmove r13, rax
add rbp, rbx
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3432]
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpaddq ymm30, ymm30, ymm5
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 55
vpsubq ymm30, ymm30, ymm0
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpaddq ymm30, ymm30, ymm31
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
vpsraq ymm31, ymm30, 52
shl rbp, 54
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpandq ymm16, ymm30, ymm4
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpandq ymm0, ymm17, ymm26
mov rbp, r13
shl rbp, 53
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
vpandq ymm2, ymm1, ymm27
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
vpaddq ymm0, ymm0, ymm2
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 52
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
vpxorq ymm30, ymm30, ymm30
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpxorq ymm5, ymm5, ymm5
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 51
cmove rax, r13
vpmadd52huq ymm30, ymm24, ymm17
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpmadd52huq ymm5, ymm25, ymm1
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 50
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3432]
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpermq ymm29, ymm18, 0xb1
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
vpmadd52luq ymm5, ymm24, ymm18
shl rbp, 49
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpmadd52luq ymm30, ymm25, ymm29
add r8, r8
sub rbx, 2
mov r13, rax
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3464]
mov rcx, r8
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
sub r8, 16384
mov rbp, r13
vpaddq ymm30, ymm30, ymm5
shr rbp, 47
sub rbp, 16384
shl r13, 17
shr r13, 48
sub r13, 16384
mov rax, rsi
vpsubq ymm30, ymm30, ymm0
imul rax, r8
mov rdx, r15
imul rdx, rcx
add rax, rdx
shr rax, 15
imul rsi, r13
vpaddq ymm30, ymm30, ymm31
imul r15, rbp
add r15, rsi
shr r15, 15
mov rsi, rax
mov r9, r8
mov r10, rcx
mov r11, r13
vpsraq ymm31, ymm30, 52
mov r12, rbp
mov r8, rsi
and r8, 32767
movabs rax, 2147483648
add r8, rax
mov r13, r15
vpandq ymm17, ymm30, ymm4
and r13, 32767
movabs rax, 140737488355328
add r13, rax
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpandq ymm0, ymm18, ymm26
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 63
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
vpandq ymm2, ymm29, ymm27
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpaddq ymm0, ymm0, ymm2
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 62
cmove r13, rax
vpxorq ymm30, ymm30, ymm30
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpxorq ymm5, ymm5, ymm5
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 61
vpmadd52huq ymm30, ymm24, ymm18
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
vpmadd52huq ymm5, ymm25, ymm29
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3464]
shl rbp, 60
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpermq ymm1, ymm19, 0xb1
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpmadd52luq ymm5, ymm24, ymm19
mov rbp, r13
shl rbp, 59
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
vpmadd52luq ymm30, ymm25, ymm1
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3496]
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 58
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
vpaddq ymm30, ymm30, ymm5
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpsubq ymm30, ymm30, ymm0
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 57
cmove rax, r13
vpaddq ymm30, ymm30, ymm31
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpsraq ymm31, ymm30, 52
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 56
vpandq ymm18, ymm30, ymm4
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpandq ymm0, ymm19, ymm26
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
vpandq ymm2, ymm1, ymm27
shl rbp, 55
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpaddq ymm0, ymm0, ymm2
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
vpxorq ymm30, ymm30, ymm30
sub rcx, rbx
mov rbp, rax
shl rbp, 54
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
vpxorq ymm5, ymm5, ymm5
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpmadd52huq ymm30, ymm24, ymm19
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 53
cmove rax, r13
add rbp, rbx
vpmadd52huq ymm5, ymm25, ymm1
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3496]
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 52
cmove r13, rax
vpermq ymm29, ymm20, 0xb1
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpmadd52luq ymm5, ymm24, ymm20
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 51
vpmadd52luq ymm30, ymm25, ymm29
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3528]
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpaddq ymm30, ymm30, ymm5
mov rbp, rax
shl rbp, 50
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpsubq ymm30, ymm30, ymm0
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
vpaddq ymm30, ymm30, ymm31
sub rcx, rbx
mov rbp, r13
shl rbp, 49
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
vpsraq ymm31, ymm30, 52
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
movabs rcx, 2305878194659524608
add r8, rcx
vpandq ymm19, ymm30, ymm4
add r13, rcx
mov rcx, r8
shr rcx, 47
sub rcx, 16384
shl r8, 17
shr r8, 48
vpandq ymm0, ymm20, ymm26
sub r8, 16384
mov rbp, r13
shr rbp, 47
sub rbp, 16384
shl r13, 17
shr r13, 48
vpandq ymm2, ymm29, ymm27
sub r13, 16384
mov rax, rsi
imul rax, r8
mov rdx, r15
imul rdx, rcx
add rax, rdx
shr rax, 15
vpaddq ymm0, ymm0, ymm2
imul rsi, r13
imul r15, rbp
add r15, rsi
shr r15, 15
mov rsi, rax
mov rax, r13
vpxorq ymm30, ymm30, ymm30
imul rax, r9
imul r9, r8
mov rdx, rcx
imul rdx, r11
add r9, rdx
imul r11, rbp
vpxorq ymm5, ymm5, ymm5
add r11, rax
mov rax, r13
imul rax, r10
imul r10, r8
mov rdx, rcx
imul rdx, r12
add r10, rdx
vpmadd52huq ymm30, ymm24, ymm20
imul r12, rbp
add r12, rax
mov r8, rsi
and r8, 32767
movabs rax, 2147483648
add r8, rax
vpmadd52huq ymm5, ymm25, ymm29
mov r13, r15
and r13, 32767
movabs rax, 140737488355328
add r13, rax
lea rax, [r13+r8]
mov rdx, r13
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3528]
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 63
cmove rax, r13
add rbp, rbx
vpermq ymm1, ymm21, 0xb1
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpmadd52luq ymm5, ymm24, ymm21
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 62
vpmadd52luq ymm30, ymm25, ymm1
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3560]
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
vpaddq ymm30, ymm30, ymm5
shl rbp, 61
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpsubq ymm30, ymm30, ymm0
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpaddq ymm30, ymm30, ymm31
mov rbp, rax
shl rbp, 60
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
vpsraq ymm31, ymm30, 52
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpandq ymm20, ymm30, ymm4
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 59
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
vpandq ymm0, ymm21, ymm26
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
vpandq ymm2, ymm1, ymm27
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 58
cmove r13, rax
vpaddq ymm0, ymm0, ymm2
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
vpxorq ymm30, ymm30, ymm30
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 57
vpxorq ymm5, ymm5, ymm5
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpmadd52huq ymm30, ymm24, ymm21
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
vpmadd52huq ymm5, ymm25, ymm1
shl rbp, 56
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3560]
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpermq ymm29, ymm22, 0xb1
mov rbp, r13
shl rbp, 55
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
vpmadd52luq ymm5, ymm24, ymm22
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
vpmadd52luq ymm30, ymm25, ymm29
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 54
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3592]
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpaddq ymm30, ymm30, ymm5
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 53
cmove rax, r13
vpsubq ymm30, ymm30, ymm0
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpaddq ymm30, ymm30, ymm31
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 52
vpsraq ymm31, ymm30, 52
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpandq ymm21, ymm30, ymm4
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
vpandq ymm0, ymm22, ymm26
shl rbp, 51
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
vpandq ymm2, ymm29, ymm27
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
vpaddq ymm0, ymm0, ymm2
sub rcx, rbx
mov rbp, rax
shl rbp, 50
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
vpxorq ymm30, ymm30, ymm30
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
vpxorq ymm5, ymm5, ymm5
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 49
cmove rax, r13
add rbp, rbx
vpmadd52huq ymm30, ymm24, ymm22
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
mov r13, rax
movabs rcx, 2305878194659524608
vpmadd52huq ymm5, ymm25, ymm29
add r8, rcx
add r13, rcx
mov rcx, r8
shr rcx, 47
sub rcx, 16384
shl r8, 17
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3592]
shr r8, 48
sub r8, 16384
mov rbp, r13
shr rbp, 47
sub rbp, 16384
shl r13, 17
vpermq ymm1, ymm23, 0xb1
shr r13, 48
sub r13, 16384
mov rax, rsi
imul rax, r8
mov rdx, r15
imul rdx, rcx
add rax, rdx
vpmadd52luq ymm5, ymm24, ymm23
shr rax, 15
imul rsi, r13
imul r15, rbp
add r15, rsi
shr r15, 15
mov rsi, rax
vpmadd52luq ymm30, ymm25, ymm1
mov rax, r13
imul rax, r9
imul r9, r8
mov rdx, rcx
imul rdx, r11
add r9, rdx
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3624]
imul r11, rbp
add r11, rax
mov rax, r13
imul rax, r10
imul r10, r8
mov rdx, rcx
imul rdx, r12
vpaddq ymm30, ymm30, ymm5
add r10, rdx
imul r12, rbp
add r12, rax
mov r8, rsi
and r8, 32767
movabs rax, 2147483648
vpsubq ymm30, ymm30, ymm0
add r8, rax
mov r13, r15
and r13, 32767
movabs rax, 140737488355328
add r13, rax
lea rax, [r13+r8]
vpaddq ymm30, ymm30, ymm31
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 63
cmove rax, r13
vpsraq ymm31, ymm30, 52
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpandq ymm22, ymm30, ymm4
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
vpandq ymm0, ymm23, ymm26
shl rbp, 62
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
vpandq ymm2, ymm1, ymm27
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
sub rdx, r8
mov rcx, -2
sub rcx, rbx
vpaddq ymm0, ymm0, ymm2
mov rbp, r13
shl rbp, 61
cmove rax, r13
add rbp, rbx
cmovb rax, rdx
cmovb r8, r13
vpxorq ymm30, ymm30, ymm30
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
mov rdx, rax
sub rdx, r8
mov rcx, -2
vpxorq ymm5, ymm5, ymm5
sub rcx, rbx
mov rbp, rax
shl rbp, 60
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
vpmadd52huq ymm30, ymm24, ymm23
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea rax, [r13+r8]
mov rdx, r13
vpmadd52huq ymm5, ymm25, ymm1
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, r13
shl rbp, 59
cmove rax, r13
add rbp, rbx
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3624]
cmovb rax, rdx
cmovb r8, r13
cmovb rbx, rcx
add r8, r8
sub rbx, 2
lea r13, [rax+r8]
vpaddq ymm30, ymm30, ymm5
mov rdx, rax
sub rdx, r8
mov rcx, -2
sub rcx, rbx
mov rbp, rax
shl rbp, 58
vpsubq ymm30, ymm30, ymm0
cmove r13, rax
add rbp, rbx
cmovb r13, rdx
cmovb r8, rax
cmovb rbx, rcx
add r8, r8
sub rbx, 2
vpsubq ymm30, ymm30, ymm3
movabs rcx, 2305878194659524608
add r8, rcx
add r13, rcx
mov rcx, r8
shr rcx, 47
sub rcx, 16384
vpaddq ymm23, ymm30, ymm31
shl r8, 17
shr r8, 48
sub r8, 16384
mov rbp, r13
shr rbp, 47
sub rbp, 16384
vmovdqu64 YMMWORD PTR [rdi+3688], ymm16
shl r13, 17
shr r13, 48
sub r13, 16384
mov rax, r13
imul rax, r9
imul r9, r8
mov rdx, rcx
vmovdqu64 YMMWORD PTR [rdi+3720], ymm17
imul rdx, r11
add r9, rdx
imul r11, rbp
add r11, rax
mov rax, r13
imul rax, r10
vmovdqu64 YMMWORD PTR [rdi+3752], ymm18
imul r10, r8
mov rdx, rcx
imul rdx, r12
add r10, rdx
imul r12, rbp
add r12, rax
xor rbx, -1
mov rcx, QWORD PTR [rdi+3688]
mov rax, QWORD PTR [rdi+3720]
mov rdx, rax
shl rax, 52
or rcx, rax
mov QWORD PTR [rdi+3784], rcx
shr rdx, 12
mov rax, QWORD PTR [rdi+3752]
shl rax, 40
or rdx, rax
mov QWORD PTR [rdi+3792], rdx
mov rcx, QWORD PTR [rdi+3696]
mov rax, QWORD PTR [rdi+3728]
mov rdx, rax
shl rax, 52
or rcx, rax
mov QWORD PTR [rdi+3800], rcx
shr rdx, 12
mov rax, QWORD PTR [rdi+3760]
shl rax, 40
or rdx, rax
mov QWORD PTR [rdi+3808], rdx
mov rax, r9
mul QWORD PTR [rdi+3784]
mov rcx, rax
mov rbp, rdx
mov rax, QWORD PTR [rdi+3792]
imul rax, r9
add rbp, rax
mov rax, r9
sar rax, 63
and rax, QWORD PTR [rdi+3784]
sub rbp, rax
mov rax, r10
mul QWORD PTR [rdi+3800]
add rcx, rax
adc rbp, rdx
mov rax, QWORD PTR [rdi+3808]
imul rax, r10
add rbp, rax
mov rax, r10
sar rax, 63
and rax, QWORD PTR [rdi+3800]
sub rbp, rax
shld rbp, rcx, 13
neg rbp
mov rsi, rbp
mov rax, r11
mul QWORD PTR [rdi+3784]
mov rcx, rax
mov rbp, rdx
mov rax, QWORD PTR [rdi+3792]
imul rax, r11
add rbp, rax
mov rax, r11
sar rax, 63
and rax, QWORD PTR [rdi+3784]
sub rbp, rax
mov rax, r12
mul QWORD PTR [rdi+3800]
add rcx, rax
adc rbp, rdx
mov rax, QWORD PTR [rdi+3808]
imul rax, r12
add rbp, rax
mov rax, r12
sar rax, 63
and rax, QWORD PTR [rdi+3800]
sub rbp, rax
shld rbp, rcx, 13
neg rbp
mov r15, rbp
imul r9, r9, -2
imul r10, r10, -2
imul r11, r11, -2
imul r12, r12, -2
vmovq xmm0, r9
vmovq xmm1, r12
vpermq ymm0, ymm0, 0x44
vpermq ymm1, ymm1, 0x11
vporq ymm24, ymm0, ymm1
vmovq xmm0, r10
vmovq xmm1, r11
vpermq ymm0, ymm0, 0x44
vpermq ymm1, ymm1, 0x11
vporq ymm25, ymm0, ymm1
vpsraq ymm26, ymm24, 63
vpsraq ymm27, ymm25, 63
vpaddq ymm3, ymm24, ymm25
vpsraq ymm3, ymm3, 1
vpbroadcastq ymm0, QWORD PTR [rdi+3816]
vpsubq ymm3, ymm3, ymm0
sub r14, 1
jne 1b
vpermq ymm29, ymm16, 0xb1
vmovdqa64 ymm2, ymm4
vpmadd52luq ymm2, ymm24, ymm16
vpmadd52luq ymm2, ymm25, ymm29
vpsrlq ymm31, ymm2, 52
vmovdqu64 ymm28, YMMWORD PTR [rdi+3656]
vpmadd52luq ymm28, ymm2, YMMWORD PTR [rdi+3656]
vpandq ymm0, ymm16, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm16
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3400]
vpermq ymm1, ymm17, 0xb1
vpmadd52luq ymm5, ymm24, ymm17
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3432]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm16, ymm30, ymm4
vpandq ymm0, ymm17, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm17
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3432]
vpermq ymm29, ymm18, 0xb1
vpmadd52luq ymm5, ymm24, ymm18
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3464]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm17, ymm30, ymm4
vpandq ymm0, ymm18, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm18
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3464]
vpermq ymm1, ymm19, 0xb1
vpmadd52luq ymm5, ymm24, ymm19
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3496]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm18, ymm30, ymm4
vpandq ymm0, ymm19, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm19
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3496]
vpermq ymm29, ymm20, 0xb1
vpmadd52luq ymm5, ymm24, ymm20
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3528]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm19, ymm30, ymm4
vpandq ymm0, ymm20, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm20
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3528]
vpermq ymm1, ymm21, 0xb1
vpmadd52luq ymm5, ymm24, ymm21
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3560]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm20, ymm30, ymm4
vpandq ymm0, ymm21, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm21
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3560]
vpermq ymm29, ymm22, 0xb1
vpmadd52luq ymm5, ymm24, ymm22
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3592]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm21, ymm30, ymm4
vpandq ymm0, ymm22, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm22
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3592]
vpermq ymm1, ymm23, 0xb1
vpmadd52luq ymm5, ymm24, ymm23
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3624]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm22, ymm30, ymm4
vpandq ymm0, ymm23, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm23
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3624]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpsubq ymm30, ymm30, ymm3
vpaddq ymm23, ymm30, ymm31
vmovdqu64 YMMWORD PTR [rdi+3688], ymm23
mov r15, QWORD PTR [rdi+3688]
sub r15, QWORD PTR [rdi+3816]
sar r15, 63
movabs rax, 2
mov QWORD PTR [rdi+3832], rax
vpbroadcastq ymm24, QWORD PTR [rdi+3832]
vpxorq ymm25, ymm25, ymm25
vpxorq ymm26, ymm26, ymm26
vpxorq ymm27, ymm27, ymm27
vpsraq ymm3, ymm24, 1
vpbroadcastq ymm0, QWORD PTR [rdi+3816]
vpsubq ymm3, ymm3, ymm0
vpermq ymm29, ymm16, 0xb1
vmovdqa64 ymm2, ymm4
vpmadd52luq ymm2, ymm24, ymm16
vpmadd52luq ymm2, ymm25, ymm29
vpsrlq ymm31, ymm2, 52
vmovdqu64 ymm28, YMMWORD PTR [rdi+3656]
vpmadd52luq ymm28, ymm2, YMMWORD PTR [rdi+3656]
vpandq ymm0, ymm16, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm16
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3400]
vpermq ymm1, ymm17, 0xb1
vpmadd52luq ymm5, ymm24, ymm17
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3432]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm16, ymm30, ymm4
vpandq ymm0, ymm17, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm17
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3432]
vpermq ymm29, ymm18, 0xb1
vpmadd52luq ymm5, ymm24, ymm18
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3464]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm17, ymm30, ymm4
vpandq ymm0, ymm18, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm18
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3464]
vpermq ymm1, ymm19, 0xb1
vpmadd52luq ymm5, ymm24, ymm19
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3496]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm18, ymm30, ymm4
vpandq ymm0, ymm19, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm19
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3496]
vpermq ymm29, ymm20, 0xb1
vpmadd52luq ymm5, ymm24, ymm20
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3528]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm19, ymm30, ymm4
vpandq ymm0, ymm20, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm20
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3528]
vpermq ymm1, ymm21, 0xb1
vpmadd52luq ymm5, ymm24, ymm21
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3560]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm20, ymm30, ymm4
vpandq ymm0, ymm21, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm21
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3560]
vpermq ymm29, ymm22, 0xb1
vpmadd52luq ymm5, ymm24, ymm22
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3592]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm21, ymm30, ymm4
vpandq ymm0, ymm22, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm22
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3592]
vpermq ymm1, ymm23, 0xb1
vpmadd52luq ymm5, ymm24, ymm23
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3624]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm22, ymm30, ymm4
vpandq ymm0, ymm23, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm23
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3624]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpsubq ymm30, ymm30, ymm3
vpaddq ymm23, ymm30, ymm31
movabs rax, 268435456
mov QWORD PTR [rdi+3832], rax
vpbroadcastq ymm24, QWORD PTR [rdi+3832]
vpxorq ymm25, ymm25, ymm25
vpxorq ymm26, ymm26, ymm26
vpxorq ymm27, ymm27, ymm27
vpsraq ymm3, ymm24, 1
vpbroadcastq ymm0, QWORD PTR [rdi+3816]
vpsubq ymm3, ymm3, ymm0
vpermq ymm29, ymm16, 0xb1
vmovdqa64 ymm2, ymm4
vpmadd52luq ymm2, ymm24, ymm16
vpmadd52luq ymm2, ymm25, ymm29
vpsrlq ymm31, ymm2, 52
vmovdqu64 ymm28, YMMWORD PTR [rdi+3656]
vpmadd52luq ymm28, ymm2, YMMWORD PTR [rdi+3656]
vpandq ymm0, ymm16, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm16
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3400]
vpermq ymm1, ymm17, 0xb1
vpmadd52luq ymm5, ymm24, ymm17
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3432]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm16, ymm30, ymm4
vpandq ymm0, ymm17, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm17
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3432]
vpermq ymm29, ymm18, 0xb1
vpmadd52luq ymm5, ymm24, ymm18
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3464]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm17, ymm30, ymm4
vpandq ymm0, ymm18, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm18
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3464]
vpermq ymm1, ymm19, 0xb1
vpmadd52luq ymm5, ymm24, ymm19
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3496]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm18, ymm30, ymm4
vpandq ymm0, ymm19, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm19
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3496]
vpermq ymm29, ymm20, 0xb1
vpmadd52luq ymm5, ymm24, ymm20
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3528]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm19, ymm30, ymm4
vpandq ymm0, ymm20, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm20
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3528]
vpermq ymm1, ymm21, 0xb1
vpmadd52luq ymm5, ymm24, ymm21
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3560]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm20, ymm30, ymm4
vpandq ymm0, ymm21, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm21
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3560]
vpermq ymm29, ymm22, 0xb1
vpmadd52luq ymm5, ymm24, ymm22
vpmadd52luq ymm30, ymm25, ymm29
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3592]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm21, ymm30, ymm4
vpandq ymm0, ymm22, ymm26
vpandq ymm2, ymm29, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm22
vpmadd52huq ymm5, ymm25, ymm29
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3592]
vpermq ymm1, ymm23, 0xb1
vpmadd52luq ymm5, ymm24, ymm23
vpmadd52luq ymm30, ymm25, ymm1
vpmadd52luq ymm5, ymm28, YMMWORD PTR [rdi+3624]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpaddq ymm30, ymm30, ymm31
vpsraq ymm31, ymm30, 52
vpandq ymm22, ymm30, ymm4
vpandq ymm0, ymm23, ymm26
vpandq ymm2, ymm1, ymm27
vpaddq ymm0, ymm0, ymm2
vpxorq ymm30, ymm30, ymm30
vpxorq ymm5, ymm5, ymm5
vpmadd52huq ymm30, ymm24, ymm23
vpmadd52huq ymm5, ymm25, ymm1
vpmadd52huq ymm30, ymm28, YMMWORD PTR [rdi+3624]
vpaddq ymm30, ymm30, ymm5
vpsubq ymm30, ymm30, ymm0
vpsubq ymm30, ymm30, ymm3
vpaddq ymm23, ymm30, ymm31
vmovdqu64 YMMWORD PTR [rdi+3400], ymm16
vmovdqu64 YMMWORD PTR [rdi+3432], ymm17
vmovdqu64 YMMWORD PTR [rdi+3464], ymm18
vmovdqu64 YMMWORD PTR [rdi+3496], ymm19
vmovdqu64 YMMWORD PTR [rdi+3528], ymm20
vmovdqu64 YMMWORD PTR [rdi+3560], ymm21
vmovdqu64 YMMWORD PTR [rdi+3592], ymm22
vmovdqu64 YMMWORD PTR [rdi+3624], ymm23
mov rbx, QWORD PTR [rdi+3416]
mov rax, QWORD PTR [rdi+3448]
shl rax, 52
or rbx, rax
mov rbp, QWORD PTR [rdi+3448]
shr rbp, 12
mov rax, QWORD PTR [rdi+3480]
shl rax, 40
or rbp, rax
mov rsi, QWORD PTR [rdi+3480]
shr rsi, 24
mov rax, QWORD PTR [rdi+3512]
shl rax, 28
or rsi, rax
mov r8, QWORD PTR [rdi+3512]
shr r8, 36
mov rax, QWORD PTR [rdi+3544]
shl rax, 16
or r8, rax
mov r9, QWORD PTR [rdi+3544]
shr r9, 48
mov rax, QWORD PTR [rdi+3576]
shl rax, 4
or r9, rax
mov rax, QWORD PTR [rdi+3608]
shl rax, 56
or r9, rax
mov rcx, QWORD PTR [rdi+3640]
sub rcx, QWORD PTR [rdi+3816]
mov r10, QWORD PTR [rdi+3608]
shr r10, 8
mov rax, rcx
shl rax, 44
or r10, rax
mov r11, rcx
sar r11, 20
xor rbx, r15
xor rbp, r15
xor rsi, r15
xor r8, r15
xor r9, r15
xor r10, r15
xor r11, r15
and r15, 1
add rbx, r15
adc rbp, 0
adc rsi, 0
adc r8, 0
adc r9, 0
adc r10, 0
adc r11, 0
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
xor eax, eax
mov QWORD PTR [rdi+3448], rax
mov rax, QWORD PTR [rdi+880]
shl rax, 1
mov QWORD PTR [rdi+3456], rax
mov rax, QWORD PTR [rdi+888]
mov rdx, QWORD PTR [rdi+880]
shld rax, rdx, 1
mov QWORD PTR [rdi+3464], rax
mov rax, QWORD PTR [rdi+896]
mov rdx, QWORD PTR [rdi+888]
shld rax, rdx, 1
mov QWORD PTR [rdi+3472], rax
mov rax, QWORD PTR [rdi+904]
mov rdx, QWORD PTR [rdi+896]
shld rax, rdx, 1
mov QWORD PTR [rdi+3480], rax
mov rax, QWORD PTR [rdi+912]
mov rdx, QWORD PTR [rdi+904]
shld rax, rdx, 1
mov QWORD PTR [rdi+3488], rax
mov rax, QWORD PTR [rdi+920]
mov rdx, QWORD PTR [rdi+912]
shld rax, rdx, 1
mov QWORD PTR [rdi+3496], rax
xor eax, eax
mov rdx, QWORD PTR [rdi+920]
shld rax, rdx, 1
mov QWORD PTR [rdi+3504], rax
mov rax, QWORD PTR [rdi+880]
shl rax, 2
mov QWORD PTR [rdi+3512], rax
mov rax, QWORD PTR [rdi+888]
mov rdx, QWORD PTR [rdi+880]
shld rax, rdx, 2
mov QWORD PTR [rdi+3520], rax
mov rax, QWORD PTR [rdi+896]
mov rdx, QWORD PTR [rdi+888]
shld rax, rdx, 2
mov QWORD PTR [rdi+3528], rax
mov rax, QWORD PTR [rdi+904]
mov rdx, QWORD PTR [rdi+896]
shld rax, rdx, 2
mov QWORD PTR [rdi+3536], rax
mov rax, QWORD PTR [rdi+912]
mov rdx, QWORD PTR [rdi+904]
shld rax, rdx, 2
mov QWORD PTR [rdi+3544], rax
mov rax, QWORD PTR [rdi+920]
mov rdx, QWORD PTR [rdi+912]
shld rax, rdx, 2
mov QWORD PTR [rdi+3552], rax
xor eax, eax
mov rdx, QWORD PTR [rdi+920]
shld rax, rdx, 2
mov QWORD PTR [rdi+3560], rax
mov rax, QWORD PTR [rdi+880]
shl rax, 3
mov QWORD PTR [rdi+3568], rax
mov rax, QWORD PTR [rdi+888]
mov rdx, QWORD PTR [rdi+880]
shld rax, rdx, 3
mov QWORD PTR [rdi+3576], rax
mov rax, QWORD PTR [rdi+896]
mov rdx, QWORD PTR [rdi+888]
shld rax, rdx, 3
mov QWORD PTR [rdi+3584], rax
mov rax, QWORD PTR [rdi+904]
mov rdx, QWORD PTR [rdi+896]
shld rax, rdx, 3
mov QWORD PTR [rdi+3592], rax
mov rax, QWORD PTR [rdi+912]
mov rdx, QWORD PTR [rdi+904]
shld rax, rdx, 3
mov QWORD PTR [rdi+3600], rax
mov rax, QWORD PTR [rdi+920]
mov rdx, QWORD PTR [rdi+912]
shld rax, rdx, 3
mov QWORD PTR [rdi+3608], rax
xor eax, eax
mov rdx, QWORD PTR [rdi+920]
shld rax, rdx, 3
mov QWORD PTR [rdi+3616], rax
mov rax, QWORD PTR [rdi+880]
shl rax, 4
mov QWORD PTR [rdi+3624], rax
mov rax, QWORD PTR [rdi+888]
mov rdx, QWORD PTR [rdi+880]
shld rax, rdx, 4
mov QWORD PTR [rdi+3632], rax
mov rax, QWORD PTR [rdi+896]
mov rdx, QWORD PTR [rdi+888]
shld rax, rdx, 4
mov QWORD PTR [rdi+3640], rax
mov rax, QWORD PTR [rdi+904]
mov rdx, QWORD PTR [rdi+896]
shld rax, rdx, 4
mov QWORD PTR [rdi+3648], rax
mov rax, QWORD PTR [rdi+912]
mov rdx, QWORD PTR [rdi+904]
shld rax, rdx, 4
mov QWORD PTR [rdi+3656], rax
mov rax, QWORD PTR [rdi+920]
mov rdx, QWORD PTR [rdi+912]
shld rax, rdx, 4
mov QWORD PTR [rdi+3664], rax
xor eax, eax
mov rdx, QWORD PTR [rdi+920]
shld rax, rdx, 4
mov QWORD PTR [rdi+3672], rax
mov rax, QWORD PTR [rdi+880]
shl rax, 5
mov QWORD PTR [rdi+3680], rax
mov rax, QWORD PTR [rdi+888]
mov rdx, QWORD PTR [rdi+880]
shld rax, rdx, 5
mov QWORD PTR [rdi+3688], rax
mov rax, QWORD PTR [rdi+896]
mov rdx, QWORD PTR [rdi+888]
shld rax, rdx, 5
mov QWORD PTR [rdi+3696], rax
mov rax, QWORD PTR [rdi+904]
mov rdx, QWORD PTR [rdi+896]
shld rax, rdx, 5
mov QWORD PTR [rdi+3704], rax
mov rax, QWORD PTR [rdi+912]
mov rdx, QWORD PTR [rdi+904]
shld rax, rdx, 5
mov QWORD PTR [rdi+3712], rax
mov rax, QWORD PTR [rdi+920]
mov rdx, QWORD PTR [rdi+912]
shld rax, rdx, 5
mov QWORD PTR [rdi+3720], rax
xor eax, eax
mov rdx, QWORD PTR [rdi+920]
shld rax, rdx, 5
mov QWORD PTR [rdi+3728], rax
add rbx, QWORD PTR [rdi+3680]
adc rbp, QWORD PTR [rdi+3688]
adc rsi, QWORD PTR [rdi+3696]
adc r8, QWORD PTR [rdi+3704]
adc r9, QWORD PTR [rdi+3712]
adc r10, QWORD PTR [rdi+3720]
adc r11, QWORD PTR [rdi+3728]
mov r12, rbx
mov r13, rbp
mov r14, rsi
mov r15, r8
mov rax, r9
mov rcx, r10
mov rdx, r11
sub r12, QWORD PTR [rdi+3680]
sbb r13, QWORD PTR [rdi+3688]
sbb r14, QWORD PTR [rdi+3696]
sbb r15, QWORD PTR [rdi+3704]
sbb rax, QWORD PTR [rdi+3712]
sbb rcx, QWORD PTR [rdi+3720]
sbb rdx, QWORD PTR [rdi+3728]
cmovae rbx, r12
cmovae rbp, r13
cmovae rsi, r14
cmovae r8, r15
cmovae r9, rax
cmovae r10, rcx
cmovae r11, rdx
mov r12, rbx
mov r13, rbp
mov r14, rsi
mov r15, r8
mov rax, r9
mov rcx, r10
mov rdx, r11
sub r12, QWORD PTR [rdi+3624]
sbb r13, QWORD PTR [rdi+3632]
sbb r14, QWORD PTR [rdi+3640]
sbb r15, QWORD PTR [rdi+3648]
sbb rax, QWORD PTR [rdi+3656]
sbb rcx, QWORD PTR [rdi+3664]
sbb rdx, QWORD PTR [rdi+3672]
cmovae rbx, r12
cmovae rbp, r13
cmovae rsi, r14
cmovae r8, r15
cmovae r9, rax
cmovae r10, rcx
cmovae r11, rdx
mov r12, rbx
mov r13, rbp
mov r14, rsi
mov r15, r8
mov rax, r9
mov rcx, r10
mov rdx, r11
sub r12, QWORD PTR [rdi+3568]
sbb r13, QWORD PTR [rdi+3576]
sbb r14, QWORD PTR [rdi+3584]
sbb r15, QWORD PTR [rdi+3592]
sbb rax, QWORD PTR [rdi+3600]
sbb rcx, QWORD PTR [rdi+3608]
sbb rdx, QWORD PTR [rdi+3616]
cmovae rbx, r12
cmovae rbp, r13
cmovae rsi, r14
cmovae r8, r15
cmovae r9, rax
cmovae r10, rcx
cmovae r11, rdx
mov r12, rbx
mov r13, rbp
mov r14, rsi
mov r15, r8
mov rax, r9
mov rcx, r10
mov rdx, r11
sub r12, QWORD PTR [rdi+3512]
sbb r13, QWORD PTR [rdi+3520]
sbb r14, QWORD PTR [rdi+3528]
sbb r15, QWORD PTR [rdi+3536]
sbb rax, QWORD PTR [rdi+3544]
sbb rcx, QWORD PTR [rdi+3552]
sbb rdx, QWORD PTR [rdi+3560]
cmovae rbx, r12
cmovae rbp, r13
cmovae rsi, r14
cmovae r8, r15
cmovae r9, rax
cmovae r10, rcx
cmovae r11, rdx
mov r12, rbx
mov r13, rbp
mov r14, rsi
mov r15, r8
mov rax, r9
mov rcx, r10
mov rdx, r11
sub r12, QWORD PTR [rdi+3456]
sbb r13, QWORD PTR [rdi+3464]
sbb r14, QWORD PTR [rdi+3472]
sbb r15, QWORD PTR [rdi+3480]
sbb rax, QWORD PTR [rdi+3488]
sbb rcx, QWORD PTR [rdi+3496]
sbb rdx, QWORD PTR [rdi+3504]
cmovae rbx, r12
cmovae rbp, r13
cmovae rsi, r14
cmovae r8, r15
cmovae r9, rax
cmovae r10, rcx
cmovae r11, rdx
mov r12, rbx
mov r13, rbp
mov r14, rsi
mov r15, r8
mov rax, r9
mov rcx, r10
mov rdx, r11
sub r12, QWORD PTR [rdi+3400]
sbb r13, QWORD PTR [rdi+3408]
sbb r14, QWORD PTR [rdi+3416]
sbb r15, QWORD PTR [rdi+3424]
sbb rax, QWORD PTR [rdi+3432]
sbb rcx, QWORD PTR [rdi+3440]
sbb rdx, QWORD PTR [rdi+3448]
cmovae rbx, r12
cmovae rbp, r13
cmovae rsi, r14
cmovae r8, r15
cmovae r9, rax
cmovae r10, rcx
cmovae r11, rdx
mov QWORD PTR [rdi+1456], rbx
mov QWORD PTR [rdi+1464], rbp
mov QWORD PTR [rdi+1472], rsi
mov QWORD PTR [rdi+1480], r8
mov QWORD PTR [rdi+1488], r9
mov QWORD PTR [rdi+1496], r10
vzeroupper
pop r15
pop r14
pop r13
pop r12
pop rsi
pop rbp
pop rbx
ret
"#,
    )
}
