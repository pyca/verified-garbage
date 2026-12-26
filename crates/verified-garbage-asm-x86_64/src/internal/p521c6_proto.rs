//! Unproven test version (bench branch only): P-521 key exchange by the six-base comb, as printed from Lean.
#![allow(dead_code, clippy::all)]
#[repr(C, align(64))]
pub(crate) struct Al(pub [u64; 92]);
pub(crate) static VG_P521_ECDH_IFMA: Al = Al([3377699720527867, 3377699720527867, 3377699720527867, 3377699720527867, 2533274790395903, 2533274790395903, 2533274790395903, 2533274790395903, 1407374883553275, 1407374883553275, 1407374883553275, 1407374883553275, 844424930131962, 844424930131962, 844424930131962, 844424930131962, 703687441776639, 703687441776639, 703687441776639, 703687441776639, 140737488355327, 140737488355327, 140737488355327, 140737488355327, 844424930131956, 844424930131956, 844424930131956, 844424930131956, 140737488355319, 140737488355319, 140737488355319, 140737488355319, 140737488355323, 140737488355323, 140737488355323, 140737488355323, 140737488355325, 140737488355325, 140737488355325, 140737488355325, 555631604026832970, 555631604026832970, 555631604026832970, 555631604026832970, 833447406040248468, 833447406040248468, 833447406040248468, 833447406040248468, 1111263208053663966, 1111263208053663966, 1111263208053663966, 1111263208053663966, 277815802013415498, 277815802013415498, 277815802013415498, 277815802013415498, 281474976710655, 281474976710655, 281474976710655, 281474976710655, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648]);

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_ecdh_p521_ifma() {
    core::arch::naked_asm!(
        r#"mov r8, rcx
mov r9, rdx
mov rcx, rsi
add rdx, 1
call {c6_vg_p521_setup}
xor ebx, ebx
20:
movzx eax, BYTE PTR [rdi+rbx*1+2296]
mov rdx, rax
and rdx, 1
mov BYTE PTR [rdi+rbx*8+3304], dl
mov rdx, rax
shr rdx, 1
and rdx, 1
mov BYTE PTR [rdi+rbx*8+3305], dl
mov rdx, rax
shr rdx, 2
and rdx, 1
mov BYTE PTR [rdi+rbx*8+3306], dl
mov rdx, rax
shr rdx, 3
and rdx, 1
mov BYTE PTR [rdi+rbx*8+3307], dl
mov rdx, rax
shr rdx, 4
and rdx, 1
mov BYTE PTR [rdi+rbx*8+3308], dl
mov rdx, rax
shr rdx, 5
and rdx, 1
mov BYTE PTR [rdi+rbx*8+3309], dl
mov rdx, rax
shr rdx, 6
and rdx, 1
mov BYTE PTR [rdi+rbx*8+3310], dl
mov rdx, rax
shr rdx, 7
and rdx, 1
mov BYTE PTR [rdi+rbx*8+3311], dl
add rbx, 1
cmp rbx, 72
jne 20b
call {c6_vg_p521_peer}
call {c6_vg_p521_check_point_adx}
mov r8, QWORD PTR [rdi+2360]
and r8, 511
mov QWORD PTR [rdi+2360], r8
movabs rax, -4940528924288850935
mov QWORD PTR [rdi+1704], rax
movabs rax, 4302566813442262958
mov QWORD PTR [rdi+1712], rax
movabs rax, 9208736750959699408
mov QWORD PTR [rdi+1720], rax
movabs rax, 5874531763869423211
mov QWORD PTR [rdi+1728], rax
mov rax, -6
mov QWORD PTR [rdi+1736], rax
mov rax, -1
mov QWORD PTR [rdi+1744], rax
mov QWORD PTR [rdi+1752], rax
mov QWORD PTR [rdi+1760], rax
mov eax, 511
mov QWORD PTR [rdi+1768], rax
mov r8, QWORD PTR [rdi+1704]
sub r8, QWORD PTR [rdi+2296]
mov QWORD PTR [rdi+1704], r8
mov r8, QWORD PTR [rdi+1712]
sbb r8, QWORD PTR [rdi+2304]
mov QWORD PTR [rdi+1712], r8
mov r8, QWORD PTR [rdi+1720]
sbb r8, QWORD PTR [rdi+2312]
mov QWORD PTR [rdi+1720], r8
mov r8, QWORD PTR [rdi+1728]
sbb r8, QWORD PTR [rdi+2320]
mov QWORD PTR [rdi+1728], r8
mov r8, QWORD PTR [rdi+1736]
sbb r8, QWORD PTR [rdi+2328]
mov QWORD PTR [rdi+1736], r8
mov r8, QWORD PTR [rdi+1744]
sbb r8, QWORD PTR [rdi+2336]
mov QWORD PTR [rdi+1744], r8
mov r8, QWORD PTR [rdi+1752]
sbb r8, QWORD PTR [rdi+2344]
mov QWORD PTR [rdi+1752], r8
mov r8, QWORD PTR [rdi+1760]
sbb r8, QWORD PTR [rdi+2352]
mov QWORD PTR [rdi+1760], r8
mov r8, QWORD PTR [rdi+1768]
sbb r8, QWORD PTR [rdi+2360]
mov QWORD PTR [rdi+1768], r8
mov rcx, QWORD PTR [rdi+2296]
and rcx, 1
sub rcx, 1
mov rax, QWORD PTR [rdi+2296]
mov rdx, QWORD PTR [rdi+1704]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2296], rax
mov rax, QWORD PTR [rdi+2304]
mov rdx, QWORD PTR [rdi+1712]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2304], rax
mov rax, QWORD PTR [rdi+2312]
mov rdx, QWORD PTR [rdi+1720]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2312], rax
mov rax, QWORD PTR [rdi+2320]
mov rdx, QWORD PTR [rdi+1728]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2320], rax
mov rax, QWORD PTR [rdi+2328]
mov rdx, QWORD PTR [rdi+1736]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2328], rax
mov rax, QWORD PTR [rdi+2336]
mov rdx, QWORD PTR [rdi+1744]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2336], rax
mov rax, QWORD PTR [rdi+2344]
mov rdx, QWORD PTR [rdi+1752]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2344], rax
mov rax, QWORD PTR [rdi+2352]
mov rdx, QWORD PTR [rdi+1760]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2352], rax
mov rax, QWORD PTR [rdi+2360]
mov rdx, QWORD PTR [rdi+1768]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2360], rax
xor eax, eax
mov QWORD PTR [rdi+1848], rax
mov QWORD PTR [rdi+1856], rax
mov QWORD PTR [rdi+1864], rax
mov QWORD PTR [rdi+1872], rax
mov QWORD PTR [rdi+1880], rax
mov QWORD PTR [rdi+1888], rax
mov QWORD PTR [rdi+1896], rax
mov QWORD PTR [rdi+1904], rax
mov QWORD PTR [rdi+1912], rax
mov eax, 1
mov QWORD PTR [rdi+1920], rax
xor eax, eax
mov QWORD PTR [rdi+1928], rax
mov QWORD PTR [rdi+1936], rax
mov QWORD PTR [rdi+1944], rax
mov QWORD PTR [rdi+1952], rax
mov QWORD PTR [rdi+1960], rax
mov QWORD PTR [rdi+1968], rax
mov QWORD PTR [rdi+1976], rax
mov QWORD PTR [rdi+1984], rax
mov esi, 1704
mov edx, 2800
mov ecx, 1920
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 1776
mov edx, 3160
mov ecx, 1920
call {c6_vg_p521_mul_mod_p_adx}
call {c6_vg_p521_limbs_ifma}
mov rax, -1
mov QWORD PTR [rdi+4640], rax
mov rax, -16777217
mov QWORD PTR [rdi+4648], rax
mov rax, -1
mov QWORD PTR [rdi+4656], rax
mov QWORD PTR [rdi+4664], rax
mov QWORD PTR [rdi+4672], rax
mov QWORD PTR [rdi+4680], rax
mov QWORD PTR [rdi+4688], rax
mov QWORD PTR [rdi+4696], rax
mov eax, 1023
mov QWORD PTR [rdi+4704], rax
xor eax, eax
mov QWORD PTR [rdi+4712], rax
mov r8, QWORD PTR [rdi+4640]
add r8, QWORD PTR [rdi+2296]
mov QWORD PTR [rdi+4640], r8
mov r8, QWORD PTR [rdi+4648]
adc r8, QWORD PTR [rdi+2304]
mov QWORD PTR [rdi+4648], r8
mov r8, QWORD PTR [rdi+4656]
adc r8, QWORD PTR [rdi+2312]
mov QWORD PTR [rdi+4656], r8
mov r8, QWORD PTR [rdi+4664]
adc r8, QWORD PTR [rdi+2320]
mov QWORD PTR [rdi+4664], r8
mov r8, QWORD PTR [rdi+4672]
adc r8, QWORD PTR [rdi+2328]
mov QWORD PTR [rdi+4672], r8
mov r8, QWORD PTR [rdi+4680]
adc r8, QWORD PTR [rdi+2336]
mov QWORD PTR [rdi+4680], r8
mov r8, QWORD PTR [rdi+4688]
adc r8, QWORD PTR [rdi+2344]
mov QWORD PTR [rdi+4688], r8
mov r8, QWORD PTR [rdi+4696]
adc r8, QWORD PTR [rdi+2352]
mov QWORD PTR [rdi+4696], r8
mov r8, QWORD PTR [rdi+4704]
adc r8, QWORD PTR [rdi+2360]
mov QWORD PTR [rdi+4704], r8
mov r8, QWORD PTR [rdi+4712]
adc r8, 0
mov QWORD PTR [rdi+4712], r8
xor ebx, ebx
21:
lea rcx, QWORD PTR [rbx+436]
mov rdx, rcx
shr rdx, 3
mov r8, QWORD PTR [rdi+rdx*1+4640]
and rcx, 7
shr r8, cl
and r8, 1
lea rcx, QWORD PTR [rbx+1]
mov rdx, rcx
shr rdx, 3
mov r9, QWORD PTR [rdi+rdx*1+4640]
and rcx, 7
shr r9, cl
and r9, 1
xor r9, r8
lea rcx, QWORD PTR [rbx+88]
mov rdx, rcx
shr rdx, 3
mov r11, QWORD PTR [rdi+rdx*1+4640]
and rcx, 7
shr r11, cl
and r11, 1
xor r11, r8
lea r9, QWORD PTR [r9+r11*2]
lea rcx, QWORD PTR [rbx+175]
mov rdx, rcx
shr rdx, 3
mov r11, QWORD PTR [rdi+rdx*1+4640]
and rcx, 7
shr r11, cl
and r11, 1
xor r11, r8
lea rdx, QWORD PTR [r11+r11*2]
xor r9, rdx
lea r9, QWORD PTR [r9+r11*4]
lea rcx, QWORD PTR [rbx+262]
mov rdx, rcx
shr rdx, 3
mov r11, QWORD PTR [rdi+rdx*1+4640]
and rcx, 7
shr r11, cl
and r11, 1
xor r11, r8
lea r9, QWORD PTR [r9+r11*8]
lea rcx, QWORD PTR [rbx+349]
mov rdx, rcx
shr rdx, 3
mov r11, QWORD PTR [rdi+rdx*1+4640]
and rcx, 7
shr r11, cl
and r11, 1
xor r11, r8
shl r11, 4
add r9, r11
shl r8, 5
or r9, r8
mov BYTE PTR [rdi+rbx*1+4384], r9b
add rbx, 1
cmp rbx, 87
jne 21b
lea r10, [rip + {VG_P521_ECDH_IFMA}]
mov eax, 1
kmovw k2, eax
mov eax, 2
kmovw k3, eax
mov eax, 4
kmovw k4, eax
mov eax, 8
kmovw k5, eax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3680], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3688], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3696], rax
movabs rax, 187649984473770
mov QWORD PTR [rdi+3704], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3712], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3720], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3728], rax
movabs rax, 46912496118442
mov QWORD PTR [rdi+3736], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3744], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3752], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3760], rax
movabs rax, 93824992236885
mov QWORD PTR [rdi+3768], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3776], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3784], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3792], rax
movabs rax, 93824992236885
mov QWORD PTR [rdi+3800], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3808], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3816], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3824], rax
movabs rax, 46912496118442
mov QWORD PTR [rdi+3832], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3840], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3848], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3856], rax
movabs rax, 93824992236885
mov QWORD PTR [rdi+3864], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3872], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3880], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3888], rax
movabs rax, 93824992236885
mov QWORD PTR [rdi+3896], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3904], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3912], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3920], rax
movabs rax, 46912496118442
mov QWORD PTR [rdi+3928], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3936], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3944], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3952], rax
movabs rax, 93824992236885
mov QWORD PTR [rdi+3960], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3968], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3976], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3984], rax
movabs rax, 93824992236885
mov QWORD PTR [rdi+3992], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+4000], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+4008], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+4016], rax
movabs rax, 99689054251690
mov QWORD PTR [rdi+4024], rax
mov eax, 5
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
22:
vmovdqu64 ymm16, YMMWORD PTR [r11+3328]
vpxorq ymm17, ymm17, ymm17
vpermq ymm30, ymm16, 244
vpaddq ymm17 {{k6}}, ymm17, ymm30
vpsllq ymm30, ymm16, 1
vpaddq ymm17 {{k3}}, ymm17, ymm30
vmovdqu64 YMMWORD PTR [r11+7648], ymm17
add r11, 32
sub rcx, 1
jne 22b
mov eax, 3
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
23:
vmovdqu64 ymm16, YMMWORD PTR [r11+7648]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vpxorq ymm18, ymm18, ymm18
vpaddq ymm18 {{k6}}, ymm18, ymm16
vpsllq ymm30, ymm17, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpsubq ymm18 {{k2}}, ymm18, QWORD PTR [r11+7664]{{1to4}}
vpxorq ymm19, ymm19, ymm19
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm30, ymm16, 230
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k2}}, ymm19, ymm30
vpaddq ymm19 {{k3}}, ymm19, ymm16
vmovdqu64 YMMWORD PTR [r11+8000], ymm18
vmovdqu64 YMMWORD PTR [r11+8352], ymm19
add r11, 32
sub rcx, 1
jne 23b
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+8352]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_ca_cb_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 7
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
24:
vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
vpxorq ymm17, ymm17, ymm17
vpermq ymm30, ymm16, 212
vpaddq ymm17 {{k6}}, ymm17, ymm30
vpaddq ymm17 {{k3}}, ymm17, QWORD PTR [r11+7648]{{1to4}}
vpermq ymm18, ymm17, 232
vmovdqu64 YMMWORD PTR [r11+8704], ymm17
vmovdqu64 YMMWORD PTR [r11+9056], ymm18
add r11, 32
sub rcx, 1
jne 24b
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+9056]
lea rdx, QWORD PTR [rdi+8704]
call {c6_vg_p521_mul_ifma}
mov eax, 3
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
25:
vmovdqu64 ymm16, YMMWORD PTR [r11+8704]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vpxorq ymm18, ymm18, ymm18
vpermq ymm30, ymm16, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpsllq ymm30, ymm17, 1
vpaddq ymm18 {{k2}}, ymm18, ymm30
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [r11+8000]{{1to4}}
vpsubq ymm18 {{k2}}, ymm18, ymm16
vpermq ymm19, ymm18, 160
vmovdqu64 YMMWORD PTR [r11+9408], ymm18
vmovdqu64 YMMWORD PTR [r11+9760], ymm19
add r11, 32
sub rcx, 1
jne 25b
lea r8, QWORD PTR [rdi+9408]
lea r9, QWORD PTR [rdi+9760]
lea rdx, QWORD PTR [rdi+9408]
call {c6_vg_p521_mul_ca_cb_ifma}
mov eax, 12
kmovw k6, eax
mov eax, 14
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
26:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+7648]
vmovdqu64 ymm18, YMMWORD PTR [r11+8704]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k3}}, ymm20, ymm17
vpermq ymm30, ymm16, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpermq ymm30, ymm19, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm18, 229
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k2}}, ymm21, ymm30
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpermq ymm30, ymm16, 84
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpermq ymm30, ymm18, 168
vpsubq ymm21, ymm21, ymm30
vmovdqu64 YMMWORD PTR [r11+10112], ymm20
vmovdqu64 YMMWORD PTR [r11+10464], ymm21
add r11, 32
sub rcx, 1
jne 26b
lea r8, QWORD PTR [rdi+10112]
lea r9, QWORD PTR [rdi+10464]
lea rdx, QWORD PTR [rdi+10112]
call {c6_vg_p521_mul_ca_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
27:
vmovdqu64 ymm16, YMMWORD PTR [r11+10112]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vmovdqa64 ymm18, ymm16
vpermq ymm30, ymm17, 36
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k5}}, ymm18, ymm30
vpsubq ymm18 {{k5}}, ymm18, QWORD PTR [r11+10128]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+10816], ymm18
add r11, 32
sub rcx, 1
jne 27b
lea r8, QWORD PTR [rdi+10816]
lea rdx, QWORD PTR [rdi+4032]
call {c6_vg_p521_carry_ifma}
movabs rax, 844424930131965
mov QWORD PTR [rdi+7648], rax
xor eax, eax
mov QWORD PTR [rdi+7656], rax
movabs rax, 562949953421310
mov QWORD PTR [rdi+7664], rax
xor eax, eax
mov QWORD PTR [rdi+7672], rax
movabs rax, 422212465065981
mov QWORD PTR [rdi+7680], rax
xor eax, eax
mov QWORD PTR [rdi+7688], rax
movabs rax, 281474976710654
mov QWORD PTR [rdi+7696], rax
xor eax, eax
mov QWORD PTR [rdi+7704], rax
movabs rax, 844424930131965
mov QWORD PTR [rdi+7712], rax
xor eax, eax
mov QWORD PTR [rdi+7720], rax
movabs rax, 562949953421310
mov QWORD PTR [rdi+7728], rax
xor eax, eax
mov QWORD PTR [rdi+7736], rax
movabs rax, 422212465065981
mov QWORD PTR [rdi+7744], rax
xor eax, eax
mov QWORD PTR [rdi+7752], rax
movabs rax, 281474976710654
mov QWORD PTR [rdi+7760], rax
xor eax, eax
mov QWORD PTR [rdi+7768], rax
movabs rax, 422212465065981
mov QWORD PTR [rdi+7776], rax
xor eax, eax
mov QWORD PTR [rdi+7784], rax
movabs rax, 281474976710654
mov QWORD PTR [rdi+7792], rax
xor eax, eax
mov QWORD PTR [rdi+7800], rax
movabs rax, 844424930131965
mov QWORD PTR [rdi+7808], rax
xor eax, eax
mov QWORD PTR [rdi+7816], rax
movabs rax, 562949953421310
mov QWORD PTR [rdi+7824], rax
xor eax, eax
mov QWORD PTR [rdi+7832], rax
movabs rax, 422212465065981
mov QWORD PTR [rdi+7840], rax
xor eax, eax
mov QWORD PTR [rdi+7848], rax
movabs rax, 281474976710654
mov QWORD PTR [rdi+7856], rax
xor eax, eax
mov QWORD PTR [rdi+7864], rax
movabs rax, 422212465065981
mov QWORD PTR [rdi+7872], rax
xor eax, eax
mov QWORD PTR [rdi+7880], rax
movabs rax, 281474976710654
mov QWORD PTR [rdi+7888], rax
xor eax, eax
mov QWORD PTR [rdi+7896], rax
movabs rax, 844424930131965
mov QWORD PTR [rdi+7904], rax
xor eax, eax
mov QWORD PTR [rdi+7912], rax
movabs rax, 562949953421310
mov QWORD PTR [rdi+7920], rax
xor eax, eax
mov QWORD PTR [rdi+7928], rax
movabs rax, 422212465065981
mov QWORD PTR [rdi+7936], rax
xor eax, eax
mov QWORD PTR [rdi+7944], rax
movabs rax, 281474976710654
mov QWORD PTR [rdi+7952], rax
xor eax, eax
mov QWORD PTR [rdi+7960], rax
movabs rax, 422212465065981
mov QWORD PTR [rdi+7968], rax
xor eax, eax
mov QWORD PTR [rdi+7976], rax
movabs rax, 281474976710654
mov QWORD PTR [rdi+7984], rax
xor eax, eax
mov QWORD PTR [rdi+7992], rax
lea r11, QWORD PTR [rdi]
mov ecx, 11
28:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vmovdqu64 YMMWORD PTR [r11+5536], ymm16
add r11, 32
sub rcx, 1
jne 28b
call {c6_vg_p521_plane_dbl_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
29:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vmovdqu64 YMMWORD PTR [r11+5888], ymm16
add r11, 32
sub rcx, 1
jne 29b
mov ebx, 86
210:
call {c6_vg_p521_plane_dbl_ifma}
sub rbx, 1
test rbx, rbx
jne 210b
lea r11, QWORD PTR [rdi]
mov ecx, 11
211:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vmovdqu64 YMMWORD PTR [r11+6240], ymm16
add r11, 32
sub rcx, 1
jne 211b
mov ebx, 87
212:
call {c6_vg_p521_plane_dbl_ifma}
sub rbx, 1
test rbx, rbx
jne 212b
lea r11, QWORD PTR [rdi]
mov ecx, 11
213:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vmovdqu64 YMMWORD PTR [r11+6592], ymm16
add r11, 32
sub rcx, 1
jne 213b
mov ebx, 87
214:
call {c6_vg_p521_plane_dbl_ifma}
sub rbx, 1
test rbx, rbx
jne 214b
lea r11, QWORD PTR [rdi]
mov ecx, 11
215:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vmovdqu64 YMMWORD PTR [r11+6944], ymm16
add r11, 32
sub rcx, 1
jne 215b
mov ebx, 87
216:
call {c6_vg_p521_plane_dbl_ifma}
sub rbx, 1
test rbx, rbx
jne 216b
lea r11, QWORD PTR [rdi]
mov ecx, 11
217:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vmovdqu64 YMMWORD PTR [r11+7296], ymm16
add r11, 32
sub rcx, 1
jne 217b
mov ebx, 87
218:
call {c6_vg_p521_plane_dbl_ifma}
sub rbx, 1
test rbx, rbx
jne 218b
lea r11, QWORD PTR [rdi]
mov ecx, 11
219:
vmovdqu64 ymm16, YMMWORD PTR [r11+5536]
vmovdqu64 ymm17, YMMWORD PTR [r11+6240]
vmovdqu64 ymm18, YMMWORD PTR [r11+6592]
vmovdqu64 ymm19, YMMWORD PTR [r11+6944]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpaddq ymm20 {{k3}}, ymm20, QWORD PTR [r11+6240]{{1to4}}
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [r11+6592]{{1to4}}
vpaddq ymm20 {{k5}}, ymm20, QWORD PTR [r11+6944]{{1to4}}
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [r11+5544]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, ymm17
vpaddq ymm21 {{k4}}, ymm21, QWORD PTR [r11+6600]{{1to4}}
vpaddq ymm21 {{k5}}, ymm21, QWORD PTR [r11+6952]{{1to4}}
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [r11+5552]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [r11+6256]{{1to4}}
vpaddq ymm22 {{k4}}, ymm22, ymm18
vpaddq ymm22 {{k5}}, ymm22, QWORD PTR [r11+6960]{{1to4}}
vpxorq ymm23, ymm23, ymm23
vpaddq ymm23 {{k2}}, ymm23, QWORD PTR [r11+5560]{{1to4}}
vpaddq ymm23 {{k3}}, ymm23, QWORD PTR [r11+6264]{{1to4}}
vpaddq ymm23 {{k4}}, ymm23, QWORD PTR [r11+6616]{{1to4}}
vpaddq ymm23 {{k5}}, ymm23, ymm19
vmovdqu64 YMMWORD PTR [r11+11168], ymm20
vmovdqu64 YMMWORD PTR [r11+11520], ymm21
vmovdqu64 YMMWORD PTR [r11+11872], ymm22
vmovdqu64 YMMWORD PTR [r11+12224], ymm23
add r11, 32
sub rcx, 1
jne 219b
lea r11, QWORD PTR [rdi]
mov ecx, 11
220:
vmovdqu64 ymm16, YMMWORD PTR [r11+12224]
vmovdqu64 ymm17, YMMWORD PTR [r11+11872]
vpaddq ymm18, ymm16, ymm17
vmovdqu64 YMMWORD PTR [r11+12576], ymm18
add r11, 32
sub rcx, 1
jne 220b
lea r8, QWORD PTR [rdi+11872]
lea r9, QWORD PTR [rdi+12224]
lea rdx, QWORD PTR [rdi+12224]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+12576]
lea r9, QWORD PTR [rdi+12576]
lea rdx, QWORD PTR [rdi+12928]
call {c6_vg_p521_mul_ca_ifma}
lea r8, QWORD PTR [rdi+11168]
lea r9, QWORD PTR [rdi+11872]
lea rdx, QWORD PTR [rdi+11872]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+11520]
lea r9, QWORD PTR [rdi+11520]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+11520]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+11168]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+12224]
lea r9, QWORD PTR [rdi+11168]
lea rdx, QWORD PTR [rdi+12224]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
221:
vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
vmovdqu64 ymm17, YMMWORD PTR [r11+11872]
vmovdqa64 ymm18, ymm16
vpsllq ymm30, ymm17, 2
vpaddq ymm18, ymm18, ymm30
vmovdqu64 YMMWORD PTR [r11+13632], ymm18
add r11, 32
sub rcx, 1
jne 221b
lea r8, QWORD PTR [rdi+13632]
lea r9, QWORD PTR [rdi+13632]
lea rdx, QWORD PTR [rdi+13984]
call {c6_vg_p521_mul_ca_cb_ifma}
lea r8, QWORD PTR [rdi+12224]
lea r9, QWORD PTR [rdi+12576]
lea rdx, QWORD PTR [rdi+12576]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
222:
vmovdqu64 ymm16, YMMWORD PTR [r11+13984]
vmovdqu64 ymm17, YMMWORD PTR [r11+12576]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 85
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+14336], ymm19
add r11, 32
sub rcx, 1
jne 222b
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+13280]
lea rdx, QWORD PTR [rdi+14688]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+14688]
lea r9, QWORD PTR [rdi+13280]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ifma}
mov eax, 12
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
223:
vmovdqu64 ymm16, YMMWORD PTR [r11+7296]
vmovdqu64 ymm17, YMMWORD PTR [r11+4032]
vmovdqu64 ymm18, YMMWORD PTR [r11+5888]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, ymm16
vpaddq ymm19 {{k3}}, ymm19, QWORD PTR [r11+4032]{{1to4}}
vpaddq ymm19 {{k6}}, ymm19, QWORD PTR [r11+5888]{{1to4}}
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, QWORD PTR [r11+7304]{{1to4}}
vpaddq ymm20 {{k3}}, ymm20, ymm17
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [r11+5896]{{1to4}}
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [r11+7312]{{1to4}}
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [r11+4048]{{1to4}}
vpaddq ymm21 {{k6}}, ymm21, QWORD PTR [r11+5904]{{1to4}}
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k2}}, ymm22, QWORD PTR [r11+7320]{{1to4}}
vpaddq ymm22 {{k3}}, ymm22, QWORD PTR [r11+4056]{{1to4}}
vpaddq ymm22 {{k6}}, ymm22, QWORD PTR [r11+5912]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+15040], ymm19
vmovdqu64 YMMWORD PTR [r11+15392], ymm20
vmovdqu64 YMMWORD PTR [r11+15744], ymm21
vmovdqu64 YMMWORD PTR [r11+8352], ymm22
add r11, 32
sub rcx, 1
jne 223b
lea r11, QWORD PTR [rdi]
mov ecx, 11
224:
vmovdqu64 ymm16, YMMWORD PTR [r11+8352]
vmovdqu64 ymm17, YMMWORD PTR [r11+15744]
vpaddq ymm18, ymm16, ymm17
vmovdqu64 YMMWORD PTR [r11+9056], ymm18
add r11, 32
sub rcx, 1
jne 224b
lea r8, QWORD PTR [rdi+15744]
lea r9, QWORD PTR [rdi+8352]
lea rdx, QWORD PTR [rdi+8352]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+9056]
lea r9, QWORD PTR [rdi+9056]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_ca_ifma}
lea r8, QWORD PTR [rdi+15040]
lea r9, QWORD PTR [rdi+15744]
lea rdx, QWORD PTR [rdi+15744]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+15392]
lea r9, QWORD PTR [rdi+15392]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+9760]
lea r9, QWORD PTR [rdi+15392]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+9760]
lea r9, QWORD PTR [rdi+15040]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+8352]
lea r9, QWORD PTR [rdi+15040]
lea rdx, QWORD PTR [rdi+8352]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
225:
vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
vmovdqu64 ymm17, YMMWORD PTR [r11+15744]
vmovdqa64 ymm18, ymm16
vpsllq ymm30, ymm17, 2
vpaddq ymm18, ymm18, ymm30
vmovdqu64 YMMWORD PTR [r11+7648], ymm18
add r11, 32
sub rcx, 1
jne 225b
lea r8, QWORD PTR [rdi+7648]
lea r9, QWORD PTR [rdi+7648]
lea rdx, QWORD PTR [rdi+8704]
call {c6_vg_p521_mul_ca_cb_ifma}
lea r8, QWORD PTR [rdi+8352]
lea r9, QWORD PTR [rdi+9056]
lea rdx, QWORD PTR [rdi+9056]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
226:
vmovdqu64 ymm16, YMMWORD PTR [r11+8704]
vmovdqu64 ymm17, YMMWORD PTR [r11+9056]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 85
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+9408], ymm19
add r11, 32
sub rcx, 1
jne 226b
lea r8, QWORD PTR [rdi+9760]
lea r9, QWORD PTR [rdi+9760]
lea rdx, QWORD PTR [rdi+10464]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+10464]
lea r9, QWORD PTR [rdi+9760]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+14336]
lea r9, QWORD PTR [rdi+9408]
lea rdx, QWORD PTR [rdi+10112]
call {c6_vg_p521_mul_ca_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
227:
vmovdqu64 ymm16, YMMWORD PTR [r11+10112]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+10816], ymm17
add r11, 32
sub rcx, 1
jne 227b
lea r8, QWORD PTR [rdi+10112]
lea r9, QWORD PTR [rdi+10816]
lea rdx, QWORD PTR [rdi+5536]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
228:
vmovdqu64 ymm16, YMMWORD PTR [r11+5536]
vpermq ymm17, ymm16, 78
vmovdqu64 YMMWORD PTR [r11+6240], ymm17
add r11, 32
sub rcx, 1
jne 228b
lea r8, QWORD PTR [rdi+10816]
lea r9, QWORD PTR [rdi+6240]
lea rdx, QWORD PTR [rdi+10816]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+10112]
lea r9, QWORD PTR [rdi+10816]
lea rdx, QWORD PTR [rdi+10112]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+10816]
lea r9, QWORD PTR [rdi+9408]
lea rdx, QWORD PTR [rdi+9408]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+10816]
lea r9, QWORD PTR [rdi+14336]
lea rdx, QWORD PTR [rdi+10816]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+9408]
lea r9, QWORD PTR [rdi+9408]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+9408]
lea rdx, QWORD PTR [rdi+9408]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+14688]
lea r9, QWORD PTR [rdi+6592]
lea rdx, QWORD PTR [rdi+14688]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+14688]
lea r9, QWORD PTR [rdi+13632]
lea rdx, QWORD PTR [rdi+14688]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
229:
vmovdqu64 ymm16, YMMWORD PTR [r11+14688]
vpxorq ymm17, ymm17, ymm17
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm17, ymm17, ymm30
vmovdqu64 YMMWORD PTR [r11+6944], ymm17
add r11, 32
sub rcx, 1
jne 229b
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+9408]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+12224]
lea r9, QWORD PTR [rdi+13280]
lea rdx, QWORD PTR [rdi+12224]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
230:
vmovdqu64 ymm16, YMMWORD PTR [r11+12224]
vpxorq ymm17, ymm17, ymm17
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm17, ymm17, ymm30
vmovdqu64 YMMWORD PTR [r11+11520], ymm17
add r11, 32
sub rcx, 1
jne 230b
lea r8, QWORD PTR [rdi+10816]
lea r9, QWORD PTR [rdi+10816]
lea rdx, QWORD PTR [rdi+11168]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+11168]
lea r9, QWORD PTR [rdi+10816]
lea rdx, QWORD PTR [rdi+10816]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+10464]
lea r9, QWORD PTR [rdi+11168]
lea rdx, QWORD PTR [rdi+10464]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+10464]
lea r9, QWORD PTR [rdi+7648]
lea rdx, QWORD PTR [rdi+10464]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
231:
vmovdqu64 ymm16, YMMWORD PTR [r11+10464]
vpxorq ymm17, ymm17, ymm17
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm17, ymm17, ymm30
vmovdqu64 YMMWORD PTR [r11+11872], ymm17
add r11, 32
sub rcx, 1
jne 231b
lea r8, QWORD PTR [rdi+9760]
lea r9, QWORD PTR [rdi+10816]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+8352]
lea r9, QWORD PTR [rdi+9760]
lea rdx, QWORD PTR [rdi+8352]
call {c6_vg_p521_mul_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 10
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
232:
vmovdqu64 ymm16, YMMWORD PTR [r11+8352]
vmovdqu64 ymm17, YMMWORD PTR [r11+11872]
vmovdqu64 ymm18, YMMWORD PTR [r11+6944]
vpxorq ymm19, ymm19, ymm19
vmovdqa64 ymm30, ymm16
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm19, ymm19, ymm30
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [r11+11880]{{1to4}}
vpaddq ymm20 {{k7}}, ymm20, QWORD PTR [r11+6960]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+12928], ymm19
vmovdqu64 YMMWORD PTR [r11+12576], ymm20
add r11, 32
sub rcx, 1
jne 232b
mov eax, 5
kmovw k6, eax
mov eax, 10
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
233:
vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
vmovdqu64 ymm17, YMMWORD PTR [r11+11520]
vmovdqu64 ymm18, YMMWORD PTR [r11+11872]
vmovdqu64 ymm19, YMMWORD PTR [r11+6944]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [r11+12936]{{1to4}}
vpaddq ymm20 {{k7}}, ymm20, QWORD PTR [r11+11536]{{1to4}}
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k6}}, ymm21, QWORD PTR [r11+11872]{{1to4}}
vpaddq ymm21 {{k7}}, ymm21, QWORD PTR [r11+6952]{{1to4}}
vpxorq ymm22, ymm22, ymm22
vpaddq ymm22 {{k6}}, ymm22, QWORD PTR [r11+12928]{{1to4}}
vpaddq ymm22 {{k7}}, ymm22, QWORD PTR [r11+11528]{{1to4}}
vpxorq ymm23, ymm23, ymm23
vpaddq ymm23 {{k2}}, ymm23, QWORD PTR [r11+6968]{{1to4}}
vpaddq ymm23 {{k3}}, ymm23, QWORD PTR [r11+6944]{{1to4}}
vpaddq ymm23 {{k4}}, ymm23, QWORD PTR [r11+11888]{{1to4}}
vpaddq ymm23 {{k5}}, ymm23, QWORD PTR [r11+11888]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+13984], ymm20
vmovdqu64 YMMWORD PTR [r11+4032], ymm21
vmovdqu64 YMMWORD PTR [r11+5888], ymm22
vmovdqu64 YMMWORD PTR [r11+7296], ymm23
add r11, 32
sub rcx, 1
jne 233b
mov eax, 3
kmovw k6, eax
mov eax, 12
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
234:
vmovdqu64 ymm16, YMMWORD PTR [r11+11520]
vmovdqu64 ymm17, YMMWORD PTR [r11+12928]
vmovdqu64 ymm18, YMMWORD PTR [r11+4032]
vmovdqu64 ymm19, YMMWORD PTR [r11+12576]
vmovdqu64 ymm20, YMMWORD PTR [r11+3680]
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 227
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpaddq ymm21 {{k7}}, ymm21, QWORD PTR [r11+12944]{{1to4}}
vmovdqa64 ymm22, ymm18
vpermq ymm30, ymm20, 0
vpsllq ymm30, ymm30, 2
vpaddq ymm22, ymm22, ymm30
vpsubq ymm22, ymm22, ymm19
vmovdqu64 YMMWORD PTR [r11+15392], ymm21
vmovdqu64 YMMWORD PTR [r11+15040], ymm22
add r11, 32
sub rcx, 1
jne 234b
lea r11, QWORD PTR [rdi]
mov ecx, 11
235:
vmovdqu64 ymm16, YMMWORD PTR [r11+15040]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+15744], ymm17
add r11, 32
sub rcx, 1
jne 235b
lea r8, QWORD PTR [rdi+15040]
lea r9, QWORD PTR [rdi+15744]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_ca_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
236:
vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
vpermq ymm17, ymm16, 78
vmovdqu64 YMMWORD PTR [r11+9056], ymm17
add r11, 32
sub rcx, 1
jne 236b
lea r8, QWORD PTR [rdi+9056]
lea r9, QWORD PTR [rdi+15744]
lea rdx, QWORD PTR [rdi+9056]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+9056]
lea r9, QWORD PTR [rdi+15040]
lea rdx, QWORD PTR [rdi+15040]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+15040]
lea r9, QWORD PTR [rdi+15040]
lea rdx, QWORD PTR [rdi+8704]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+15040]
lea rdx, QWORD PTR [rdi+5536]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+12576]
lea rdx, QWORD PTR [rdi+12576]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+4032]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+5536]
lea r9, QWORD PTR [rdi+13984]
lea rdx, QWORD PTR [rdi+6240]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
237:
vmovdqu64 ymm16, YMMWORD PTR [r11+5888]
vmovdqu64 ymm17, YMMWORD PTR [r11+13984]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 85
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 170
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [r11+14336], ymm19
add r11, 32
sub rcx, 1
jne 237b
lea r8, QWORD PTR [rdi+9056]
lea r9, QWORD PTR [rdi+14336]
lea rdx, QWORD PTR [rdi+14336]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+14336]
lea r9, QWORD PTR [rdi+14336]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
238:
vmovdqu64 ymm16, YMMWORD PTR [r11+6592]
vmovdqu64 ymm17, YMMWORD PTR [r11+12576]
vmovdqu64 ymm18, YMMWORD PTR [r11+4032]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm17
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpsllq ymm30, ymm17, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+13632], ymm20
vmovdqu64 YMMWORD PTR [r11+14688], ymm21
add r11, 32
sub rcx, 1
jne 238b
lea r8, QWORD PTR [rdi+14336]
lea r9, QWORD PTR [rdi+14688]
lea rdx, QWORD PTR [rdi+14336]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
239:
vmovdqu64 ymm16, YMMWORD PTR [r11+14336]
vmovdqu64 ymm17, YMMWORD PTR [r11+6240]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqu64 ymm19, YMMWORD PTR [r11+5888]
vmovdqu64 ymm20, YMMWORD PTR [r11+13984]
vmovdqa64 ymm21, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm17
vpermq ymm22, ymm18, 0
vpermq ymm30, ymm18, 85
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm22, ymm22, ymm30
vpermq ymm30, ymm18, 170
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm22, ymm22, ymm30
vpsubq ymm22, ymm22, ymm19
vpsubq ymm22, ymm22, ymm20
vmovdqu64 YMMWORD PTR [r11+9408], ymm21
vmovdqu64 YMMWORD PTR [r11+13280], ymm22
add r11, 32
sub rcx, 1
jne 239b
lea r8, QWORD PTR [rdi+9056]
lea r9, QWORD PTR [rdi+13280]
lea rdx, QWORD PTR [rdi+9056]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+9056]
lea r9, QWORD PTR [rdi+9056]
lea rdx, QWORD PTR [rdi+12224]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
240:
vmovdqu64 ymm16, YMMWORD PTR [r11+12224]
vmovdqu64 ymm17, YMMWORD PTR [r11+12576]
vmovdqu64 ymm18, YMMWORD PTR [r11+4032]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm17
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpsllq ymm30, ymm17, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+11168], ymm20
vmovdqu64 YMMWORD PTR [r11+7648], ymm21
add r11, 32
sub rcx, 1
jne 240b
lea r8, QWORD PTR [rdi+9056]
lea r9, QWORD PTR [rdi+7648]
lea rdx, QWORD PTR [rdi+9056]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
241:
vmovdqu64 ymm16, YMMWORD PTR [r11+9056]
vmovdqu64 ymm17, YMMWORD PTR [r11+6240]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [r11+10464], ymm19
add r11, 32
sub rcx, 1
jne 241b
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+7296]
lea rdx, QWORD PTR [rdi+8704]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+5536]
lea r9, QWORD PTR [rdi+15392]
lea rdx, QWORD PTR [rdi+5536]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+10112]
lea r9, QWORD PTR [rdi+15040]
lea rdx, QWORD PTR [rdi+10112]
call {c6_vg_p521_mul_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 10
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
242:
vmovdqu64 ymm16, YMMWORD PTR [r11+13632]
vmovdqu64 ymm17, YMMWORD PTR [r11+11168]
vmovdqu64 ymm18, YMMWORD PTR [r11+9408]
vmovdqu64 ymm19, YMMWORD PTR [r11+10464]
vmovdqu64 ymm20, YMMWORD PTR [r11+8704]
vmovdqu64 ymm21, YMMWORD PTR [r11+5536]
vpxorq ymm22, ymm22, ymm22
vpermq ymm30, ymm16, 212
vpaddq ymm22 {{k6}}, ymm22, ymm30
vpermq ymm30, ymm17, 96
vpaddq ymm22 {{k7}}, ymm22, ymm30
vpxorq ymm23, ymm23, ymm23
vpermq ymm30, ymm18, 212
vpaddq ymm23 {{k6}}, ymm23, ymm30
vpermq ymm30, ymm19, 96
vpaddq ymm23 {{k7}}, ymm23, ymm30
vpermq ymm24, ymm20, 80
vpermq ymm25, ymm21, 80
vmovdqu64 YMMWORD PTR [r11+10816], ymm22
vmovdqu64 YMMWORD PTR [r11+9760], ymm23
vmovdqu64 YMMWORD PTR [r11+8352], ymm24
vmovdqu64 YMMWORD PTR [r11+6944], ymm25
add r11, 32
sub rcx, 1
jne 242b
lea r11, QWORD PTR [rdi]
mov ecx, 11
243:
vmovdqu64 ymm16, YMMWORD PTR [r11+8704]
vmovdqu64 ymm17, YMMWORD PTR [r11+5536]
vmovdqu64 ymm18, YMMWORD PTR [r11+8352]
vmovdqu64 ymm19, YMMWORD PTR [r11+10816]
vmovdqu64 ymm20, YMMWORD PTR [r11+3680]
vpermq ymm21, ymm16, 170
vpermq ymm22, ymm17, 170
vmovdqa64 ymm23, ymm18
vpermq ymm30, ymm20, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm23, ymm23, ymm30
vpsubq ymm23, ymm23, ymm19
vmovdqu64 YMMWORD PTR [r11+11872], ymm21
vmovdqu64 YMMWORD PTR [r11+11520], ymm22
vmovdqu64 YMMWORD PTR [r11+12928], ymm23
add r11, 32
sub rcx, 1
jne 243b
lea r11, QWORD PTR [rdi]
mov ecx, 11
244:
vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+8000], ymm17
add r11, 32
sub rcx, 1
jne 244b
lea r8, QWORD PTR [rdi+12928]
lea r9, QWORD PTR [rdi+8000]
lea rdx, QWORD PTR [rdi+15744]
call {c6_vg_p521_mul_ca_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
245:
vmovdqu64 ymm16, YMMWORD PTR [r11+15744]
vpermq ymm17, ymm16, 78
vmovdqu64 YMMWORD PTR [r11+6592], ymm17
add r11, 32
sub rcx, 1
jne 245b
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+8000]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+12928]
lea rdx, QWORD PTR [rdi+12928]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+12928]
lea r9, QWORD PTR [rdi+12928]
lea rdx, QWORD PTR [rdi+14688]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+14688]
lea r9, QWORD PTR [rdi+12928]
lea rdx, QWORD PTR [rdi+14336]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+14688]
lea r9, QWORD PTR [rdi+10816]
lea rdx, QWORD PTR [rdi+10816]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+14688]
lea r9, QWORD PTR [rdi+8352]
lea rdx, QWORD PTR [rdi+8352]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+14336]
lea r9, QWORD PTR [rdi+9760]
lea rdx, QWORD PTR [rdi+13984]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
246:
vmovdqu64 ymm16, YMMWORD PTR [r11+6944]
vmovdqu64 ymm17, YMMWORD PTR [r11+9760]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 2
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [r11+5888], ymm19
add r11, 32
sub rcx, 1
jne 246b
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+5888]
lea rdx, QWORD PTR [rdi+5888]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+5888]
lea r9, QWORD PTR [rdi+5888]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
247:
vmovdqu64 ymm16, YMMWORD PTR [r11+13280]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+8352]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm17
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpsllq ymm30, ymm17, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+12576], ymm20
vmovdqu64 YMMWORD PTR [r11+4032], ymm21
add r11, 32
sub rcx, 1
jne 247b
lea r8, QWORD PTR [rdi+5888]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+5888]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
248:
vmovdqu64 ymm16, YMMWORD PTR [r11+5888]
vmovdqu64 ymm17, YMMWORD PTR [r11+13984]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqu64 ymm19, YMMWORD PTR [r11+6944]
vmovdqu64 ymm20, YMMWORD PTR [r11+9760]
vmovdqa64 ymm21, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm17
vpxorq ymm22, ymm22, ymm22
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm22, ymm22, ymm30
vpsubq ymm22, ymm22, ymm19
vpsubq ymm22, ymm22, ymm20
vmovdqu64 YMMWORD PTR [r11+12224], ymm21
vmovdqu64 YMMWORD PTR [r11+7648], ymm22
add r11, 32
sub rcx, 1
jne 248b
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+7648]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+6592]
lea rdx, QWORD PTR [rdi+9056]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
249:
vmovdqu64 ymm16, YMMWORD PTR [r11+9056]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+8352]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm17
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpsllq ymm30, ymm17, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+6240], ymm20
vmovdqu64 YMMWORD PTR [r11+7296], ymm21
add r11, 32
sub rcx, 1
jne 249b
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+7296]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
250:
vmovdqu64 ymm16, YMMWORD PTR [r11+6592]
vmovdqu64 ymm17, YMMWORD PTR [r11+13984]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm17
vmovdqu64 YMMWORD PTR [r11+15392], ymm19
add r11, 32
sub rcx, 1
jne 250b
lea r8, QWORD PTR [rdi+11872]
lea r9, QWORD PTR [rdi+14688]
lea rdx, QWORD PTR [rdi+11872]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+11520]
lea r9, QWORD PTR [rdi+14336]
lea rdx, QWORD PTR [rdi+11520]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+10112]
lea r9, QWORD PTR [rdi+12928]
lea rdx, QWORD PTR [rdi+10112]
call {c6_vg_p521_mul_ifma}
mov eax, 5
kmovw k6, eax
mov eax, 10
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
251:
vmovdqu64 ymm16, YMMWORD PTR [r11+12576]
vmovdqu64 ymm17, YMMWORD PTR [r11+6240]
vmovdqu64 ymm18, YMMWORD PTR [r11+12224]
vmovdqu64 ymm19, YMMWORD PTR [r11+15392]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 212
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpermq ymm30, ymm17, 96
vpaddq ymm20 {{k7}}, ymm20, ymm30
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm18, 212
vpaddq ymm21 {{k6}}, ymm21, ymm30
vpermq ymm30, ymm19, 96
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpxorq ymm22, ymm22, ymm22
vpermq ymm30, ymm16, 246
vpaddq ymm22 {{k6}}, ymm22, ymm30
vpermq ymm30, ymm17, 232
vpaddq ymm22 {{k7}}, ymm22, ymm30
vpxorq ymm23, ymm23, ymm23
vpermq ymm30, ymm18, 246
vpaddq ymm23 {{k6}}, ymm23, ymm30
vpermq ymm30, ymm19, 232
vpaddq ymm23 {{k7}}, ymm23, ymm30
vmovdqu64 YMMWORD PTR [r11+15040], ymm20
vmovdqu64 YMMWORD PTR [r11+13632], ymm21
vmovdqu64 YMMWORD PTR [r11+11168], ymm22
vmovdqu64 YMMWORD PTR [r11+9408], ymm23
add r11, 32
sub rcx, 1
jne 251b
lea r11, QWORD PTR [rdi]
mov ecx, 11
252:
vmovdqu64 ymm16, YMMWORD PTR [r11+11168]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 2
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 0
vpsubq ymm19, ymm19, ymm30
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 2
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 85
vpsubq ymm20, ymm20, ymm30
vmovdqa64 ymm21, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 2
vpaddq ymm21, ymm21, ymm30
vpermq ymm30, ymm17, 170
vpsubq ymm21, ymm21, ymm30
vmovdqa64 ymm22, ymm16
vpermq ymm30, ymm18, 0
vpsllq ymm30, ymm30, 2
vpaddq ymm22, ymm22, ymm30
vpermq ymm30, ymm17, 255
vpsubq ymm22, ymm22, ymm30
vmovdqu64 YMMWORD PTR [r11+10464], ymm19
vmovdqu64 YMMWORD PTR [r11+8704], ymm20
vmovdqu64 YMMWORD PTR [r11+5536], ymm21
vmovdqu64 YMMWORD PTR [r11+15744], ymm22
add r11, 32
sub rcx, 1
jne 252b
lea r8, QWORD PTR [rdi+10464]
lea r9, QWORD PTR [rdi+8704]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_ca_cb_ifma}
lea r8, QWORD PTR [rdi+5536]
lea r9, QWORD PTR [rdi+15744]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ca_cb_ifma}
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+13280]
lea rdx, QWORD PTR [rdi+4032]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
253:
vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
vpermq ymm17, ymm16, 177
vmovdqu64 YMMWORD PTR [r11+5888], ymm17
add r11, 32
sub rcx, 1
jne 253b
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+5888]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
254:
vmovdqu64 ymm16, YMMWORD PTR [r11+9760]
vpermq ymm17, ymm16, 78
vmovdqu64 YMMWORD PTR [r11+6944], ymm17
add r11, 32
sub rcx, 1
jne 254b
lea r8, QWORD PTR [rdi+5888]
lea r9, QWORD PTR [rdi+6944]
lea rdx, QWORD PTR [rdi+5888]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+5888]
lea rdx, QWORD PTR [rdi+4032]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+5888]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+5888]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+8704]
lea rdx, QWORD PTR [rdi+8704]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+10464]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+15744]
lea rdx, QWORD PTR [rdi+15744]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+5536]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+4032]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+7648]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+7648]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+10816]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+10112]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+10112]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+7648]
lea r9, QWORD PTR [rdi+11168]
lea rdx, QWORD PTR [rdi+11168]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+7648]
lea r9, QWORD PTR [rdi+15040]
lea rdx, QWORD PTR [rdi+15040]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+11872]
lea r9, QWORD PTR [rdi+7648]
lea rdx, QWORD PTR [rdi+11872]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+11520]
lea r9, QWORD PTR [rdi+10816]
lea rdx, QWORD PTR [rdi+11520]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+10816]
lea r9, QWORD PTR [rdi+13632]
lea rdx, QWORD PTR [rdi+10816]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
255:
vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
vpermq ymm17, ymm16, 255
vmovdqu64 YMMWORD PTR [r11+8352], ymm17
add r11, 32
sub rcx, 1
jne 255b
lea r8, QWORD PTR [rdi+8352]
lea r9, QWORD PTR [rdi+10112]
lea rdx, QWORD PTR [rdi+8352]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+8352]
lea r9, QWORD PTR [rdi+8352]
lea rdx, QWORD PTR [rdi+9056]
call {c6_vg_p521_mul_ifma}
lea r8, QWORD PTR [rdi+9056]
lea r9, QWORD PTR [rdi+8352]
lea rdx, QWORD PTR [rdi+9056]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
256:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+13632]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 0
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+7296], ymm19
add r11, 32
sub rcx, 1
jne 256b
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+7296]
lea rdx, QWORD PTR [rdi+7296]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+7296]
lea r9, QWORD PTR [rdi+7296]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
257:
vmovdqu64 ymm16, YMMWORD PTR [r11+6592]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 0
vpsubq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm17, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+13984], ymm20
vmovdqu64 YMMWORD PTR [r11+14688], ymm21
add r11, 32
sub rcx, 1
jne 257b
lea r8, QWORD PTR [rdi+7296]
lea r9, QWORD PTR [rdi+14688]
lea rdx, QWORD PTR [rdi+7296]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
258:
vmovdqu64 ymm16, YMMWORD PTR [r11+7296]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm16, 1
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 0
vpsllq ymm30, ymm30, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+14336], ymm19
add r11, 32
sub rcx, 1
jne 258b
lea r8, QWORD PTR [rdi+13984]
lea rdx, QWORD PTR [rdi+13984]
call {c6_vg_p521_carry_ifma}
lea r8, QWORD PTR [rdi+14336]
lea rdx, QWORD PTR [rdi+14336]
call {c6_vg_p521_carry_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
259:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+13632]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vpermq ymm30, ymm17, 0
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+12928], ymm19
add r11, 32
sub rcx, 1
jne 259b
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+12928]
lea rdx, QWORD PTR [rdi+8704]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+8704]
lea rdx, QWORD PTR [rdi+12576]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
260:
vmovdqu64 ymm16, YMMWORD PTR [r11+12576]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 0
vpsubq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm17, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+6240], ymm20
vmovdqu64 YMMWORD PTR [r11+12224], ymm21
add r11, 32
sub rcx, 1
jne 260b
lea r8, QWORD PTR [rdi+8704]
lea r9, QWORD PTR [rdi+12224]
lea rdx, QWORD PTR [rdi+8704]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
261:
vmovdqu64 ymm16, YMMWORD PTR [r11+8704]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm16, 1
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 0
vpsllq ymm30, ymm30, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+15392], ymm19
add r11, 32
sub rcx, 1
jne 261b
lea r8, QWORD PTR [rdi+6240]
lea rdx, QWORD PTR [rdi+6240]
call {c6_vg_p521_carry_ifma}
lea r8, QWORD PTR [rdi+15392]
lea rdx, QWORD PTR [rdi+15392]
call {c6_vg_p521_carry_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
262:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+13632]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 85
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+9760], ymm19
add r11, 32
sub rcx, 1
jne 262b
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+9760]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+9760]
lea r9, QWORD PTR [rdi+9760]
lea rdx, QWORD PTR [rdi+6944]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
263:
vmovdqu64 ymm16, YMMWORD PTR [r11+6944]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 85
vpsubq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm17, 85
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+5888], ymm20
vmovdqu64 YMMWORD PTR [r11+10464], ymm21
add r11, 32
sub rcx, 1
jne 263b
lea r8, QWORD PTR [rdi+9760]
lea r9, QWORD PTR [rdi+10464]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
264:
vmovdqu64 ymm16, YMMWORD PTR [r11+9760]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm16, 1
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 85
vpsllq ymm30, ymm30, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+5536], ymm19
add r11, 32
sub rcx, 1
jne 264b
lea r8, QWORD PTR [rdi+5888]
lea rdx, QWORD PTR [rdi+5888]
call {c6_vg_p521_carry_ifma}
lea r8, QWORD PTR [rdi+5536]
lea rdx, QWORD PTR [rdi+5536]
call {c6_vg_p521_carry_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
265:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+13632]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vpermq ymm30, ymm17, 85
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+4032], ymm19
add r11, 32
sub rcx, 1
jne 265b
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+13280]
lea rdx, QWORD PTR [rdi+7648]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
266:
vmovdqu64 ymm16, YMMWORD PTR [r11+7648]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 85
vpsubq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm17, 85
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+10112], ymm20
vmovdqu64 YMMWORD PTR [r11+6592], ymm21
add r11, 32
sub rcx, 1
jne 266b
lea r8, QWORD PTR [rdi+13280]
lea r9, QWORD PTR [rdi+6592]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
267:
vmovdqu64 ymm16, YMMWORD PTR [r11+13280]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm16, 1
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 85
vpsllq ymm30, ymm30, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+14688], ymm19
add r11, 32
sub rcx, 1
jne 267b
lea r8, QWORD PTR [rdi+10112]
lea rdx, QWORD PTR [rdi+10112]
call {c6_vg_p521_carry_ifma}
lea r8, QWORD PTR [rdi+14688]
lea rdx, QWORD PTR [rdi+14688]
call {c6_vg_p521_carry_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
268:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+13632]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 170
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+7296], ymm19
add r11, 32
sub rcx, 1
jne 268b
lea r8, QWORD PTR [rdi+15744]
lea r9, QWORD PTR [rdi+7296]
lea rdx, QWORD PTR [rdi+7296]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+7296]
lea r9, QWORD PTR [rdi+7296]
lea rdx, QWORD PTR [rdi+12928]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
269:
vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 170
vpsubq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm17, 170
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+12576], ymm20
vmovdqu64 YMMWORD PTR [r11+12224], ymm21
add r11, 32
sub rcx, 1
jne 269b
lea r8, QWORD PTR [rdi+7296]
lea r9, QWORD PTR [rdi+12224]
lea rdx, QWORD PTR [rdi+7296]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
270:
vmovdqu64 ymm16, YMMWORD PTR [r11+7296]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm16, 1
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 170
vpsllq ymm30, ymm30, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+8704], ymm19
add r11, 32
sub rcx, 1
jne 270b
lea r8, QWORD PTR [rdi+12576]
lea rdx, QWORD PTR [rdi+12576]
call {c6_vg_p521_carry_ifma}
lea r8, QWORD PTR [rdi+8704]
lea rdx, QWORD PTR [rdi+8704]
call {c6_vg_p521_carry_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
271:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+13632]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vpermq ymm30, ymm17, 170
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+6944], ymm19
add r11, 32
sub rcx, 1
jne 271b
lea r8, QWORD PTR [rdi+15744]
lea r9, QWORD PTR [rdi+6944]
lea rdx, QWORD PTR [rdi+15744]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+15744]
lea r9, QWORD PTR [rdi+15744]
lea rdx, QWORD PTR [rdi+10464]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
272:
vmovdqu64 ymm16, YMMWORD PTR [r11+10464]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 170
vpsubq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm17, 170
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+9760], ymm20
vmovdqu64 YMMWORD PTR [r11+4032], ymm21
add r11, 32
sub rcx, 1
jne 272b
lea r8, QWORD PTR [rdi+15744]
lea r9, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+15744]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
273:
vmovdqu64 ymm16, YMMWORD PTR [r11+15744]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm16, 1
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 170
vpsllq ymm30, ymm30, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+7648], ymm19
add r11, 32
sub rcx, 1
jne 273b
lea r8, QWORD PTR [rdi+9760]
lea rdx, QWORD PTR [rdi+9760]
call {c6_vg_p521_carry_ifma}
lea r8, QWORD PTR [rdi+7648]
lea rdx, QWORD PTR [rdi+7648]
call {c6_vg_p521_carry_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
274:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+13632]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqa64 ymm19, ymm16
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 255
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+6592], ymm19
add r11, 32
sub rcx, 1
jne 274b
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+6592]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+6592]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
275:
vmovdqu64 ymm16, YMMWORD PTR [r11+13280]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 255
vpsubq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm17, 255
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+12928], ymm20
vmovdqu64 YMMWORD PTR [r11+12224], ymm21
add r11, 32
sub rcx, 1
jne 275b
lea r8, QWORD PTR [rdi+6592]
lea r9, QWORD PTR [rdi+12224]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
276:
vmovdqu64 ymm16, YMMWORD PTR [r11+6592]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm16, 1
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 255
vpsllq ymm30, ymm30, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+7296], ymm19
add r11, 32
sub rcx, 1
jne 276b
lea r8, QWORD PTR [rdi+12928]
lea rdx, QWORD PTR [rdi+12928]
call {c6_vg_p521_carry_ifma}
lea r8, QWORD PTR [rdi+7296]
lea rdx, QWORD PTR [rdi+7296]
call {c6_vg_p521_carry_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
277:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+13632]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpsubq ymm19, ymm19, ymm16
vpermq ymm30, ymm17, 255
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+6944], ymm19
add r11, 32
sub rcx, 1
jne 277b
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+6944]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_cb_ifma}
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+8000]
lea rdx, QWORD PTR [rdi+10464]
call {c6_vg_p521_mul_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
278:
vmovdqu64 ymm16, YMMWORD PTR [r11+10464]
vmovdqu64 ymm17, YMMWORD PTR [r11+15040]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
vmovdqa64 ymm20, ymm16
vpermq ymm30, ymm19, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20, ymm20, ymm30
vpermq ymm30, ymm17, 255
vpsubq ymm20, ymm20, ymm30
vpsubq ymm20, ymm20, ymm18
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm17, 255
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpaddq ymm21, ymm21, ymm18
vpermq ymm30, ymm19, 0
vpsllq ymm30, ymm30, 1
vpaddq ymm21, ymm21, ymm30
vpsubq ymm21, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+4032], ymm20
vmovdqu64 YMMWORD PTR [r11+15744], ymm21
add r11, 32
sub rcx, 1
jne 278b
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+15744]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_cb_ifma}
lea r11, QWORD PTR [rdi]
mov ecx, 11
279:
vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
vmovdqu64 ymm17, YMMWORD PTR [r11+10816]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vpxorq ymm19, ymm19, ymm19
vpsllq ymm30, ymm16, 1
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm18, 0
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19, ymm19, ymm30
vpermq ymm30, ymm17, 255
vpsllq ymm30, ymm30, 1
vpsubq ymm19, ymm19, ymm30
vmovdqu64 YMMWORD PTR [r11+13280], ymm19
add r11, 32
sub rcx, 1
jne 279b
lea r8, QWORD PTR [rdi+4032]
lea rdx, QWORD PTR [rdi+4032]
call {c6_vg_p521_carry_ifma}
lea r8, QWORD PTR [rdi+13280]
lea rdx, QWORD PTR [rdi+13280]
call {c6_vg_p521_carry_ifma}
movabs rax, 281474976710655
mov QWORD PTR [rdi+3680], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3688], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3696], rax
mov eax, 1
mov QWORD PTR [rdi+3704], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3712], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3720], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3728], rax
xor eax, eax
mov QWORD PTR [rdi+3736], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3744], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3752], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3760], rax
xor eax, eax
mov QWORD PTR [rdi+3768], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3776], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3784], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3792], rax
xor eax, eax
mov QWORD PTR [rdi+3800], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3808], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3816], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3824], rax
xor eax, eax
mov QWORD PTR [rdi+3832], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3840], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3848], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3856], rax
xor eax, eax
mov QWORD PTR [rdi+3864], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3872], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3880], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3888], rax
xor eax, eax
mov QWORD PTR [rdi+3896], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3904], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3912], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3920], rax
xor eax, eax
mov QWORD PTR [rdi+3928], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+3936], rax
movabs rax, 2251799813685240
mov QWORD PTR [rdi+3944], rax
movabs rax, 18014398509481920
mov QWORD PTR [rdi+3952], rax
xor eax, eax
mov QWORD PTR [rdi+3960], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+3968], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+3976], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+3984], rax
xor eax, eax
mov QWORD PTR [rdi+3992], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+4000], rax
movabs rax, 1125899906842616
mov QWORD PTR [rdi+4008], rax
movabs rax, 9007199254740928
mov QWORD PTR [rdi+4016], rax
xor eax, eax
mov QWORD PTR [rdi+4024], rax
mov ecx, 86
movzx eax, BYTE PTR [rdi+rcx*1+4384]
mov rdx, rax
shr rdx, 5
sub rdx, 1
and rdx, 15
kmovw k7, edx
and rax, 31
mov rcx, rax
mov eax, 1
shl rax, cl
mov rcx, rax
vmovq xmm20, rcx
vpbroadcastq ymm20, xmm20
vpxorq ymm19, ymm19, ymm19
lea r9, QWORD PTR [r10+480]
vmovdqu64 ymm21, YMMWORD PTR [r9]
vpandq ymm21, ymm21, ymm20
vpsubq ymm21, ymm19, ymm21
vpsraq ymm21, ymm21, 63
vmovdqu64 ymm22, YMMWORD PTR [r9+32]
vpandq ymm22, ymm22, ymm20
vpsubq ymm22, ymm19, ymm22
vpsraq ymm22, ymm22, 63
vmovdqu64 ymm23, YMMWORD PTR [r9+64]
vpandq ymm23, ymm23, ymm20
vpsubq ymm23, ymm19, ymm23
vpsraq ymm23, ymm23, 63
vmovdqu64 ymm24, YMMWORD PTR [r9+96]
vpandq ymm24, ymm24, ymm20
vpsubq ymm24, ymm19, ymm24
vpsraq ymm24, ymm24, 63
vmovdqu64 ymm25, YMMWORD PTR [r9+128]
vpandq ymm25, ymm25, ymm20
vpsubq ymm25, ymm19, ymm25
vpsraq ymm25, ymm25, 63
vmovdqu64 ymm26, YMMWORD PTR [r9+160]
vpandq ymm26, ymm26, ymm20
vpsubq ymm26, ymm19, ymm26
vpsraq ymm26, ymm26, 63
vmovdqu64 ymm27, YMMWORD PTR [r9+192]
vpandq ymm27, ymm27, ymm20
vpsubq ymm27, ymm19, ymm27
vpsraq ymm27, ymm27, 63
vmovdqu64 ymm28, YMMWORD PTR [r9+224]
vpandq ymm28, ymm28, ymm20
vpsubq ymm28, ymm19, ymm28
vpsraq ymm28, ymm28, 63
lea r11, QWORD PTR [rdi]
mov ecx, 11
280:
vpxorq ymm16, ymm16, ymm16
vpxorq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [r11+13984]
vpternlogq ymm16, ymm21, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+14336]
vpternlogq ymm17, ymm21, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+6240]
vpternlogq ymm16, ymm22, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+15392]
vpternlogq ymm17, ymm22, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+5888]
vpternlogq ymm16, ymm23, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+5536]
vpternlogq ymm17, ymm23, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+10112]
vpternlogq ymm16, ymm24, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+14688]
vpternlogq ymm17, ymm24, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+12576]
vpternlogq ymm16, ymm25, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+8704]
vpternlogq ymm17, ymm25, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+9760]
vpternlogq ymm16, ymm26, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+7648]
vpternlogq ymm17, ymm26, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+12928]
vpternlogq ymm16, ymm27, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+7296]
vpternlogq ymm17, ymm27, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+4032]
vpternlogq ymm16, ymm28, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+13280]
vpternlogq ymm17, ymm28, ymm18, 248
vpermq ymm18, ymm16, 78
vporq ymm16, ymm16, ymm18
vpermq ymm18, ymm16, 177
vporq ymm16, ymm16, ymm18
vpermq ymm18, ymm17, 78
vporq ymm17, ymm17, ymm18
vpermq ymm18, ymm17, 177
vporq ymm17, ymm17, ymm18
vpbroadcastq ymm18, QWORD PTR [r11+3688]
vpsubq ymm18, ymm18, ymm17
vpblendmq zmm17 {{k7}}, zmm17, zmm18
vmovdqu64 ymm19, YMMWORD PTR [r11+12224]
vpblendmq zmm19 {{k4}}, zmm19, zmm16
vpblendmq zmm19 {{k5}}, zmm19, zmm17
vmovdqu64 YMMWORD PTR [r11+12224], ymm19
add r11, 32
sub rcx, 1
jne 280b
lea r11, QWORD PTR [rdi]
mov ecx, 11
281:
vmovdqu64 ymm16, YMMWORD PTR [r11+12224]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vpermq ymm18, ymm16, 238
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k5}}, ymm19, ymm17
vmovdqu64 YMMWORD PTR [r11+12224], ymm18
vmovdqu64 YMMWORD PTR [r11+6592], ymm19
add r11, 32
sub rcx, 1
jne 281b
lea r11, QWORD PTR [rdi]
mov ecx, 11
282:
vmovdqu64 ymm16, YMMWORD PTR [r11+11520]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vpxorq ymm18, ymm18, ymm18
vpaddq ymm18 {{k2}}, ymm18, ymm16
vpaddq ymm18 {{k3}}, ymm18, QWORD PTR [r11+3704]{{1to4}}
vpaddq ymm18 {{k4}}, ymm18, QWORD PTR [r11+11872]{{1to4}}
vpaddq ymm18 {{k5}}, ymm18, QWORD PTR [r11+12224]{{1to4}}
vpermq ymm19, ymm18, 85
vmovdqu64 YMMWORD PTR [r11+13632], ymm18
vmovdqu64 YMMWORD PTR [r11+9408], ymm19
add r11, 32
sub rcx, 1
jne 282b
lea r8, QWORD PTR [rdi+9408]
lea r9, QWORD PTR [rdi+13632]
lea rdx, QWORD PTR [rdi+9408]
call {c6_vg_p521_mul_ifma}
mov ebx, 87
283:
lea rcx, QWORD PTR [rbx-2]
mov rdx, rcx
sar rdx, 63
and rdx, 87
add rcx, rdx
movzx eax, BYTE PTR [rdi+rcx*1+4384]
mov rdx, rax
shr rdx, 5
sub rdx, 1
and rdx, 15
kmovw k7, edx
and rax, 31
mov rcx, rax
mov eax, 1
shl rax, cl
mov rcx, rax
vmovq xmm20, rcx
vpbroadcastq ymm20, xmm20
vpxorq ymm19, ymm19, ymm19
lea r9, QWORD PTR [r10+480]
vmovdqu64 ymm21, YMMWORD PTR [r9]
vpandq ymm21, ymm21, ymm20
vpsubq ymm21, ymm19, ymm21
vpsraq ymm21, ymm21, 63
vmovdqu64 ymm22, YMMWORD PTR [r9+32]
vpandq ymm22, ymm22, ymm20
vpsubq ymm22, ymm19, ymm22
vpsraq ymm22, ymm22, 63
vmovdqu64 ymm23, YMMWORD PTR [r9+64]
vpandq ymm23, ymm23, ymm20
vpsubq ymm23, ymm19, ymm23
vpsraq ymm23, ymm23, 63
vmovdqu64 ymm24, YMMWORD PTR [r9+96]
vpandq ymm24, ymm24, ymm20
vpsubq ymm24, ymm19, ymm24
vpsraq ymm24, ymm24, 63
vmovdqu64 ymm25, YMMWORD PTR [r9+128]
vpandq ymm25, ymm25, ymm20
vpsubq ymm25, ymm19, ymm25
vpsraq ymm25, ymm25, 63
vmovdqu64 ymm26, YMMWORD PTR [r9+160]
vpandq ymm26, ymm26, ymm20
vpsubq ymm26, ymm19, ymm26
vpsraq ymm26, ymm26, 63
vmovdqu64 ymm27, YMMWORD PTR [r9+192]
vpandq ymm27, ymm27, ymm20
vpsubq ymm27, ymm19, ymm27
vpsraq ymm27, ymm27, 63
vmovdqu64 ymm28, YMMWORD PTR [r9+224]
vpandq ymm28, ymm28, ymm20
vpsubq ymm28, ymm19, ymm28
vpsraq ymm28, ymm28, 63
lea r11, QWORD PTR [rdi]
mov ecx, 11
284:
vpxorq ymm16, ymm16, ymm16
vpxorq ymm17, ymm17, ymm17
vmovdqu64 ymm18, YMMWORD PTR [r11+13984]
vpternlogq ymm16, ymm21, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+14336]
vpternlogq ymm17, ymm21, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+6240]
vpternlogq ymm16, ymm22, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+15392]
vpternlogq ymm17, ymm22, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+5888]
vpternlogq ymm16, ymm23, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+5536]
vpternlogq ymm17, ymm23, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+10112]
vpternlogq ymm16, ymm24, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+14688]
vpternlogq ymm17, ymm24, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+12576]
vpternlogq ymm16, ymm25, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+8704]
vpternlogq ymm17, ymm25, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+9760]
vpternlogq ymm16, ymm26, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+7648]
vpternlogq ymm17, ymm26, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+12928]
vpternlogq ymm16, ymm27, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+7296]
vpternlogq ymm17, ymm27, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+4032]
vpternlogq ymm16, ymm28, ymm18, 248
vmovdqu64 ymm18, YMMWORD PTR [r11+13280]
vpternlogq ymm17, ymm28, ymm18, 248
vpermq ymm18, ymm16, 78
vporq ymm16, ymm16, ymm18
vpermq ymm18, ymm16, 177
vporq ymm16, ymm16, ymm18
vpermq ymm18, ymm17, 78
vporq ymm17, ymm17, ymm18
vpermq ymm18, ymm17, 177
vporq ymm17, ymm17, ymm18
vpbroadcastq ymm18, QWORD PTR [r11+3688]
vpsubq ymm18, ymm18, ymm17
vpblendmq zmm17 {{k7}}, zmm17, zmm18
vmovdqu64 ymm19, YMMWORD PTR [r11+12224]
vpblendmq zmm19 {{k4}}, zmm19, zmm16
vpblendmq zmm19 {{k5}}, zmm19, zmm17
vmovdqu64 YMMWORD PTR [r11+12224], ymm19
add r11, 32
sub rcx, 1
jne 284b
mov eax, 7
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
285:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+6592]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqu64 ymm19, YMMWORD PTR [r11+12224]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, QWORD PTR [r11+9432]{{1to4}}
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm20 {{k2}}, ymm20, ymm30
vpaddq ymm20 {{k3}}, ymm20, ymm19
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [r11+6600]{{1to4}}
vpsubq ymm20 {{k2}}, ymm20, QWORD PTR [r11+9424]{{1to4}}
vpsllq ymm30, ymm17, 2
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm16, 215
vpaddq ymm21 {{k6}}, ymm21, ymm30
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm21 {{k2}}, ymm21, ymm30
vpsubq ymm21 {{k2}}, ymm21, QWORD PTR [r11+9424]{{1to4}}
vpsllq ymm30, ymm17, 2
vpsubq ymm21 {{k2}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [r11+6944], ymm20
vmovdqu64 YMMWORD PTR [r11+15040], ymm21
add r11, 32
sub rcx, 1
jne 285b
lea r8, QWORD PTR [rdi+15040]
lea r9, QWORD PTR [rdi+6944]
lea rdx, QWORD PTR [rdi+15040]
call {c6_vg_p521_mul_ca_cb_ifma}
mov eax, 3
kmovw k6, eax
mov eax, 6
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
286:
vmovdqu64 ymm16, YMMWORD PTR [r11+15040]
vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqu64 ymm19, YMMWORD PTR [r11+6592]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 225
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpaddq ymm20 {{k2}}, ymm20, QWORD PTR [r11+15056]{{1to4}}
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k2}}, ymm20, ymm30
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [r11+9432]{{1to4}}
vpermq ymm30, ymm18, 196
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm30, ymm30, ymm30
vpaddq ymm20 {{k4}}, ymm20, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm20 {{k2}}, ymm20, ymm30
vpsubq ymm20 {{k4}}, ymm20, ymm17
vpermq ymm30, ymm19, 196
vpsllq ymm30, ymm30, 2
vpsubq ymm20 {{k4}}, ymm20, ymm30
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [r11+15048]{{1to4}}
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [r11+15056]{{1to4}}
vmovdqa64 ymm30, ymm18
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm21 {{k2}}, ymm21, ymm30
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [r11+9432]{{1to4}}
vpermq ymm30, ymm17, 200
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k7}}, ymm21, ymm30
vpermq ymm30, ymm19, 224
vpsllq ymm30, ymm30, 3
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpermq ymm30, ymm18, 196
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k4}}, ymm21, ymm30
vpsllq ymm30, ymm17, 1
vpsubq ymm21 {{k2}}, ymm21, ymm30
vpsubq ymm21 {{k4}}, ymm21, ymm16
vmovdqu64 YMMWORD PTR [r11+6944], ymm20
vmovdqu64 YMMWORD PTR [r11+11168], ymm21
add r11, 32
sub rcx, 1
jne 286b
lea r8, QWORD PTR [rdi+6944]
lea r9, QWORD PTR [rdi+11168]
lea rdx, QWORD PTR [rdi+11168]
call {c6_vg_p521_mul_ca_cb_ifma}
mov eax, 3
kmovw k6, eax
mov eax, 6
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
287:
vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [r11+15048]{{1to4}}
vpaddq ymm19 {{k2}}, ymm19, QWORD PTR [r11+15056]{{1to4}}
vmovdqa64 ymm30, ymm17
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k2}}, ymm19, ymm30
vpermq ymm30, ymm18, 224
vpaddq ymm19 {{k7}}, ymm19, ymm30
vpermq ymm30, ymm17, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm19 {{k3}}, ymm19, ymm30
vpsllq ymm30, ymm16, 1
vpsubq ymm19 {{k2}}, ymm19, ymm30
vpsllq ymm30, ymm18, 2
vpsubq ymm19 {{k3}}, ymm19, ymm30
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k6}}, ymm20, QWORD PTR [r11+11168]{{1to4}}
vpermq ymm30, ymm17, 224
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpaddq ymm20 {{k4}}, ymm20, QWORD PTR [r11+15040]{{1to4}}
vpermq ymm30, ymm18, 229
vpsllq ymm30, ymm30, 2
vpsubq ymm20 {{k6}}, ymm20, ymm30
vmovdqu64 YMMWORD PTR [r11+6944], ymm19
vmovdqu64 YMMWORD PTR [r11+10464], ymm20
add r11, 32
sub rcx, 1
jne 287b
lea r8, QWORD PTR [rdi+6944]
lea r9, QWORD PTR [rdi+10464]
lea rdx, QWORD PTR [rdi+10464]
call {c6_vg_p521_mul_ca_cb_ifma}
mov eax, 11
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
288:
vmovdqu64 ymm16, YMMWORD PTR [r11+11168]
vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqu64 ymm19, YMMWORD PTR [r11+10464]
vmovdqu64 ymm20, YMMWORD PTR [r11+6592]
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [r11+11184]{{1to4}}
vpermq ymm30, ymm17, 224
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpermq ymm30, ymm18, 224
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k3}}, ymm21, ymm30
vpaddq ymm21 {{k4}}, ymm21, QWORD PTR [r11+10472]{{1to4}}
vpaddq ymm21 {{k5}}, ymm21, ymm20
vpsubq ymm21 {{k3}}, ymm21, QWORD PTR [r11+15056]{{1to4}}
vpxorq ymm22, ymm22, ymm22
vpermq ymm30, ymm19, 96
vpaddq ymm22 {{k6}}, ymm22, ymm30
vpermq ymm30, ymm19, 230
vpsllq ymm30, ymm30, 2
vpaddq ymm22 {{k2}}, ymm22, ymm30
vpermq ymm30, ymm19, 232
vpsllq ymm30, ymm30, 3
vpaddq ymm22 {{k3}}, ymm22, ymm30
vpaddq ymm22 {{k4}}, ymm22, QWORD PTR [r11+11168]{{1to4}}
vpermq ymm30, ymm18, 196
vmovdqa64 ymm31, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm30
vpaddq ymm30, ymm30, ymm31
vpaddq ymm22 {{k4}}, ymm22, ymm30
vpermq ymm30, ymm16, 212
vpsllq ymm30, ymm30, 2
vpsubq ymm22 {{k4}}, ymm22, ymm30
vmovdqu64 YMMWORD PTR [r11+6944], ymm21
vmovdqu64 YMMWORD PTR [r11+6592], ymm22
add r11, 32
sub rcx, 1
jne 288b
lea r8, QWORD PTR [rdi+6944]
lea r9, QWORD PTR [rdi+6592]
lea rdx, QWORD PTR [rdi+6592]
call {c6_vg_p521_mul_ca_cb_ifma}
mov eax, 12
kmovw k6, eax
mov eax, 14
kmovw k7, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
289:
vmovdqu64 ymm16, YMMWORD PTR [r11+10464]
vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
vmovdqu64 ymm18, YMMWORD PTR [r11+12224]
vmovdqu64 ymm19, YMMWORD PTR [r11+6592]
vpxorq ymm20, ymm20, ymm20
vpaddq ymm20 {{k2}}, ymm20, ymm16
vpermq ymm30, ymm16, 230
vpsllq ymm30, ymm30, 2
vpaddq ymm20 {{k2}}, ymm20, ymm30
vpaddq ymm20 {{k3}}, ymm20, ymm17
vpermq ymm30, ymm18, 132
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpxorq ymm21, ymm21, ymm21
vpermq ymm30, ymm19, 229
vpsllq ymm30, ymm30, 1
vpaddq ymm21 {{k2}}, ymm21, ymm30
vpaddq ymm21 {{k2}}, ymm21, QWORD PTR [r11+10472]{{1to4}}
vpermq ymm30, ymm19, 248
vpaddq ymm21 {{k7}}, ymm21, ymm30
vmovdqu64 YMMWORD PTR [r11+6944], ymm20
vmovdqu64 YMMWORD PTR [r11+9408], ymm21
add r11, 32
sub rcx, 1
jne 289b
lea r8, QWORD PTR [rdi+9408]
lea r9, QWORD PTR [rdi+6944]
lea rdx, QWORD PTR [rdi+9408]
call {c6_vg_p521_mul_ca_cb_ifma}
mov eax, 13
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
290:
vmovdqu64 ymm16, YMMWORD PTR [r11+6592]
vmovdqu64 ymm17, YMMWORD PTR [r11+12224]
vpxorq ymm18, ymm18, ymm18
vpaddq ymm18 {{k6}}, ymm18, ymm16
vpaddq ymm18 {{k3}}, ymm18, ymm17
vpermq ymm19, ymm17, 238
vmovdqu64 YMMWORD PTR [r11+6592], ymm18
vmovdqu64 YMMWORD PTR [r11+12224], ymm19
add r11, 32
sub rcx, 1
jne 290b
sub rbx, 1
jne 283b
mov eax, 7
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
291:
vmovdqu64 ymm16, YMMWORD PTR [r11+6592]
vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
vpxorq ymm18, ymm18, ymm18
vpaddq ymm18 {{k2}}, ymm18, QWORD PTR [r11+6600]{{1to4}}
vpermq ymm30, ymm17, 232
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k3}}, ymm18, ymm30
vpermq ymm30, ymm16, 224
vpsllq ymm30, ymm30, 3
vpaddq ymm18 {{k3}}, ymm18, ymm30
vpermq ymm30, ymm16, 244
vpsllq ymm30, ymm30, 1
vpaddq ymm18 {{k4}}, ymm18, ymm30
vpxorq ymm19, ymm19, ymm19
vpaddq ymm19 {{k6}}, ymm19, QWORD PTR [r11+9416]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+15744], ymm18
vmovdqu64 YMMWORD PTR [r11+8000], ymm19
add r11, 32
sub rcx, 1
jne 291b
lea r8, QWORD PTR [rdi+8000]
lea r9, QWORD PTR [rdi+15744]
lea rdx, QWORD PTR [rdi+8000]
call {c6_vg_p521_mul_cb_ifma}
mov eax, 5
kmovw k6, eax
lea r11, QWORD PTR [rdi]
mov ecx, 11
292:
vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
vmovdqu64 ymm19, YMMWORD PTR [r11+8352]
vpxorq ymm20, ymm20, ymm20
vpermq ymm30, ymm16, 229
vpaddq ymm20 {{k6}}, ymm20, ymm30
vpermq ymm30, ymm17, 224
vpsllq ymm30, ymm30, 1
vpaddq ymm20 {{k3}}, ymm20, ymm30
vpermq ymm30, ymm18, 224
vpsllq ymm30, ymm30, 1
vpaddq ymm20 {{k3}}, ymm20, ymm30
vpsubq ymm20 {{k3}}, ymm20, QWORD PTR [r11+8000]{{1to4}}
vpxorq ymm21, ymm21, ymm21
vpaddq ymm21 {{k2}}, ymm21, ymm19
vpaddq ymm21 {{k3}}, ymm21, QWORD PTR [r11+6616]{{1to4}}
vpaddq ymm21 {{k4}}, ymm21, QWORD PTR [r11+9056]{{1to4}}
vmovdqu64 YMMWORD PTR [r11+10816], ymm20
vmovdqu64 YMMWORD PTR [r11+11872], ymm21
add r11, 32
sub rcx, 1
jne 292b
lea r8, QWORD PTR [rdi+11872]
lea r9, QWORD PTR [rdi+10816]
call {c6_vg_p521_mul_cb_r_ifma}
movabs rax, 4611686018427355136
mov QWORD PTR [rdi+2440], rax
mov QWORD PTR [rdi+2448], rax
mov QWORD PTR [rdi+2456], rax
mov QWORD PTR [rdi+2464], rax
movabs rax, 4611686018427371520
mov QWORD PTR [rdi+2472], rax
mov QWORD PTR [rdi+2480], rax
mov QWORD PTR [rdi+2488], rax
mov QWORD PTR [rdi+2496], rax
movabs rax, 140737488355327
mov QWORD PTR [rdi+2504], rax
mov QWORD PTR [rdi+2512], rax
mov QWORD PTR [rdi+2520], rax
mov QWORD PTR [rdi+2528], rax
movabs rax, 281474976710655
mov QWORD PTR [rdi+2536], rax
mov QWORD PTR [rdi+2544], rax
mov QWORD PTR [rdi+2552], rax
mov QWORD PTR [rdi+2560], rax
xor eax, eax
mov QWORD PTR [rdi+2568], rax
mov QWORD PTR [rdi+2576], rax
mov rax, -1
mov QWORD PTR [rdi+2584], rax
xor eax, eax
mov QWORD PTR [rdi+2592], rax
mov QWORD PTR [rdi+2600], rax
mov QWORD PTR [rdi+2608], rax
mov rax, -1
mov QWORD PTR [rdi+2616], rax
mov QWORD PTR [rdi+2624], rax
xor eax, eax
mov QWORD PTR [rdi+2632], rax
mov QWORD PTR [rdi+2640], rax
mov QWORD PTR [rdi+2648], rax
mov QWORD PTR [rdi+2656], rax
mov QWORD PTR [rdi+2664], rax
mov QWORD PTR [rdi+2672], rax
mov QWORD PTR [rdi+2680], rax
mov QWORD PTR [rdi+2688], rax
mov QWORD PTR [rdi+2696], rax
mov QWORD PTR [rdi+2704], rax
mov r10, rdi
add r10, 2440
call {c6_vg_p521_words_ifma}
add rdi, 1072
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 920
xor eax, eax
cmp rax, -1
adc rsi, QWORD PTR [rdi]
adc r8, QWORD PTR [rdi+8]
adc r9, QWORD PTR [rdi+16]
adc r10, QWORD PTR [rdi+24]
adc r11, QWORD PTR [rdi+32]
adc r12, QWORD PTR [rdi+40]
adc r13, QWORD PTR [rdi+48]
adc r14, QWORD PTR [rdi+56]
adc r15, QWORD PTR [rdi+64]
add rdi, -920
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 1072
add rdi, 1144
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 920
xor eax, eax
cmp rax, -1
adc rsi, QWORD PTR [rdi]
adc r8, QWORD PTR [rdi+8]
adc r9, QWORD PTR [rdi+16]
adc r10, QWORD PTR [rdi+24]
adc r11, QWORD PTR [rdi+32]
adc r12, QWORD PTR [rdi+40]
adc r13, QWORD PTR [rdi+48]
adc r14, QWORD PTR [rdi+56]
adc r15, QWORD PTR [rdi+64]
add rdi, -920
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 1144
add rdi, 1216
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 72
xor eax, eax
cmp rax, -1
adc rsi, QWORD PTR [rdi]
adc r8, QWORD PTR [rdi+8]
adc r9, QWORD PTR [rdi+16]
adc r10, QWORD PTR [rdi+24]
adc r11, QWORD PTR [rdi+32]
adc r12, QWORD PTR [rdi+40]
adc r13, QWORD PTR [rdi+48]
adc r14, QWORD PTR [rdi+56]
adc r15, QWORD PTR [rdi+64]
add rdi, -72
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 1216
mov esi, 1072
mov edx, 1072
mov ecx, 2224
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 1144
mov edx, 1144
mov ecx, 2224
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 1216
mov edx, 1216
mov ecx, 2224
call {c6_vg_p521_mul_mod_p_adx}
add rdi, 280
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 864
sub rsi, QWORD PTR [rdi]
sbb r8, QWORD PTR [rdi+8]
sbb r9, QWORD PTR [rdi+16]
sbb r10, QWORD PTR [rdi+24]
sbb r11, QWORD PTR [rdi+32]
sbb r12, QWORD PTR [rdi+40]
sbb r13, QWORD PTR [rdi+48]
sbb r14, QWORD PTR [rdi+56]
sbb r15, QWORD PTR [rdi+64]
add r15, 512
add rdi, 1080
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 2224
movzx ecx, BYTE PTR [rdi+3304]
sub rcx, 1
mov rax, QWORD PTR [rdi+1144]
mov rdx, QWORD PTR [rdi+2224]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1144], rax
mov rax, QWORD PTR [rdi+1152]
mov rdx, QWORD PTR [rdi+2232]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1152], rax
mov rax, QWORD PTR [rdi+1160]
mov rdx, QWORD PTR [rdi+2240]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1160], rax
mov rax, QWORD PTR [rdi+1168]
mov rdx, QWORD PTR [rdi+2248]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1168], rax
mov rax, QWORD PTR [rdi+1176]
mov rdx, QWORD PTR [rdi+2256]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1176], rax
mov rax, QWORD PTR [rdi+1184]
mov rdx, QWORD PTR [rdi+2264]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1184], rax
mov rax, QWORD PTR [rdi+1192]
mov rdx, QWORD PTR [rdi+2272]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1192], rax
mov rax, QWORD PTR [rdi+1200]
mov rdx, QWORD PTR [rdi+2280]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1200], rax
mov rax, QWORD PTR [rdi+1208]
mov rdx, QWORD PTR [rdi+2288]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+1208], rax
mov rax, QWORD PTR [rdi+64]
mov QWORD PTR [rdi+1288], rax
mov rax, QWORD PTR [rdi+72]
mov QWORD PTR [rdi+1296], rax
mov rax, QWORD PTR [rdi+80]
mov QWORD PTR [rdi+1304], rax
mov rax, QWORD PTR [rdi+88]
mov QWORD PTR [rdi+1312], rax
mov rax, QWORD PTR [rdi+96]
mov QWORD PTR [rdi+1320], rax
mov rax, QWORD PTR [rdi+104]
mov QWORD PTR [rdi+1328], rax
mov rax, QWORD PTR [rdi+112]
mov QWORD PTR [rdi+1336], rax
mov rax, QWORD PTR [rdi+120]
mov QWORD PTR [rdi+1344], rax
mov rax, QWORD PTR [rdi+128]
mov QWORD PTR [rdi+1352], rax
mov rax, QWORD PTR [rdi+1216]
mov QWORD PTR [rdi+1360], rax
mov rax, QWORD PTR [rdi+1224]
mov QWORD PTR [rdi+1368], rax
mov rax, QWORD PTR [rdi+1232]
mov QWORD PTR [rdi+1376], rax
mov rax, QWORD PTR [rdi+1240]
mov QWORD PTR [rdi+1384], rax
mov rax, QWORD PTR [rdi+1248]
mov QWORD PTR [rdi+1392], rax
mov rax, QWORD PTR [rdi+1256]
mov QWORD PTR [rdi+1400], rax
mov rax, QWORD PTR [rdi+1264]
mov QWORD PTR [rdi+1408], rax
mov rax, QWORD PTR [rdi+1272]
mov QWORD PTR [rdi+1416], rax
mov rax, QWORD PTR [rdi+1280]
mov QWORD PTR [rdi+1424], rax
mov eax, 1
mov QWORD PTR [rdi+4024], rax
xor eax, eax
mov QWORD PTR [rdi+2224], rax
xor eax, eax
mov QWORD PTR [rdi+2232], rax
movabs rax, 70368744177664
mov QWORD PTR [rdi+2240], rax
xor eax, eax
mov QWORD PTR [rdi+2248], rax
xor eax, eax
mov QWORD PTR [rdi+2256], rax
xor eax, eax
mov QWORD PTR [rdi+2264], rax
xor eax, eax
mov QWORD PTR [rdi+2272], rax
xor eax, eax
mov QWORD PTR [rdi+2280], rax
xor eax, eax
mov QWORD PTR [rdi+2288], rax
call {c6_vg_inv9_ifma}
mov esi, 2512
mov edx, 1072
mov ecx, 2152
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 2584
mov edx, 2512
mov ecx, 352
call {c6_vg_p521_mul_mod_p_adx}
mov rdx, QWORD PTR [rdi+2368]
sub rdx, QWORD PTR [rdi+136]
mov rdx, QWORD PTR [rdi+2376]
sbb rdx, QWORD PTR [rdi+144]
mov rdx, QWORD PTR [rdi+2384]
sbb rdx, QWORD PTR [rdi+152]
mov rdx, QWORD PTR [rdi+2392]
sbb rdx, QWORD PTR [rdi+160]
mov rdx, QWORD PTR [rdi+2400]
sbb rdx, QWORD PTR [rdi+168]
mov rdx, QWORD PTR [rdi+2408]
sbb rdx, QWORD PTR [rdi+176]
mov rdx, QWORD PTR [rdi+2416]
sbb rdx, QWORD PTR [rdi+184]
mov rdx, QWORD PTR [rdi+2424]
sbb rdx, QWORD PTR [rdi+192]
mov rdx, QWORD PTR [rdi+2432]
sbb rdx, QWORD PTR [rdi+200]
sbb rax, rax
mov rdx, QWORD PTR [rdi+2368]
or rdx, QWORD PTR [rdi+2376]
or rdx, QWORD PTR [rdi+2384]
or rdx, QWORD PTR [rdi+2392]
or rdx, QWORD PTR [rdi+2400]
or rdx, QWORD PTR [rdi+2408]
or rdx, QWORD PTR [rdi+2416]
or rdx, QWORD PTR [rdi+2424]
or rdx, QWORD PTR [rdi+2432]
xor ecx, ecx
sub rcx, rdx
sbb rdx, rdx
and rdx, rax
mov rax, QWORD PTR [rdi+3232]
and rax, rdx
mov QWORD PTR [rdi+3232], rax
mov rdx, QWORD PTR [rdi+1216]
or rdx, QWORD PTR [rdi+1224]
or rdx, QWORD PTR [rdi+1232]
or rdx, QWORD PTR [rdi+1240]
or rdx, QWORD PTR [rdi+1248]
or rdx, QWORD PTR [rdi+1256]
or rdx, QWORD PTR [rdi+1264]
or rdx, QWORD PTR [rdi+1272]
or rdx, QWORD PTR [rdi+1280]
xor ecx, ecx
sub rcx, rdx
sbb rdx, rdx
mov rax, QWORD PTR [rdi+3232]
and rax, rdx
mov QWORD PTR [rdi+3232], rax
movq rsi, xmm10
mov rcx, QWORD PTR [rdi+3232]
mov rax, QWORD PTR [rdi+2584]
and rax, rcx
bswap rax
mov QWORD PTR [rsi+58], rax
mov rax, QWORD PTR [rdi+2592]
and rax, rcx
bswap rax
mov QWORD PTR [rsi+50], rax
mov rax, QWORD PTR [rdi+2600]
and rax, rcx
bswap rax
mov QWORD PTR [rsi+42], rax
mov rax, QWORD PTR [rdi+2608]
and rax, rcx
bswap rax
mov QWORD PTR [rsi+34], rax
mov rax, QWORD PTR [rdi+2616]
and rax, rcx
bswap rax
mov QWORD PTR [rsi+26], rax
mov rax, QWORD PTR [rdi+2624]
and rax, rcx
bswap rax
mov QWORD PTR [rsi+18], rax
mov rax, QWORD PTR [rdi+2632]
and rax, rcx
bswap rax
mov QWORD PTR [rsi+10], rax
mov rax, QWORD PTR [rdi+2640]
and rax, rcx
bswap rax
mov QWORD PTR [rsi+2], rax
mov rax, QWORD PTR [rdi+2648]
and rax, rcx
mov rdx, rax
shr rdx, 8
mov BYTE PTR [rsi], dl
mov rdx, rax
mov BYTE PTR [rsi+1], dl
mov rax, rcx
and rax, 1
mov rbx, QWORD PTR [rdi]
mov r12, QWORD PTR [rdi+16]
mov r13, QWORD PTR [rdi+24]
mov r14, QWORD PTR [rdi+32]
mov r15, QWORD PTR [rdi+40]
vpxor xmm0, xmm0, xmm0
vpxor xmm1, xmm1, xmm1
vpxor xmm2, xmm2, xmm2
vpxor xmm3, xmm3, xmm3
vpxor xmm4, xmm4, xmm4
vpxor xmm5, xmm5, xmm5
vpxor xmm6, xmm6, xmm6
vpxor xmm7, xmm7, xmm7
vpxor xmm8, xmm8, xmm8
vpxor xmm9, xmm9, xmm9
vpxor xmm10, xmm10, xmm10
vpxor xmm11, xmm11, xmm11
vpxor xmm12, xmm12, xmm12
vpxor xmm13, xmm13, xmm13
vpxor xmm14, xmm14, xmm14
vpxor xmm15, xmm15, xmm15
vpxorq zmm16, zmm16, zmm16
vpxorq zmm17, zmm17, zmm17
vpxorq zmm18, zmm18, zmm18
vpxorq zmm19, zmm19, zmm19
vpxorq zmm20, zmm20, zmm20
vpxorq zmm21, zmm21, zmm21
vpxorq zmm22, zmm22, zmm22
vpxorq zmm23, zmm23, zmm23
vpxorq zmm24, zmm24, zmm24
vpxorq zmm25, zmm25, zmm25
vpxorq zmm26, zmm26, zmm26
vpxorq zmm27, zmm27, zmm27
vpxorq zmm28, zmm28, zmm28
vpxorq zmm29, zmm29, zmm29
vpxorq zmm30, zmm30, zmm30
vpxorq zmm31, zmm31, zmm31
xor r11d, r11d
sub rsp, 8
test byte ptr [rsp], 0
mov QWORD PTR [rsp], r11
sub rsp, 8
test byte ptr [rsp], 0
mov QWORD PTR [rsp], r11
add rsp, 8
add rsp, 8
mov eax, eax
xor ecx, ecx
xor edx, edx
xor esi, esi
xor edi, edi
xor r8d, r8d
xor r9d, r9d
xor r10d, r10d
kxorw k1, k1, k1
kxorw k2, k2, k2
kxorw k3, k3, k3
kxorw k4, k4, k4
kxorw k5, k5, k5
kxorw k6, k6, k6
kxorw k7, k7, k7
ret"#,
        VG_P521_ECDH_IFMA = sym self::VG_P521_ECDH_IFMA,
        c6_vg_inv9_ifma = sym self::c6_vg_inv9_ifma,
        c6_vg_p521_carry_ifma = sym self::c6_vg_p521_carry_ifma,
        c6_vg_p521_check_point_adx = sym self::c6_vg_p521_check_point_adx,
        c6_vg_p521_limbs_ifma = sym self::c6_vg_p521_limbs_ifma,
        c6_vg_p521_mul_ca_cb_ifma = sym self::c6_vg_p521_mul_ca_cb_ifma,
        c6_vg_p521_mul_ca_ifma = sym self::c6_vg_p521_mul_ca_ifma,
        c6_vg_p521_mul_cb_ifma = sym self::c6_vg_p521_mul_cb_ifma,
        c6_vg_p521_mul_cb_r_ifma = sym self::c6_vg_p521_mul_cb_r_ifma,
        c6_vg_p521_mul_ifma = sym self::c6_vg_p521_mul_ifma,
        c6_vg_p521_mul_mod_p_adx = sym self::c6_vg_p521_mul_mod_p_adx,
        c6_vg_p521_peer = sym self::c6_vg_p521_peer,
        c6_vg_p521_plane_dbl_ifma = sym self::c6_vg_p521_plane_dbl_ifma,
        c6_vg_p521_setup = sym self::c6_vg_p521_setup,
        c6_vg_p521_words_ifma = sym self::c6_vg_p521_words_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_setup() {
    core::arch::naked_asm!(
        r#"mov QWORD PTR [r8], rbx
mov QWORD PTR [r8+16], r12
mov QWORD PTR [r8+24], r13
mov QWORD PTR [r8+32], r14
mov QWORD PTR [r8+40], r15
mov r14, rdi
mov rdi, r8
mov rax, QWORD PTR [rcx+58]
bswap rax
mov QWORD PTR [rdi+2296], rax
mov rax, QWORD PTR [rcx+50]
bswap rax
mov QWORD PTR [rdi+2304], rax
mov rax, QWORD PTR [rcx+42]
bswap rax
mov QWORD PTR [rdi+2312], rax
mov rax, QWORD PTR [rcx+34]
bswap rax
mov QWORD PTR [rdi+2320], rax
mov rax, QWORD PTR [rcx+26]
bswap rax
mov QWORD PTR [rdi+2328], rax
mov rax, QWORD PTR [rcx+18]
bswap rax
mov QWORD PTR [rdi+2336], rax
mov rax, QWORD PTR [rcx+10]
bswap rax
mov QWORD PTR [rdi+2344], rax
mov rax, QWORD PTR [rcx+2]
bswap rax
mov QWORD PTR [rdi+2352], rax
mov rax, QWORD PTR [rcx]
bswap rax
shr rax, 48
mov QWORD PTR [rdi+2360], rax
mov rax, QWORD PTR [rsi+58]
bswap rax
mov QWORD PTR [rdi+2368], rax
mov rax, QWORD PTR [rsi+50]
bswap rax
mov QWORD PTR [rdi+2376], rax
mov rax, QWORD PTR [rsi+42]
bswap rax
mov QWORD PTR [rdi+2384], rax
mov rax, QWORD PTR [rsi+34]
bswap rax
mov QWORD PTR [rdi+2392], rax
mov rax, QWORD PTR [rsi+26]
bswap rax
mov QWORD PTR [rdi+2400], rax
mov rax, QWORD PTR [rsi+18]
bswap rax
mov QWORD PTR [rdi+2408], rax
mov rax, QWORD PTR [rsi+10]
bswap rax
mov QWORD PTR [rdi+2416], rax
mov rax, QWORD PTR [rsi+2]
bswap rax
mov QWORD PTR [rdi+2424], rax
mov rax, QWORD PTR [rsi]
bswap rax
shr rax, 48
mov QWORD PTR [rdi+2432], rax
mov rax, QWORD PTR [rdx+58]
bswap rax
mov QWORD PTR [rdi+2440], rax
mov rax, QWORD PTR [rdx+50]
bswap rax
mov QWORD PTR [rdi+2448], rax
mov rax, QWORD PTR [rdx+42]
bswap rax
mov QWORD PTR [rdi+2456], rax
mov rax, QWORD PTR [rdx+34]
bswap rax
mov QWORD PTR [rdi+2464], rax
mov rax, QWORD PTR [rdx+26]
bswap rax
mov QWORD PTR [rdi+2472], rax
mov rax, QWORD PTR [rdx+18]
bswap rax
mov QWORD PTR [rdi+2480], rax
mov rax, QWORD PTR [rdx+10]
bswap rax
mov QWORD PTR [rdi+2488], rax
mov rax, QWORD PTR [rdx+2]
bswap rax
mov QWORD PTR [rdi+2496], rax
mov rax, QWORD PTR [rdx]
bswap rax
shr rax, 48
mov QWORD PTR [rdi+2504], rax
mov rax, -1
mov QWORD PTR [rdi+64], rax
mov QWORD PTR [rdi+72], rax
mov QWORD PTR [rdi+80], rax
mov QWORD PTR [rdi+88], rax
mov QWORD PTR [rdi+96], rax
mov QWORD PTR [rdi+104], rax
mov QWORD PTR [rdi+112], rax
mov QWORD PTR [rdi+120], rax
mov eax, 511
mov QWORD PTR [rdi+128], rax
movabs rax, -4940528924288850935
mov QWORD PTR [rdi+136], rax
movabs rax, 4302566813442262958
mov QWORD PTR [rdi+144], rax
movabs rax, 9208736750959699408
mov QWORD PTR [rdi+152], rax
movabs rax, 5874531763869423211
mov QWORD PTR [rdi+160], rax
mov rax, -6
mov QWORD PTR [rdi+168], rax
mov rax, -1
mov QWORD PTR [rdi+176], rax
mov QWORD PTR [rdi+184], rax
mov QWORD PTR [rdi+192], rax
mov eax, 511
mov QWORD PTR [rdi+200], rax
xor eax, eax
mov QWORD PTR [rdi+280], rax
mov QWORD PTR [rdi+288], rax
mov QWORD PTR [rdi+296], rax
mov QWORD PTR [rdi+304], rax
mov QWORD PTR [rdi+312], rax
mov QWORD PTR [rdi+320], rax
mov QWORD PTR [rdi+328], rax
mov QWORD PTR [rdi+336], rax
mov QWORD PTR [rdi+344], rax
mov eax, 1
mov QWORD PTR [rdi+352], rax
xor eax, eax
mov QWORD PTR [rdi+360], rax
mov QWORD PTR [rdi+368], rax
mov QWORD PTR [rdi+376], rax
mov QWORD PTR [rdi+384], rax
mov QWORD PTR [rdi+392], rax
mov QWORD PTR [rdi+400], rax
mov QWORD PTR [rdi+408], rax
mov QWORD PTR [rdi+416], rax
movabs rax, 36028797018963968
mov QWORD PTR [rdi+424], rax
xor eax, eax
mov QWORD PTR [rdi+432], rax
mov QWORD PTR [rdi+440], rax
mov QWORD PTR [rdi+448], rax
mov QWORD PTR [rdi+456], rax
mov QWORD PTR [rdi+464], rax
mov QWORD PTR [rdi+472], rax
mov QWORD PTR [rdi+480], rax
mov QWORD PTR [rdi+488], rax
movabs rax, -108086391056891905
mov QWORD PTR [rdi+496], rax
mov rax, -1
mov QWORD PTR [rdi+504], rax
mov QWORD PTR [rdi+512], rax
mov QWORD PTR [rdi+520], rax
mov QWORD PTR [rdi+528], rax
mov QWORD PTR [rdi+536], rax
mov QWORD PTR [rdi+544], rax
mov QWORD PTR [rdi+552], rax
mov eax, 511
mov QWORD PTR [rdi+560], rax
movabs rax, -9206149359546586475
mov QWORD PTR [rdi+568], rax
movabs rax, 7703098954667325534
mov QWORD PTR [rdi+576], rax
movabs rax, -8444198932957117873
mov QWORD PTR [rdi+584], rax
movabs rax, 4080679219017386654
mov QWORD PTR [rdi+592], rax
movabs rax, -3314326249800548899
mov QWORD PTR [rdi+600], rax
movabs rax, -1327138235749078642
mov QWORD PTR [rdi+608], rax
movabs rax, 7346575694218300576
mov QWORD PTR [rdi+616], rax
movabs rax, 3412575346494654433
mov QWORD PTR [rdi+624], rax
mov eax, 231
mov QWORD PTR [rdi+632], rax
movabs rax, -5534465018312146687
mov QWORD PTR [rdi+640], rax
movabs rax, 5619576712772809438
mov QWORD PTR [rdi+648], rax
movabs rax, 8005610518557668641
mov QWORD PTR [rdi+656], rax
movabs rax, -7746456476338520108
mov QWORD PTR [rdi+664], rax
movabs rax, -2499315621146659924
mov QWORD PTR [rdi+672], rax
movabs rax, -7999496471265827170
mov QWORD PTR [rdi+680], rax
movabs rax, 2399910904520155098
mov QWORD PTR [rdi+688], rax
movabs rax, -1815197603150574886
mov QWORD PTR [rdi+696], rax
mov eax, 116
mov QWORD PTR [rdi+704], rax
movabs rax, 2902022722397546126
mov QWORD PTR [rdi+712], rax
movabs rax, 2325088080057329843
mov QWORD PTR [rdi+720], rax
movabs rax, -5721086412136040095
mov QWORD PTR [rdi+728], rax
movabs rax, 2333612672179754627
mov QWORD PTR [rdi+736], rax
movabs rax, 1606649517559478803
mov QWORD PTR [rdi+744], rax
movabs rax, 3750328465540489011
mov QWORD PTR [rdi+752], rax
movabs rax, -1383596148691055198
mov QWORD PTR [rdi+760], rax
movabs rax, 157139108829216397
mov QWORD PTR [rdi+768], rax
mov eax, 480
mov QWORD PTR [rdi+776], rax
movabs rax, 1404226216438127876
mov QWORD PTR [rdi+784], rax
movabs rax, -646342563601285469
mov QWORD PTR [rdi+792], rax
movabs rax, 1344198287485662207
mov QWORD PTR [rdi+800], rax
movabs rax, -3210469545270092282
mov QWORD PTR [rdi+808], rax
movabs rax, -2491014132492810277
mov QWORD PTR [rdi+816], rax
movabs rax, -3462193604041806274
mov QWORD PTR [rdi+824], rax
movabs rax, 6614782218913277884
mov QWORD PTR [rdi+832], rax
movabs rax, 3282565375810407749
mov QWORD PTR [rdi+840], rax
mov eax, 61
mov QWORD PTR [rdi+848], rax
movabs rax, -324259173170675712
mov QWORD PTR [rdi+856], rax
movabs rax, 2927982029091333069
mov QWORD PTR [rdi+864], rax
movabs rax, 1720978806102766044
mov QWORD PTR [rdi+872], rax
movabs rax, -3873067094995862739
mov QWORD PTR [rdi+880], rax
movabs rax, 204699087262476340
mov QWORD PTR [rdi+888], rax
xor eax, eax
mov QWORD PTR [rdi+896], rax
mov QWORD PTR [rdi+904], rax
mov QWORD PTR [rdi+912], rax
mov QWORD PTR [rdi+920], rax
xor eax, eax
mov QWORD PTR [rdi+1072], rax
mov QWORD PTR [rdi+1080], rax
mov QWORD PTR [rdi+1088], rax
mov QWORD PTR [rdi+1096], rax
mov QWORD PTR [rdi+1104], rax
mov QWORD PTR [rdi+1112], rax
mov QWORD PTR [rdi+1120], rax
mov QWORD PTR [rdi+1128], rax
mov QWORD PTR [rdi+1136], rax
movabs rax, 36028797018963968
mov QWORD PTR [rdi+1144], rax
xor eax, eax
mov QWORD PTR [rdi+1152], rax
mov QWORD PTR [rdi+1160], rax
mov QWORD PTR [rdi+1168], rax
mov QWORD PTR [rdi+1176], rax
mov QWORD PTR [rdi+1184], rax
mov QWORD PTR [rdi+1192], rax
mov QWORD PTR [rdi+1200], rax
mov QWORD PTR [rdi+1208], rax
xor eax, eax
mov QWORD PTR [rdi+1216], rax
mov QWORD PTR [rdi+1224], rax
mov QWORD PTR [rdi+1232], rax
mov QWORD PTR [rdi+1240], rax
mov QWORD PTR [rdi+1248], rax
mov QWORD PTR [rdi+1256], rax
mov QWORD PTR [rdi+1264], rax
mov QWORD PTR [rdi+1272], rax
mov QWORD PTR [rdi+1280], rax
mov rax, -1
mov QWORD PTR [rdi+3232], rax
movq xmm10, r14
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_peer() {
    core::arch::naked_asm!(
        r#"xor eax, eax
mov QWORD PTR [rdi+2872], rax
movabs rax, 70368744177664
mov QWORD PTR [rdi+2880], rax
xor eax, eax
mov QWORD PTR [rdi+2888], rax
mov QWORD PTR [rdi+2896], rax
mov QWORD PTR [rdi+2904], rax
mov QWORD PTR [rdi+2912], rax
mov QWORD PTR [rdi+2920], rax
mov QWORD PTR [rdi+2928], rax
mov QWORD PTR [rdi+2936], rax
movabs rax, -9217631144418712697
mov QWORD PTR [rdi+2944], rax
movabs rax, 8716614342792292383
mov QWORD PTR [rdi+2952], rax
movabs rax, -8963647668888889830
mov QWORD PTR [rdi+2960], rax
movabs rax, -4788688284897388321
mov QWORD PTR [rdi+2968], rax
movabs rax, -1104775416600182967
mov QWORD PTR [rdi+2976], rax
movabs rax, -442379411916359548
mov QWORD PTR [rdi+2984], rax
movabs rax, 8597773255975950730
mov QWORD PTR [rdi+2992], rax
movabs rax, 1137525115498218144
mov QWORD PTR [rdi+3000], rax
mov eax, 77
mov QWORD PTR [rdi+3008], rax
mov rdx, r9
add rdx, 67
mov rax, QWORD PTR [rdx+58]
bswap rax
mov QWORD PTR [rdi+2656], rax
mov rax, QWORD PTR [rdx+50]
bswap rax
mov QWORD PTR [rdi+2664], rax
mov rax, QWORD PTR [rdx+42]
bswap rax
mov QWORD PTR [rdi+2672], rax
mov rax, QWORD PTR [rdx+34]
bswap rax
mov QWORD PTR [rdi+2680], rax
mov rax, QWORD PTR [rdx+26]
bswap rax
mov QWORD PTR [rdi+2688], rax
mov rax, QWORD PTR [rdx+18]
bswap rax
mov QWORD PTR [rdi+2696], rax
mov rax, QWORD PTR [rdx+10]
bswap rax
mov QWORD PTR [rdi+2704], rax
mov rax, QWORD PTR [rdx+2]
bswap rax
mov QWORD PTR [rdi+2712], rax
mov rax, QWORD PTR [rdx]
bswap rax
shr rax, 48
mov QWORD PTR [rdi+2720], rax
movzx edx, BYTE PTR [r9]
xor rdx, 4
cmp rdx, 1
sbb rdx, rdx
mov rax, QWORD PTR [rdi+3232]
and rax, rdx
mov QWORD PTR [rdi+3232], rax
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_check_point_adx() {
    core::arch::naked_asm!(
        r#"mov rdx, QWORD PTR [rdi+2440]
sub rdx, QWORD PTR [rdi+64]
mov rdx, QWORD PTR [rdi+2448]
sbb rdx, QWORD PTR [rdi+72]
mov rdx, QWORD PTR [rdi+2456]
sbb rdx, QWORD PTR [rdi+80]
mov rdx, QWORD PTR [rdi+2464]
sbb rdx, QWORD PTR [rdi+88]
mov rdx, QWORD PTR [rdi+2472]
sbb rdx, QWORD PTR [rdi+96]
mov rdx, QWORD PTR [rdi+2480]
sbb rdx, QWORD PTR [rdi+104]
mov rdx, QWORD PTR [rdi+2488]
sbb rdx, QWORD PTR [rdi+112]
mov rdx, QWORD PTR [rdi+2496]
sbb rdx, QWORD PTR [rdi+120]
mov rdx, QWORD PTR [rdi+2504]
sbb rdx, QWORD PTR [rdi+128]
sbb rax, rax
mov rdx, rax
mov rax, QWORD PTR [rdi+3232]
and rax, rdx
mov QWORD PTR [rdi+3232], rax
mov rdx, QWORD PTR [rdi+2656]
sub rdx, QWORD PTR [rdi+64]
mov rdx, QWORD PTR [rdi+2664]
sbb rdx, QWORD PTR [rdi+72]
mov rdx, QWORD PTR [rdi+2672]
sbb rdx, QWORD PTR [rdi+80]
mov rdx, QWORD PTR [rdi+2680]
sbb rdx, QWORD PTR [rdi+88]
mov rdx, QWORD PTR [rdi+2688]
sbb rdx, QWORD PTR [rdi+96]
mov rdx, QWORD PTR [rdi+2696]
sbb rdx, QWORD PTR [rdi+104]
mov rdx, QWORD PTR [rdi+2704]
sbb rdx, QWORD PTR [rdi+112]
mov rdx, QWORD PTR [rdi+2712]
sbb rdx, QWORD PTR [rdi+120]
mov rdx, QWORD PTR [rdi+2720]
sbb rdx, QWORD PTR [rdi+128]
sbb rax, rax
mov rdx, rax
mov rax, QWORD PTR [rdi+3232]
and rax, rdx
mov QWORD PTR [rdi+3232], rax
mov esi, 2512
mov edx, 2440
mov ecx, 2872
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 2584
mov edx, 2656
mov ecx, 2872
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 2728
mov edx, 2584
mov ecx, 2584
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 3016
mov edx, 2512
mov ecx, 2512
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 3088
mov edx, 3016
mov ecx, 2512
call {c6_vg_p521_mul_mod_p_adx}
mov esi, 3016
mov edx, 496
mov ecx, 2512
call {c6_vg_p521_mul_mod_p_adx}
add rdi, 3088
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, -72
xor eax, eax
cmp rax, -1
adc rsi, QWORD PTR [rdi]
adc r8, QWORD PTR [rdi+8]
adc r9, QWORD PTR [rdi+16]
adc r10, QWORD PTR [rdi+24]
adc r11, QWORD PTR [rdi+32]
adc r12, QWORD PTR [rdi+40]
adc r13, QWORD PTR [rdi+48]
adc r14, QWORD PTR [rdi+56]
adc r15, QWORD PTR [rdi+64]
add rdi, -216
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 2800
add rdi, 2800
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 144
xor eax, eax
cmp rax, -1
adc rsi, QWORD PTR [rdi]
adc r8, QWORD PTR [rdi+8]
adc r9, QWORD PTR [rdi+16]
adc r10, QWORD PTR [rdi+24]
adc r11, QWORD PTR [rdi+32]
adc r12, QWORD PTR [rdi+40]
adc r13, QWORD PTR [rdi+48]
adc r14, QWORD PTR [rdi+56]
adc r15, QWORD PTR [rdi+64]
add rdi, 144
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 3088
add rdi, 2728
mov rsi, QWORD PTR [rdi]
mov r8, QWORD PTR [rdi+8]
mov r9, QWORD PTR [rdi+16]
mov r10, QWORD PTR [rdi+24]
mov r11, QWORD PTR [rdi+32]
mov r12, QWORD PTR [rdi+40]
mov r13, QWORD PTR [rdi+48]
mov r14, QWORD PTR [rdi+56]
mov r15, QWORD PTR [rdi+64]
add rdi, 360
sub rsi, QWORD PTR [rdi]
sbb r8, QWORD PTR [rdi+8]
sbb r9, QWORD PTR [rdi+16]
sbb r10, QWORD PTR [rdi+24]
sbb r11, QWORD PTR [rdi+32]
sbb r12, QWORD PTR [rdi+40]
sbb r13, QWORD PTR [rdi+48]
sbb r14, QWORD PTR [rdi+56]
sbb r15, QWORD PTR [rdi+64]
add r15, 512
add rdi, -72
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
sub rdi, 3016
mov rdx, QWORD PTR [rdi+3016]
or rdx, QWORD PTR [rdi+3024]
or rdx, QWORD PTR [rdi+3032]
or rdx, QWORD PTR [rdi+3040]
or rdx, QWORD PTR [rdi+3048]
or rdx, QWORD PTR [rdi+3056]
or rdx, QWORD PTR [rdi+3064]
or rdx, QWORD PTR [rdi+3072]
or rdx, QWORD PTR [rdi+3080]
cmp rdx, 1
sbb rdx, rdx
mov rax, QWORD PTR [rdi+3232]
and rax, rdx
mov QWORD PTR [rdi+3232], rax
mov rcx, QWORD PTR [rdi+3232]
mov rax, QWORD PTR [rdi+640]
mov rdx, QWORD PTR [rdi+2512]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2800], rax
mov rax, QWORD PTR [rdi+648]
mov rdx, QWORD PTR [rdi+2520]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2808], rax
mov rax, QWORD PTR [rdi+656]
mov rdx, QWORD PTR [rdi+2528]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2816], rax
mov rax, QWORD PTR [rdi+664]
mov rdx, QWORD PTR [rdi+2536]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2824], rax
mov rax, QWORD PTR [rdi+672]
mov rdx, QWORD PTR [rdi+2544]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2832], rax
mov rax, QWORD PTR [rdi+680]
mov rdx, QWORD PTR [rdi+2552]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2840], rax
mov rax, QWORD PTR [rdi+688]
mov rdx, QWORD PTR [rdi+2560]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2848], rax
mov rax, QWORD PTR [rdi+696]
mov rdx, QWORD PTR [rdi+2568]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2856], rax
mov rax, QWORD PTR [rdi+704]
mov rdx, QWORD PTR [rdi+2576]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+2864], rax
mov rax, QWORD PTR [rdi+712]
mov rdx, QWORD PTR [rdi+2584]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3160], rax
mov rax, QWORD PTR [rdi+720]
mov rdx, QWORD PTR [rdi+2592]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3168], rax
mov rax, QWORD PTR [rdi+728]
mov rdx, QWORD PTR [rdi+2600]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3176], rax
mov rax, QWORD PTR [rdi+736]
mov rdx, QWORD PTR [rdi+2608]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3184], rax
mov rax, QWORD PTR [rdi+744]
mov rdx, QWORD PTR [rdi+2616]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3192], rax
mov rax, QWORD PTR [rdi+752]
mov rdx, QWORD PTR [rdi+2624]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3200], rax
mov rax, QWORD PTR [rdi+760]
mov rdx, QWORD PTR [rdi+2632]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3208], rax
mov rax, QWORD PTR [rdi+768]
mov rdx, QWORD PTR [rdi+2640]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3216], rax
mov rax, QWORD PTR [rdi+776]
mov rdx, QWORD PTR [rdi+2648]
xor rdx, rax
and rdx, rcx
xor rax, rdx
mov QWORD PTR [rdi+3224], rax
ret"#,
        c6_vg_p521_mul_mod_p_adx = sym self::c6_vg_p521_mul_mod_p_adx,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_mul_mod_p_adx() {
    core::arch::naked_asm!(
        r#"mov esi, esi
mov edx, edx
mov ecx, ecx
movq xmm0, rbx
movq xmm1, r12
movq xmm2, r13
movq xmm3, r14
movq xmm4, r15
movq xmm5, rsi
mov rbx, rdx
add rbx, rdi
add rcx, rdi
cmp rbx, rcx
je 20f
mov rax, QWORD PTR [rbx]
mov QWORD PTR [rdi+4024], rax
mov rax, QWORD PTR [rbx+8]
mov QWORD PTR [rdi+4032], rax
mov rax, QWORD PTR [rbx+16]
mov QWORD PTR [rdi+4040], rax
mov rax, QWORD PTR [rbx+24]
mov QWORD PTR [rdi+4048], rax
mov rax, QWORD PTR [rbx+32]
mov QWORD PTR [rdi+4056], rax
mov rax, QWORD PTR [rbx+40]
mov QWORD PTR [rdi+4064], rax
mov rax, QWORD PTR [rbx+48]
mov QWORD PTR [rdi+4072], rax
mov rax, QWORD PTR [rbx+56]
mov QWORD PTR [rdi+4080], rax
mov rax, QWORD PTR [rbx+64]
mov QWORD PTR [rdi+4088], rax
mov rbx, rcx
mov rdx, QWORD PTR [rdi+4024]
xor eax, eax
mulx r8, rax, QWORD PTR [rbx]
mov QWORD PTR [rdi+4024], rax
mulx r9, rax, QWORD PTR [rbx+8]
adcx r8, rax
mulx r10, rax, QWORD PTR [rbx+16]
adcx r9, rax
mulx r11, rax, QWORD PTR [rbx+24]
adcx r10, rax
mulx r12, rax, QWORD PTR [rbx+32]
adcx r11, rax
mulx r13, rax, QWORD PTR [rbx+40]
adcx r12, rax
mulx r14, rax, QWORD PTR [rbx+48]
adcx r13, rax
mulx r15, rax, QWORD PTR [rbx+56]
adcx r14, rax
mulx rsi, rax, QWORD PTR [rbx+64]
adcx r15, rax
adc rsi, 0
mov rdx, QWORD PTR [rdi+4032]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r8, rax
adcx r9, rcx
mov QWORD PTR [rdi+4032], r8
mov r8d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox rsi, rax
adcx r8, rcx
mov eax, 0
adox r8, rax
mov rdx, QWORD PTR [rdi+4040]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r9, rax
adcx r10, rcx
mov QWORD PTR [rdi+4040], r9
mov r9d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r8, rax
adcx r9, rcx
mov eax, 0
adox r9, rax
mov rdx, QWORD PTR [rdi+4048]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r10, rax
adcx r11, rcx
mov QWORD PTR [rdi+4048], r10
mov r10d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r9, rax
adcx r10, rcx
mov eax, 0
adox r10, rax
mov rdx, QWORD PTR [rdi+4056]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r11, rax
adcx r12, rcx
mov QWORD PTR [rdi+4056], r11
mov r11d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r10, rax
adcx r11, rcx
mov eax, 0
adox r11, rax
mov rdx, QWORD PTR [rdi+4064]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r12, rax
adcx r13, rcx
mov QWORD PTR [rdi+4064], r12
mov r12d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r11, rax
adcx r12, rcx
mov eax, 0
adox r12, rax
mov rdx, QWORD PTR [rdi+4072]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r13, rax
adcx r14, rcx
mov QWORD PTR [rdi+4072], r13
mov r13d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r12, rax
adcx r13, rcx
mov eax, 0
adox r13, rax
mov rdx, QWORD PTR [rdi+4080]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r14, rax
adcx r15, rcx
mov QWORD PTR [rdi+4080], r14
mov r14d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r13, rax
adcx r14, rcx
mov eax, 0
adox r14, rax
mov rdx, QWORD PTR [rdi+4088]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx]
adox r15, rax
adcx rsi, rcx
mov QWORD PTR [rdi+4088], r15
mov r15d, 0
mulx rcx, rax, QWORD PTR [rbx+8]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+16]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r14, rax
adcx r15, rcx
mov eax, 0
adox r15, rax
mov edx, 512
xor eax, eax
cmp rax, -1
mulx rcx, rax, QWORD PTR [rdi+4024]
adox rax, QWORD PTR [rdi+4088]
mov QWORD PTR [rdi+4088], rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+4048]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+4056]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+4064]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+4072]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4080]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4088]
adox r14, rax
adcx r15, rcx
mov eax, 0
adox r15, rax
jmp 21f
20:
xor eax, eax
mov QWORD PTR [rdi+4024], rax
mov rdx, QWORD PTR [rbx]
mulx r9, r8, QWORD PTR [rbx+8]
mulx r10, rax, QWORD PTR [rbx+16]
adcx r9, rax
mulx r11, rax, QWORD PTR [rbx+24]
adcx r10, rax
mulx r12, rax, QWORD PTR [rbx+32]
adcx r11, rax
mulx r13, rax, QWORD PTR [rbx+40]
adcx r12, rax
mulx r14, rax, QWORD PTR [rbx+48]
adcx r13, rax
mulx r15, rax, QWORD PTR [rbx+56]
adcx r14, rax
mulx rsi, rax, QWORD PTR [rbx+64]
adcx r15, rax
adc rsi, 0
mov QWORD PTR [rdi+4032], r8
xor r8d, r8d
mov rdx, QWORD PTR [rbx+8]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+16]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+24]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox rsi, rax
adcx r8, rcx
mov eax, 0
adox r8, rax
mov QWORD PTR [rdi+4040], r9
xor r9d, r9d
mov rdx, QWORD PTR [rbx+16]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+24]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rbx+32]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r8, rax
adcx r9, rcx
mov eax, 0
adox r9, rax
mov QWORD PTR [rdi+4048], r10
xor r10d, r10d
mov rdx, QWORD PTR [rbx+24]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+32]
adox r14, rax
adcx r15, rcx
mulx rcx, rax, QWORD PTR [rbx+40]
adox r15, rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r9, rax
adcx r10, rcx
mov eax, 0
adox r10, rax
mov QWORD PTR [rdi+4056], r11
xor r11d, r11d
mov rdx, QWORD PTR [rbx+32]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+40]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rbx+48]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r10, rax
adcx r11, rcx
mov eax, 0
adox r11, rax
mov QWORD PTR [rdi+4064], r12
xor r12d, r12d
mov rdx, QWORD PTR [rbx+40]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+48]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rbx+56]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r11, rax
adcx r12, rcx
mov eax, 0
adox r12, rax
mov QWORD PTR [rdi+4072], r13
xor r13d, r13d
mov rdx, QWORD PTR [rbx+48]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+56]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rbx+64]
adox r12, rax
adcx r13, rcx
mov eax, 0
adox r13, rax
mov QWORD PTR [rdi+4080], r14
xor r14d, r14d
mov rdx, QWORD PTR [rbx+56]
xor eax, eax
mulx rcx, rax, QWORD PTR [rbx+64]
adox r13, rax
adcx r14, rcx
mov eax, 0
adox r14, rax
mov QWORD PTR [rdi+4088], r15
xor r15d, r15d
xor eax, eax
mov rdx, QWORD PTR [rbx]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4024]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4024], rdx
mov rdx, QWORD PTR [rdi+4032]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4032], rdx
mov rdx, QWORD PTR [rbx+8]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4040]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4040], rdx
mov rdx, QWORD PTR [rdi+4048]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4048], rdx
mov rdx, QWORD PTR [rbx+16]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4056]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4056], rdx
mov rdx, QWORD PTR [rdi+4064]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4064], rdx
mov rdx, QWORD PTR [rbx+24]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4072]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4072], rdx
mov rdx, QWORD PTR [rdi+4080]
adcx rdx, rdx
adox rdx, rcx
mov QWORD PTR [rdi+4080], rdx
mov rdx, QWORD PTR [rbx+32]
mulx rcx, rax, rdx
mov rdx, QWORD PTR [rdi+4088]
adcx rdx, rdx
adox rdx, rax
mov QWORD PTR [rdi+4088], rdx
adcx rsi, rsi
adox rsi, rcx
mov rdx, QWORD PTR [rbx+40]
mulx rcx, rax, rdx
adcx r8, r8
adox r8, rax
adcx r9, r9
adox r9, rcx
mov rdx, QWORD PTR [rbx+48]
mulx rcx, rax, rdx
adcx r10, r10
adox r10, rax
adcx r11, r11
adox r11, rcx
mov rdx, QWORD PTR [rbx+56]
mulx rcx, rax, rdx
adcx r12, r12
adox r12, rax
adcx r13, r13
adox r13, rcx
mov rdx, QWORD PTR [rbx+64]
mulx rcx, rax, rdx
adcx r14, r14
adox r14, rax
adcx r15, r15
adox r15, rcx
mov edx, 512
xor eax, eax
cmp rax, -1
mulx rcx, rax, QWORD PTR [rdi+4024]
adox rax, QWORD PTR [rdi+4088]
mov QWORD PTR [rdi+4088], rax
adcx rsi, rcx
mulx rcx, rax, QWORD PTR [rdi+4032]
adox rsi, rax
adcx r8, rcx
mulx rcx, rax, QWORD PTR [rdi+4040]
adox r8, rax
adcx r9, rcx
mulx rcx, rax, QWORD PTR [rdi+4048]
adox r9, rax
adcx r10, rcx
mulx rcx, rax, QWORD PTR [rdi+4056]
adox r10, rax
adcx r11, rcx
mulx rcx, rax, QWORD PTR [rdi+4064]
adox r11, rax
adcx r12, rcx
mulx rcx, rax, QWORD PTR [rdi+4072]
adox r12, rax
adcx r13, rcx
mulx rcx, rax, QWORD PTR [rdi+4080]
adox r13, rax
adcx r14, rcx
mulx rcx, rax, QWORD PTR [rdi+4088]
adox r14, rax
adcx r15, rcx
mov eax, 0
adox r15, rax
21:
movq rax, xmm5
add rdi, rax
mov rax, r15
shr rax, 9
xor rax, 1
sub rsi, rax
sbb r8, 0
sbb r9, 0
sbb r10, 0
sbb r11, 0
sbb r12, 0
sbb r13, 0
sbb r14, 0
sbb r15, 0
and r15, 511
mov QWORD PTR [rdi], rsi
mov QWORD PTR [rdi+8], r8
mov QWORD PTR [rdi+16], r9
mov QWORD PTR [rdi+24], r10
mov QWORD PTR [rdi+32], r11
mov QWORD PTR [rdi+40], r12
mov QWORD PTR [rdi+48], r13
mov QWORD PTR [rdi+56], r14
mov QWORD PTR [rdi+64], r15
movq rax, xmm5
sub rdi, rax
movq rbx, xmm0
movq r12, xmm1
movq r13, xmm2
movq r14, xmm3
movq r15, xmm4
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_limbs_ifma() {
    core::arch::naked_asm!(
        r#"movq rsi, xmm10
mov r10, rdi
add r10, 2440
mov rcx, rdi
mov rdx, rdi
mov r8d, 4
20:
mov rax, QWORD PTR [rcx+1704]
shl rax, 16
shr rax, 16
mov QWORD PTR [rdx+3328], rax
mov rax, QWORD PTR [rcx+1710]
shl rax, 17
shr rax, 17
mov QWORD PTR [rdx+3360], rax
mov rax, QWORD PTR [rcx+1715]
shl rax, 9
shr rax, 16
mov QWORD PTR [rdx+3392], rax
mov rax, QWORD PTR [rcx+1721]
shl rax, 10
shr rax, 17
mov QWORD PTR [rdx+3424], rax
mov rax, QWORD PTR [rcx+1727]
shl rax, 11
shr rax, 17
mov QWORD PTR [rdx+3456], rax
mov rax, QWORD PTR [rcx+1733]
shl rax, 11
shr rax, 16
mov QWORD PTR [rdx+3488], rax
mov rax, QWORD PTR [rcx+1739]
shl rax, 12
shr rax, 17
mov QWORD PTR [rdx+3520], rax
mov rax, QWORD PTR [rcx+1745]
shl rax, 13
shr rax, 17
mov QWORD PTR [rdx+3552], rax
mov rax, QWORD PTR [rcx+1751]
shl rax, 13
shr rax, 16
mov QWORD PTR [rdx+3584], rax
mov rax, QWORD PTR [rcx+1757]
shl rax, 14
shr rax, 17
mov QWORD PTR [rdx+3616], rax
mov rax, QWORD PTR [rcx+1763]
shl rax, 15
shr rax, 17
mov QWORD PTR [rdx+3648], rax
add rcx, 72
add rdx, 8
sub r8, 1
jne 20b
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_mul_ca_cb_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm0, 48
vpandq ymm0, ymm0, ymm28
vpsrlq ymm31, ymm1, 47
vpandq ymm1, ymm1, ymm29
vpaddq ymm1, ymm1, ymm30
vpsrlq ymm30, ymm2, 48
vpandq ymm2, ymm2, ymm28
vpaddq ymm2, ymm2, ymm31
vpsrlq ymm31, ymm3, 47
vpandq ymm3, ymm3, ymm29
vpaddq ymm3, ymm3, ymm30
vpsrlq ymm30, ymm4, 47
vpandq ymm4, ymm4, ymm29
vpaddq ymm4, ymm4, ymm31
vpsrlq ymm31, ymm5, 48
vpandq ymm5, ymm5, ymm28
vpaddq ymm5, ymm5, ymm30
vpsrlq ymm30, ymm6, 47
vpandq ymm6, ymm6, ymm29
vpaddq ymm6, ymm6, ymm31
vpsrlq ymm31, ymm7, 47
vpandq ymm7, ymm7, ymm29
vpaddq ymm7, ymm7, ymm30
vpsrlq ymm30, ymm8, 48
vpandq ymm8, ymm8, ymm28
vpaddq ymm8, ymm8, ymm31
vpsrlq ymm31, ymm9, 47
vpandq ymm9, ymm9, ymm29
vpaddq ymm9, ymm9, ymm30
vpsrlq ymm30, ymm10, 47
vpandq ymm10, ymm10, ymm29
vpaddq ymm10, ymm10, ymm31
vpaddq ymm0, ymm0, ymm30
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm11, 48
vpandq ymm11, ymm11, ymm28
vpsrlq ymm31, ymm12, 47
vpandq ymm12, ymm12, ymm29
vpaddq ymm12, ymm12, ymm30
vpsrlq ymm30, ymm13, 48
vpandq ymm13, ymm13, ymm28
vpaddq ymm13, ymm13, ymm31
vpsrlq ymm31, ymm14, 47
vpandq ymm14, ymm14, ymm29
vpaddq ymm14, ymm14, ymm30
vpsrlq ymm30, ymm15, 47
vpandq ymm15, ymm15, ymm29
vpaddq ymm15, ymm15, ymm31
vpsrlq ymm31, ymm16, 48
vpandq ymm16, ymm16, ymm28
vpaddq ymm16, ymm16, ymm30
vpsrlq ymm30, ymm17, 47
vpandq ymm17, ymm17, ymm29
vpaddq ymm17, ymm17, ymm31
vpsrlq ymm31, ymm18, 47
vpandq ymm18, ymm18, ymm29
vpaddq ymm18, ymm18, ymm30
vpsrlq ymm30, ymm19, 48
vpandq ymm19, ymm19, ymm28
vpaddq ymm19, ymm19, ymm31
vpsrlq ymm31, ymm20, 47
vpandq ymm20, ymm20, ymm29
vpaddq ymm20, ymm20, ymm30
vpsrlq ymm30, ymm21, 47
vpandq ymm21, ymm21, ymm29
vpaddq ymm21, ymm21, ymm31
vpaddq ymm11, ymm11, ymm30
call {c6_vg_p521_mulk_ifma}
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret"#,
        c6_vg_p521_mulk_ifma = sym self::c6_vg_p521_mulk_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_mulk_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm11, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm19, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10+64]
vpaddq ymm29, ymm16, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+96]
vpaddq ymm28, ymm13, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10+128]
vpaddq ymm27, ymm21, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10+160]
vpaddq ymm26, ymm18, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+128]
vpaddq ymm25, ymm15, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10+192]
vpaddq ymm24, ymm12, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10+224]
vpaddq ymm23, ymm20, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+256]
vpaddq ymm22, ymm17, ymm22
vmovdqu64 ymm21, YMMWORD PTR [r10+288]
vpaddq ymm21, ymm14, ymm21
vmovdqu64 ymm20, YMMWORD PTR [r10+320]
vmovdqu64 ymm19, YMMWORD PTR [r10+320]
vmovdqu64 ymm18, YMMWORD PTR [r10+320]
vmovdqu64 ymm17, YMMWORD PTR [r10+352]
vmovdqu64 ymm16, YMMWORD PTR [r10+352]
vmovdqu64 ymm15, YMMWORD PTR [r10+352]
vpaddq ymm14, ymm3, ymm3
vpaddq ymm13, ymm1, ymm1
vpaddq ymm12, ymm14, ymm13
vpsubq ymm11, ymm27, ymm21
vpmadd52luq ymm20, ymm12, ymm11
vmovdqu64 YMMWORD PTR [rdi+4736], ymm13
vpxorq ymm13, ymm13, ymm13
vpmadd52huq ymm13, ymm12, ymm11
vpmadd52luq ymm19, ymm12, ymm26
vmovdqu64 YMMWORD PTR [rdi+4768], ymm21
vpxorq ymm21, ymm21, ymm21
vpmadd52huq ymm21, ymm12, ymm26
vpaddq ymm12, ymm9, ymm5
vmovdqu64 YMMWORD PTR [rdi+4800], ymm3
vpsubq ymm3, ymm31, ymm28
vpmadd52luq ymm15, ymm12, ymm3
vmovdqu64 YMMWORD PTR [rdi+4832], ymm2
vpxorq ymm2, ymm2, ymm2
vpmadd52huq ymm2, ymm12, ymm3
vmovdqu64 YMMWORD PTR [rdi+4864], ymm12
vpaddq ymm12, ymm6, ymm6
vmovdqu64 YMMWORD PTR [rdi+4896], ymm6
vpaddq ymm6, ymm8, ymm12
vmovdqu64 YMMWORD PTR [rdi+4928], ymm25
vpsubq ymm25, ymm28, ymm22
vpmadd52luq ymm19, ymm6, ymm25
vpmadd52huq ymm21, ymm6, ymm25
vpmadd52luq ymm18, ymm6, ymm11
vmovdqu64 YMMWORD PTR [rdi+4960], ymm28
vpxorq ymm28, ymm28, ymm28
vpmadd52huq ymm28, ymm6, ymm11
vpaddq ymm1, ymm1, ymm8
vpmadd52luq ymm16, ymm1, ymm3
vmovdqu64 YMMWORD PTR [rdi+4992], ymm6
vpxorq ymm6, ymm6, ymm6
vpmadd52huq ymm6, ymm1, ymm3
vmovdqu64 YMMWORD PTR [rdi+5024], ymm22
vpsubq ymm22, ymm30, ymm27
vpmadd52luq ymm15, ymm1, ymm22
vpmadd52huq ymm2, ymm1, ymm22
vpaddq ymm9, ymm9, ymm9
vmovdqu64 YMMWORD PTR [rdi+5056], ymm27
vpaddq ymm27, ymm0, ymm9
vpmadd52luq ymm20, ymm27, ymm25
vpmadd52huq ymm13, ymm27, ymm25
vpmadd52luq ymm19, ymm27, ymm11
vpmadd52huq ymm21, ymm27, ymm11
vpmadd52luq ymm18, ymm27, ymm26
vpmadd52huq ymm28, ymm27, ymm26
vpaddq ymm27, ymm4, ymm0
vpmadd52luq ymm17, ymm27, ymm3
vmovdqu64 YMMWORD PTR [rdi+5088], ymm1
vpxorq ymm1, ymm1, ymm1
vpmadd52huq ymm1, ymm27, ymm3
vpmadd52luq ymm16, ymm27, ymm22
vpmadd52huq ymm6, ymm27, ymm22
vpsubq ymm3, ymm29, ymm26
vpmadd52luq ymm15, ymm27, ymm3
vpmadd52huq ymm2, ymm27, ymm3
vpaddq ymm4, ymm4, ymm4
vmovdqu64 YMMWORD PTR [rdi+5120], ymm27
vpaddq ymm27, ymm12, ymm4
vpmadd52luq ymm20, ymm27, ymm26
vpmadd52huq ymm13, ymm27, ymm26
vpaddq ymm27, ymm7, ymm14
vpmadd52luq ymm17, ymm27, ymm22
vpmadd52huq ymm1, ymm27, ymm22
vpmadd52luq ymm16, ymm27, ymm3
vpmadd52huq ymm6, ymm27, ymm3
vpaddq ymm22, ymm5, ymm14
vpmadd52luq ymm18, ymm22, ymm25
vpmadd52huq ymm28, ymm22, ymm25
vmovdqu64 YMMWORD PTR [rdi+5152], ymm9
vpaddq ymm9, ymm10, ymm12
vpmadd52luq ymm17, ymm9, ymm3
vpmadd52huq ymm1, ymm9, ymm3
vpsubq ymm3, ymm29, ymm23
vmovdqu64 YMMWORD PTR [rdi+5184], ymm29
vpsubq ymm29, ymm3, ymm26
vmovdqu64 YMMWORD PTR [rdi+5216], ymm26
vmovdqa64 ymm26, ymm20
vpmadd52luq ymm26, ymm12, ymm29
vmovdqu64 YMMWORD PTR [rdi+5248], ymm9
vmovdqa64 ymm9, ymm13
vpmadd52huq ymm9, ymm12, ymm29
vpsubq ymm12, ymm30, ymm24
vpsubq ymm11, ymm12, ymm11
vpmadd52luq ymm26, ymm14, ymm11
vpmadd52huq ymm9, ymm14, ymm11
vmovdqu64 YMMWORD PTR [rdi+5280], ymm30
vmovdqa64 ymm30, ymm19
vpmadd52luq ymm30, ymm14, ymm29
vmovdqu64 YMMWORD PTR [rdi+5312], ymm27
vmovdqa64 ymm27, ymm21
vpmadd52huq ymm27, ymm14, ymm29
vmovdqu64 ymm14, YMMWORD PTR [rdi+4928]
vmovdqu64 YMMWORD PTR [rdi+5344], ymm4
vpsubq ymm4, ymm31, ymm14
vpsubq ymm25, ymm4, ymm25
vpmadd52luq ymm26, ymm0, ymm25
vpmadd52huq ymm9, ymm0, ymm25
vpmadd52luq ymm30, ymm0, ymm11
vpmadd52huq ymm27, ymm0, ymm11
vmovdqu64 YMMWORD PTR [rdi+5376], ymm31
vmovdqa64 ymm31, ymm18
vpmadd52luq ymm31, ymm0, ymm29
vmovdqu64 YMMWORD PTR [rdi+5408], ymm22
vmovdqa64 ymm22, ymm28
vpmadd52huq ymm22, ymm0, ymm29
vpmadd52luq ymm30, ymm8, ymm25
vpmadd52huq ymm27, ymm8, ymm25
vpmadd52luq ymm31, ymm8, ymm11
vpmadd52huq ymm22, ymm8, ymm11
vpmadd52luq ymm31, ymm5, ymm25
vpmadd52huq ymm22, ymm5, ymm25
vpsubq ymm29, ymm17, ymm26
vpsubq ymm25, ymm1, ymm9
vpsubq ymm17, ymm16, ymm30
vpsubq ymm16, ymm6, ymm27
vpsubq ymm15, ymm15, ymm31
vpsubq ymm11, ymm2, ymm22
vmovdqu64 ymm6, YMMWORD PTR [rdi+4896]
vmovdqu64 ymm2, YMMWORD PTR [rdi+4832]
vpaddq ymm6, ymm6, ymm2
vpaddq ymm1, ymm6, ymm6
vpmadd52luq ymm26, ymm1, ymm23
vpmadd52huq ymm9, ymm1, ymm23
vmovdqu64 YMMWORD PTR [rdi+4896], ymm25
vpaddq ymm25, ymm2, ymm0
vpmadd52luq ymm20, ymm25, ymm4
vpmadd52huq ymm13, ymm25, ymm4
vpmadd52luq ymm19, ymm25, ymm12
vpmadd52huq ymm21, ymm25, ymm12
vpmadd52luq ymm18, ymm25, ymm3
vpmadd52huq ymm28, ymm25, ymm3
vmovdqu64 ymm25, YMMWORD PTR [rdi+4800]
vpaddq ymm25, ymm25, ymm10
vmovdqu64 YMMWORD PTR [rdi+4800], ymm29
vpaddq ymm29, ymm25, ymm25
vmovdqu64 YMMWORD PTR [rdi+5440], ymm6
vmovdqu64 ymm6, YMMWORD PTR [rdi+4768]
vmovdqu64 YMMWORD PTR [rdi+5472], ymm16
vpsubq ymm16, ymm24, ymm6
vpmadd52luq ymm26, ymm29, ymm16
vpmadd52huq ymm9, ymm29, ymm16
vpmadd52luq ymm30, ymm29, ymm23
vpmadd52huq ymm27, ymm29, ymm23
vpaddq ymm10, ymm10, ymm8
vpmadd52luq ymm19, ymm10, ymm4
vpmadd52huq ymm21, ymm10, ymm4
vpmadd52luq ymm18, ymm10, ymm12
vpmadd52huq ymm28, ymm10, ymm12
vpaddq ymm10, ymm7, ymm7
vpaddq ymm10, ymm0, ymm10
vmovdqu64 ymm0, YMMWORD PTR [rdi+5024]
vmovdqu64 YMMWORD PTR [rdi+5504], ymm17
vpsubq ymm17, ymm14, ymm0
vpmadd52luq ymm26, ymm10, ymm17
vpmadd52huq ymm9, ymm10, ymm17
vpmadd52luq ymm30, ymm10, ymm16
vpmadd52huq ymm27, ymm10, ymm16
vpmadd52luq ymm31, ymm10, ymm23
vpmadd52huq ymm22, ymm10, ymm23
vpmadd52luq ymm20, ymm12, YMMWORD PTR [rdi+5408]
vpmadd52huq ymm13, ymm12, YMMWORD PTR [rdi+5408]
vpmadd52luq ymm19, ymm3, YMMWORD PTR [rdi+5408]
vpmadd52huq ymm21, ymm3, YMMWORD PTR [rdi+5408]
vmovdqu64 ymm12, YMMWORD PTR [rdi+5344]
vpaddq ymm12, ymm8, ymm12
vpmadd52luq ymm30, ymm12, ymm17
vpmadd52huq ymm27, ymm12, ymm17
vpmadd52luq ymm31, ymm12, ymm16
vpmadd52huq ymm22, ymm12, ymm16
vpaddq ymm16, ymm7, ymm5
vpmadd52luq ymm18, ymm16, ymm4
vpmadd52huq ymm28, ymm16, ymm4
vmovdqu64 ymm16, YMMWORD PTR [rdi+4736]
vpaddq ymm16, ymm5, ymm16
vpmadd52luq ymm31, ymm16, ymm17
vpmadd52huq ymm22, ymm16, ymm17
vpmadd52luq ymm20, ymm3, YMMWORD PTR [rdi+4992]
vpmadd52huq ymm13, ymm3, YMMWORD PTR [rdi+4992]
vmovdqu64 ymm17, YMMWORD PTR [r10+384]
vmovdqu64 ymm8, YMMWORD PTR [r10+384]
vpsubq ymm18, ymm18, ymm31
vpsubq ymm28, ymm28, ymm22
vmovdqu64 ymm7, YMMWORD PTR [r10+416]
vpaddq ymm7, ymm18, ymm7
vmovdqu64 ymm18, YMMWORD PTR [rdi+5312]
vpaddq ymm5, ymm18, ymm16
vpmadd52luq ymm7, ymm5, ymm14
vpmadd52huq ymm28, ymm5, ymm14
vmovdqu64 ymm4, YMMWORD PTR [rdi+5248]
vpaddq ymm3, ymm4, ymm12
vpmadd52luq ymm7, ymm3, ymm24
vpmadd52huq ymm28, ymm3, ymm24
vmovdqu64 YMMWORD PTR [rdi+4992], ymm22
vmovdqu64 ymm22, YMMWORD PTR [rdi+5152]
vpaddq ymm22, ymm2, ymm22
vpaddq ymm2, ymm22, ymm10
vpmadd52luq ymm7, ymm2, ymm23
vpmadd52huq ymm28, ymm2, ymm23
vpaddq ymm12, ymm12, ymm1
vmovdqa64 ymm1, ymm30
vpmadd52luq ymm1, ymm12, ymm0
vmovdqu64 YMMWORD PTR [rdi+5152], ymm7
vmovdqa64 ymm7, ymm27
vpmadd52huq ymm7, ymm12, ymm0
vmovdqu64 YMMWORD PTR [rdi+4832], ymm28
vmovdqu64 ymm28, YMMWORD PTR [rdi+4864]
vmovdqu64 YMMWORD PTR [rdi+4736], ymm31
vpaddq ymm31, ymm28, ymm28
vpaddq ymm31, ymm10, ymm31
vpmadd52luq ymm1, ymm31, ymm6
vpmadd52huq ymm7, ymm31, ymm6
vpaddq ymm28, ymm28, ymm18
vpmadd52luq ymm15, ymm28, YMMWORD PTR [rdi+4960]
vpmadd52huq ymm11, ymm28, YMMWORD PTR [rdi+4960]
vmovdqu64 ymm18, YMMWORD PTR [rdi+5088]
vpaddq ymm10, ymm18, ymm4
vpmadd52luq ymm15, ymm10, YMMWORD PTR [rdi+5056]
vpmadd52huq ymm11, ymm10, YMMWORD PTR [rdi+5056]
vmovdqu64 ymm4, YMMWORD PTR [rdi+5120]
vpaddq ymm22, ymm4, ymm22
vpmadd52luq ymm15, ymm22, YMMWORD PTR [rdi+5216]
vpmadd52huq ymm11, ymm22, YMMWORD PTR [rdi+5216]
vpsubq ymm30, ymm19, ymm30
vpsubq ymm27, ymm21, ymm27
vmovdqu64 YMMWORD PTR [rdi+5248], ymm15
vmovdqu64 ymm15, YMMWORD PTR [r10+416]
vpaddq ymm15, ymm30, ymm15
vpmadd52luq ymm15, ymm3, ymm14
vpmadd52huq ymm27, ymm3, ymm14
vpmadd52luq ymm15, ymm2, ymm24
vpmadd52huq ymm27, ymm2, ymm24
vpaddq ymm30, ymm16, ymm29
vpmadd52luq ymm15, ymm30, ymm23
vpmadd52huq ymm27, ymm30, ymm23
vmovdqa64 ymm29, ymm26
vpmadd52luq ymm29, ymm31, ymm0
vmovdqa64 ymm16, ymm9
vpmadd52huq ymm16, ymm31, ymm0
vpaddq ymm31, ymm25, ymm18
vpaddq ymm25, ymm31, ymm31
vpmadd52luq ymm29, ymm25, ymm6
vpmadd52huq ymm16, ymm25, ymm6
vpsubq ymm25, ymm8, ymm19
vpxorq ymm19, ymm19, ymm19
vpsubq ymm21, ymm19, ymm21
vmovdqu64 ymm19, YMMWORD PTR [rdi+5504]
vpsubq ymm25, ymm25, ymm19
vmovdqu64 ymm18, YMMWORD PTR [rdi+5472]
vpsubq ymm21, ymm21, ymm18
vpmadd52luq ymm19, ymm10, YMMWORD PTR [rdi+4960]
vpmadd52huq ymm18, ymm10, YMMWORD PTR [rdi+4960]
vpmadd52luq ymm19, ymm22, YMMWORD PTR [rdi+5056]
vpmadd52huq ymm18, ymm22, YMMWORD PTR [rdi+5056]
vpmadd52luq ymm19, ymm5, YMMWORD PTR [rdi+5216]
vpmadd52huq ymm18, ymm5, YMMWORD PTR [rdi+5216]
vpsubq ymm26, ymm20, ymm26
vpsubq ymm9, ymm13, ymm9
vmovdqu64 ymm8, YMMWORD PTR [r10+320]
vpaddq ymm8, ymm26, ymm8
vpmadd52luq ymm8, ymm2, ymm14
vpmadd52huq ymm9, ymm2, ymm14
vpmadd52luq ymm8, ymm30, ymm24
vpmadd52huq ymm9, ymm30, ymm24
vpmadd52luq ymm8, ymm12, ymm23
vpmadd52huq ymm9, ymm12, ymm23
vpmadd52luq ymm25, ymm31, YMMWORD PTR [rdi+5376]
vpmadd52huq ymm21, ymm31, YMMWORD PTR [rdi+5376]
vmovdqu64 ymm31, YMMWORD PTR [rdi+5440]
vpaddq ymm31, ymm31, ymm4
vpmadd52luq ymm25, ymm31, YMMWORD PTR [rdi+5280]
vpmadd52huq ymm21, ymm31, YMMWORD PTR [rdi+5280]
vpmadd52luq ymm25, ymm28, YMMWORD PTR [rdi+5184]
vpmadd52huq ymm21, ymm28, YMMWORD PTR [rdi+5184]
vpsubq ymm26, ymm17, ymm20
vpxorq ymm24, ymm24, ymm24
vpsubq ymm24, ymm24, ymm13
vmovdqu64 ymm23, YMMWORD PTR [rdi+4800]
vpsubq ymm26, ymm26, ymm23
vmovdqu64 ymm20, YMMWORD PTR [rdi+4896]
vpsubq ymm24, ymm24, ymm20
vpmadd52luq ymm23, ymm22, YMMWORD PTR [rdi+4960]
vpmadd52huq ymm20, ymm22, YMMWORD PTR [rdi+4960]
vpmadd52luq ymm23, ymm5, YMMWORD PTR [rdi+5056]
vpmadd52huq ymm20, ymm5, YMMWORD PTR [rdi+5056]
vpmadd52luq ymm23, ymm3, YMMWORD PTR [rdi+5216]
vpmadd52huq ymm20, ymm3, YMMWORD PTR [rdi+5216]
vmovdqu64 ymm22, YMMWORD PTR [rdi+4736]
vpmadd52luq ymm22, ymm30, ymm0
vmovdqu64 ymm17, YMMWORD PTR [rdi+4992]
vpmadd52huq ymm17, ymm30, ymm0
vpmadd52luq ymm22, ymm12, ymm6
vpmadd52huq ymm17, ymm12, ymm6
vpmadd52luq ymm26, ymm31, YMMWORD PTR [rdi+5376]
vpmadd52huq ymm24, ymm31, YMMWORD PTR [rdi+5376]
vpmadd52luq ymm26, ymm28, YMMWORD PTR [rdi+5280]
vpmadd52huq ymm24, ymm28, YMMWORD PTR [rdi+5280]
vpmadd52luq ymm26, ymm10, YMMWORD PTR [rdi+5184]
vpmadd52huq ymm24, ymm10, YMMWORD PTR [rdi+5184]
vpsllq ymm31, ymm27, 5
vpaddq ymm31, ymm29, ymm31
vmovdqu64 ymm30, YMMWORD PTR [rdi+4832]
vpsllq ymm30, ymm30, 5
vpaddq ymm30, ymm1, ymm30
vpsllq ymm29, ymm20, 5
vpaddq ymm29, ymm22, ymm29
vpsllq ymm28, ymm18, 5
vpaddq ymm28, ymm8, ymm28
vpsllq ymm27, ymm11, 5
vpaddq ymm27, ymm15, ymm27
vpsllq ymm24, ymm24, 5
vmovdqu64 ymm22, YMMWORD PTR [rdi+5152]
vpaddq ymm24, ymm22, ymm24
vpsllq ymm22, ymm21, 5
vpaddq ymm23, ymm23, ymm22
vpsllq ymm22, ymm16, 4
vpaddq ymm22, ymm19, ymm22
vpsllq ymm21, ymm7, 4
vmovdqu64 ymm20, YMMWORD PTR [rdi+5248]
vpaddq ymm21, ymm20, ymm21
vpsllq ymm20, ymm17, 4
vpaddq ymm26, ymm26, ymm20
vpsllq ymm20, ymm9, 4
vpaddq ymm25, ymm25, ymm20
vmovdqu64 ymm20, YMMWORD PTR [r10+448]
vpandq ymm20, ymm31, ymm20
vpsrlq ymm19, ymm27, 47
vpaddq ymm0, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [r10+448]
vpandq ymm20, ymm30, ymm20
vpsrlq ymm19, ymm24, 47
vpaddq ymm8, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [r10+448]
vpandq ymm20, ymm29, ymm20
vpsrlq ymm19, ymm23, 47
vpaddq ymm5, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [r10+448]
vpandq ymm20, ymm28, ymm20
vpsrlq ymm19, ymm22, 47
vpaddq ymm2, ymm20, ymm19
vmovdqu64 ymm20, YMMWORD PTR [r10+160]
vpandq ymm20, ymm27, ymm20
vpsrlq ymm27, ymm21, 47
vpaddq ymm10, ymm20, ymm27
vmovdqu64 ymm27, YMMWORD PTR [r10+160]
vpandq ymm27, ymm24, ymm27
vpsrlq ymm24, ymm26, 47
vpaddq ymm7, ymm27, ymm24
vmovdqu64 ymm27, YMMWORD PTR [r10+160]
vpandq ymm27, ymm23, ymm27
vpsrlq ymm24, ymm25, 47
vpaddq ymm4, ymm27, ymm24
vmovdqu64 ymm27, YMMWORD PTR [r10+160]
vpandq ymm27, ymm22, ymm27
vpsrlq ymm31, ymm31, 48
vpaddq ymm1, ymm27, ymm31
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vpandq ymm31, ymm21, ymm31
vpsrlq ymm30, ymm30, 48
vpaddq ymm9, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vpandq ymm31, ymm26, ymm31
vpsrlq ymm30, ymm29, 48
vpaddq ymm6, ymm31, ymm30
vmovdqu64 ymm31, YMMWORD PTR [r10+160]
vpandq ymm31, ymm25, ymm31
vpsrlq ymm30, ymm28, 48
vpaddq ymm3, ymm31, ymm30
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_mul_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
call {c6_vg_p521_mulk_ifma}
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret"#,
        c6_vg_p521_mulk_ifma = sym self::c6_vg_p521_mulk_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_carry_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm0, 48
vpandq ymm0, ymm0, ymm28
vpsrlq ymm31, ymm1, 47
vpandq ymm1, ymm1, ymm29
vpaddq ymm1, ymm1, ymm30
vpsrlq ymm30, ymm2, 48
vpandq ymm2, ymm2, ymm28
vpaddq ymm2, ymm2, ymm31
vpsrlq ymm31, ymm3, 47
vpandq ymm3, ymm3, ymm29
vpaddq ymm3, ymm3, ymm30
vpsrlq ymm30, ymm4, 47
vpandq ymm4, ymm4, ymm29
vpaddq ymm4, ymm4, ymm31
vpsrlq ymm31, ymm5, 48
vpandq ymm5, ymm5, ymm28
vpaddq ymm5, ymm5, ymm30
vpsrlq ymm30, ymm6, 47
vpandq ymm6, ymm6, ymm29
vpaddq ymm6, ymm6, ymm31
vpsrlq ymm31, ymm7, 47
vpandq ymm7, ymm7, ymm29
vpaddq ymm7, ymm7, ymm30
vpsrlq ymm30, ymm8, 48
vpandq ymm8, ymm8, ymm28
vpaddq ymm8, ymm8, ymm31
vpsrlq ymm31, ymm9, 47
vpandq ymm9, ymm9, ymm29
vpaddq ymm9, ymm9, ymm30
vpsrlq ymm30, ymm10, 47
vpandq ymm10, ymm10, ymm29
vpaddq ymm10, ymm10, ymm31
vpaddq ymm0, ymm0, ymm30
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_plane_dbl_ifma() {
    core::arch::naked_asm!(
        r#"mov eax, 5
kmovw k6, eax
vmovdqu64 ymm0, YMMWORD PTR [rdi+7648]
vpaddq ymm0 {{k6}}, ymm0, QWORD PTR [rdi+4056]{{1to4}}
vpsubq ymm0 {{k6}}, ymm0, QWORD PTR [rdi+4032]{{1to4}}
vpsubq ymm0 {{k2}}, ymm0, QWORD PTR [rdi+4048]{{1to4}}
vpaddq ymm0 {{k3}}, ymm0, QWORD PTR [rdi+4032]{{1to4}}
vpaddq ymm0 {{k5}}, ymm0, QWORD PTR [rdi+4048]{{1to4}}
vmovdqu64 ymm1, YMMWORD PTR [rdi+7680]
vpaddq ymm1 {{k6}}, ymm1, QWORD PTR [rdi+4088]{{1to4}}
vpsubq ymm1 {{k6}}, ymm1, QWORD PTR [rdi+4064]{{1to4}}
vpsubq ymm1 {{k2}}, ymm1, QWORD PTR [rdi+4080]{{1to4}}
vpaddq ymm1 {{k3}}, ymm1, QWORD PTR [rdi+4064]{{1to4}}
vpaddq ymm1 {{k5}}, ymm1, QWORD PTR [rdi+4080]{{1to4}}
vmovdqu64 ymm2, YMMWORD PTR [rdi+7712]
vpaddq ymm2 {{k6}}, ymm2, QWORD PTR [rdi+4120]{{1to4}}
vpsubq ymm2 {{k6}}, ymm2, QWORD PTR [rdi+4096]{{1to4}}
vpsubq ymm2 {{k2}}, ymm2, QWORD PTR [rdi+4112]{{1to4}}
vpaddq ymm2 {{k3}}, ymm2, QWORD PTR [rdi+4096]{{1to4}}
vpaddq ymm2 {{k5}}, ymm2, QWORD PTR [rdi+4112]{{1to4}}
vmovdqu64 ymm3, YMMWORD PTR [rdi+7744]
vpaddq ymm3 {{k6}}, ymm3, QWORD PTR [rdi+4152]{{1to4}}
vpsubq ymm3 {{k6}}, ymm3, QWORD PTR [rdi+4128]{{1to4}}
vpsubq ymm3 {{k2}}, ymm3, QWORD PTR [rdi+4144]{{1to4}}
vpaddq ymm3 {{k3}}, ymm3, QWORD PTR [rdi+4128]{{1to4}}
vpaddq ymm3 {{k5}}, ymm3, QWORD PTR [rdi+4144]{{1to4}}
vmovdqu64 ymm4, YMMWORD PTR [rdi+7776]
vpaddq ymm4 {{k6}}, ymm4, QWORD PTR [rdi+4184]{{1to4}}
vpsubq ymm4 {{k6}}, ymm4, QWORD PTR [rdi+4160]{{1to4}}
vpsubq ymm4 {{k2}}, ymm4, QWORD PTR [rdi+4176]{{1to4}}
vpaddq ymm4 {{k3}}, ymm4, QWORD PTR [rdi+4160]{{1to4}}
vpaddq ymm4 {{k5}}, ymm4, QWORD PTR [rdi+4176]{{1to4}}
vmovdqu64 ymm5, YMMWORD PTR [rdi+7808]
vpaddq ymm5 {{k6}}, ymm5, QWORD PTR [rdi+4216]{{1to4}}
vpsubq ymm5 {{k6}}, ymm5, QWORD PTR [rdi+4192]{{1to4}}
vpsubq ymm5 {{k2}}, ymm5, QWORD PTR [rdi+4208]{{1to4}}
vpaddq ymm5 {{k3}}, ymm5, QWORD PTR [rdi+4192]{{1to4}}
vpaddq ymm5 {{k5}}, ymm5, QWORD PTR [rdi+4208]{{1to4}}
vmovdqu64 ymm6, YMMWORD PTR [rdi+7840]
vpaddq ymm6 {{k6}}, ymm6, QWORD PTR [rdi+4248]{{1to4}}
vpsubq ymm6 {{k6}}, ymm6, QWORD PTR [rdi+4224]{{1to4}}
vpsubq ymm6 {{k2}}, ymm6, QWORD PTR [rdi+4240]{{1to4}}
vpaddq ymm6 {{k3}}, ymm6, QWORD PTR [rdi+4224]{{1to4}}
vpaddq ymm6 {{k5}}, ymm6, QWORD PTR [rdi+4240]{{1to4}}
vmovdqu64 ymm7, YMMWORD PTR [rdi+7872]
vpaddq ymm7 {{k6}}, ymm7, QWORD PTR [rdi+4280]{{1to4}}
vpsubq ymm7 {{k6}}, ymm7, QWORD PTR [rdi+4256]{{1to4}}
vpsubq ymm7 {{k2}}, ymm7, QWORD PTR [rdi+4272]{{1to4}}
vpaddq ymm7 {{k3}}, ymm7, QWORD PTR [rdi+4256]{{1to4}}
vpaddq ymm7 {{k5}}, ymm7, QWORD PTR [rdi+4272]{{1to4}}
vmovdqu64 ymm8, YMMWORD PTR [rdi+7904]
vpaddq ymm8 {{k6}}, ymm8, QWORD PTR [rdi+4312]{{1to4}}
vpsubq ymm8 {{k6}}, ymm8, QWORD PTR [rdi+4288]{{1to4}}
vpsubq ymm8 {{k2}}, ymm8, QWORD PTR [rdi+4304]{{1to4}}
vpaddq ymm8 {{k3}}, ymm8, QWORD PTR [rdi+4288]{{1to4}}
vpaddq ymm8 {{k5}}, ymm8, QWORD PTR [rdi+4304]{{1to4}}
vmovdqu64 ymm9, YMMWORD PTR [rdi+7936]
vpaddq ymm9 {{k6}}, ymm9, QWORD PTR [rdi+4344]{{1to4}}
vpsubq ymm9 {{k6}}, ymm9, QWORD PTR [rdi+4320]{{1to4}}
vpsubq ymm9 {{k2}}, ymm9, QWORD PTR [rdi+4336]{{1to4}}
vpaddq ymm9 {{k3}}, ymm9, QWORD PTR [rdi+4320]{{1to4}}
vpaddq ymm9 {{k5}}, ymm9, QWORD PTR [rdi+4336]{{1to4}}
vmovdqu64 ymm10, YMMWORD PTR [rdi+7968]
vpaddq ymm10 {{k6}}, ymm10, QWORD PTR [rdi+4376]{{1to4}}
vpsubq ymm10 {{k6}}, ymm10, QWORD PTR [rdi+4352]{{1to4}}
vpsubq ymm10 {{k2}}, ymm10, QWORD PTR [rdi+4368]{{1to4}}
vpaddq ymm10 {{k3}}, ymm10, QWORD PTR [rdi+4352]{{1to4}}
vpaddq ymm10 {{k5}}, ymm10, QWORD PTR [rdi+4368]{{1to4}}
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm0, 48
vpandq ymm0, ymm0, ymm28
vpsrlq ymm31, ymm1, 47
vpandq ymm1, ymm1, ymm29
vpaddq ymm1, ymm1, ymm30
vpsrlq ymm30, ymm2, 48
vpandq ymm2, ymm2, ymm28
vpaddq ymm2, ymm2, ymm31
vpsrlq ymm31, ymm3, 47
vpandq ymm3, ymm3, ymm29
vpaddq ymm3, ymm3, ymm30
vpsrlq ymm30, ymm4, 47
vpandq ymm4, ymm4, ymm29
vpaddq ymm4, ymm4, ymm31
vpsrlq ymm31, ymm5, 48
vpandq ymm5, ymm5, ymm28
vpaddq ymm5, ymm5, ymm30
vpsrlq ymm30, ymm6, 47
vpandq ymm6, ymm6, ymm29
vpaddq ymm6, ymm6, ymm31
vpsrlq ymm31, ymm7, 47
vpandq ymm7, ymm7, ymm29
vpaddq ymm7, ymm7, ymm30
vpsrlq ymm30, ymm8, 48
vpandq ymm8, ymm8, ymm28
vpaddq ymm8, ymm8, ymm31
vpsrlq ymm31, ymm9, 47
vpandq ymm9, ymm9, ymm29
vpaddq ymm9, ymm9, ymm30
vpsrlq ymm30, ymm10, 47
vpandq ymm10, ymm10, ymm29
vpaddq ymm10, ymm10, ymm31
vpaddq ymm0, ymm0, ymm30
vpermq ymm11, ymm0, 224
vpermq ymm12, ymm1, 224
vpermq ymm13, ymm2, 224
vpermq ymm14, ymm3, 224
vpermq ymm15, ymm4, 224
vpermq ymm16, ymm5, 224
vpermq ymm17, ymm6, 224
vpermq ymm18, ymm7, 224
vpermq ymm19, ymm8, 224
vpermq ymm20, ymm9, 224
vpermq ymm21, ymm10, 224
call {c6_vg_p521_mulk_ifma}
vpermq ymm22, ymm0, 85
vpermq ymm23, ymm0, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7664]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm11 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4040]
vpblendmq zmm0 {{k3}}, zmm0, zmm25
vpblendmq zmm0 {{k4}}, zmm0, zmm23
vpermq ymm22, ymm1, 85
vpermq ymm23, ymm1, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7696]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm12 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4072]
vpblendmq zmm1 {{k3}}, zmm1, zmm25
vpblendmq zmm1 {{k4}}, zmm1, zmm23
vpermq ymm22, ymm2, 85
vpermq ymm23, ymm2, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7728]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm13 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4104]
vpblendmq zmm2 {{k3}}, zmm2, zmm25
vpblendmq zmm2 {{k4}}, zmm2, zmm23
vpermq ymm22, ymm3, 85
vpermq ymm23, ymm3, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7760]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm14 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4136]
vpblendmq zmm3 {{k3}}, zmm3, zmm25
vpblendmq zmm3 {{k4}}, zmm3, zmm23
vpermq ymm22, ymm4, 85
vpermq ymm23, ymm4, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7792]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm15 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4168]
vpblendmq zmm4 {{k3}}, zmm4, zmm25
vpblendmq zmm4 {{k4}}, zmm4, zmm23
vpermq ymm22, ymm5, 85
vpermq ymm23, ymm5, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7824]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm16 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4200]
vpblendmq zmm5 {{k3}}, zmm5, zmm25
vpblendmq zmm5 {{k4}}, zmm5, zmm23
vpermq ymm22, ymm6, 85
vpermq ymm23, ymm6, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7856]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm17 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4232]
vpblendmq zmm6 {{k3}}, zmm6, zmm25
vpblendmq zmm6 {{k4}}, zmm6, zmm23
vpermq ymm22, ymm7, 85
vpermq ymm23, ymm7, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7888]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm18 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4264]
vpblendmq zmm7 {{k3}}, zmm7, zmm25
vpblendmq zmm7 {{k4}}, zmm7, zmm23
vpermq ymm22, ymm8, 85
vpermq ymm23, ymm8, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7920]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm19 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4296]
vpblendmq zmm8 {{k3}}, zmm8, zmm25
vpblendmq zmm8 {{k4}}, zmm8, zmm23
vpermq ymm22, ymm9, 85
vpermq ymm23, ymm9, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7952]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm20 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4328]
vpblendmq zmm9 {{k3}}, zmm9, zmm25
vpblendmq zmm9 {{k4}}, zmm9, zmm23
vpermq ymm22, ymm10, 85
vpermq ymm23, ymm10, 170
vpsubq ymm23, ymm22, ymm23
vpbroadcastq ymm24, QWORD PTR [rdi+7984]
vpaddq ymm23, ymm23, ymm24
vpblendmq zmm21 {{k2}}, zmm23, zmm22
vpbroadcastq ymm25, QWORD PTR [rdi+4360]
vpblendmq zmm10 {{k3}}, zmm10, zmm25
vpblendmq zmm10 {{k4}}, zmm10, zmm23
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm0, 48
vpandq ymm0, ymm0, ymm28
vpsrlq ymm31, ymm1, 47
vpandq ymm1, ymm1, ymm29
vpaddq ymm1, ymm1, ymm30
vpsrlq ymm30, ymm2, 48
vpandq ymm2, ymm2, ymm28
vpaddq ymm2, ymm2, ymm31
vpsrlq ymm31, ymm3, 47
vpandq ymm3, ymm3, ymm29
vpaddq ymm3, ymm3, ymm30
vpsrlq ymm30, ymm4, 47
vpandq ymm4, ymm4, ymm29
vpaddq ymm4, ymm4, ymm31
vpsrlq ymm31, ymm5, 48
vpandq ymm5, ymm5, ymm28
vpaddq ymm5, ymm5, ymm30
vpsrlq ymm30, ymm6, 47
vpandq ymm6, ymm6, ymm29
vpaddq ymm6, ymm6, ymm31
vpsrlq ymm31, ymm7, 47
vpandq ymm7, ymm7, ymm29
vpaddq ymm7, ymm7, ymm30
vpsrlq ymm30, ymm8, 48
vpandq ymm8, ymm8, ymm28
vpaddq ymm8, ymm8, ymm31
vpsrlq ymm31, ymm9, 47
vpandq ymm9, ymm9, ymm29
vpaddq ymm9, ymm9, ymm30
vpsrlq ymm30, ymm10, 47
vpandq ymm10, ymm10, ymm29
vpaddq ymm10, ymm10, ymm31
vpaddq ymm0, ymm0, ymm30
call {c6_vg_p521_mulk_ifma}
vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
ret"#,
        c6_vg_p521_mulk_ifma = sym self::c6_vg_p521_mulk_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_mul_ca_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm0, 48
vpandq ymm0, ymm0, ymm28
vpsrlq ymm31, ymm1, 47
vpandq ymm1, ymm1, ymm29
vpaddq ymm1, ymm1, ymm30
vpsrlq ymm30, ymm2, 48
vpandq ymm2, ymm2, ymm28
vpaddq ymm2, ymm2, ymm31
vpsrlq ymm31, ymm3, 47
vpandq ymm3, ymm3, ymm29
vpaddq ymm3, ymm3, ymm30
vpsrlq ymm30, ymm4, 47
vpandq ymm4, ymm4, ymm29
vpaddq ymm4, ymm4, ymm31
vpsrlq ymm31, ymm5, 48
vpandq ymm5, ymm5, ymm28
vpaddq ymm5, ymm5, ymm30
vpsrlq ymm30, ymm6, 47
vpandq ymm6, ymm6, ymm29
vpaddq ymm6, ymm6, ymm31
vpsrlq ymm31, ymm7, 47
vpandq ymm7, ymm7, ymm29
vpaddq ymm7, ymm7, ymm30
vpsrlq ymm30, ymm8, 48
vpandq ymm8, ymm8, ymm28
vpaddq ymm8, ymm8, ymm31
vpsrlq ymm31, ymm9, 47
vpandq ymm9, ymm9, ymm29
vpaddq ymm9, ymm9, ymm30
vpsrlq ymm30, ymm10, 47
vpandq ymm10, ymm10, ymm29
vpaddq ymm10, ymm10, ymm31
vpaddq ymm0, ymm0, ymm30
call {c6_vg_p521_mulk_ifma}
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret"#,
        c6_vg_p521_mulk_ifma = sym self::c6_vg_p521_mulk_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_mul_cb_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm11, 48
vpandq ymm11, ymm11, ymm28
vpsrlq ymm31, ymm12, 47
vpandq ymm12, ymm12, ymm29
vpaddq ymm12, ymm12, ymm30
vpsrlq ymm30, ymm13, 48
vpandq ymm13, ymm13, ymm28
vpaddq ymm13, ymm13, ymm31
vpsrlq ymm31, ymm14, 47
vpandq ymm14, ymm14, ymm29
vpaddq ymm14, ymm14, ymm30
vpsrlq ymm30, ymm15, 47
vpandq ymm15, ymm15, ymm29
vpaddq ymm15, ymm15, ymm31
vpsrlq ymm31, ymm16, 48
vpandq ymm16, ymm16, ymm28
vpaddq ymm16, ymm16, ymm30
vpsrlq ymm30, ymm17, 47
vpandq ymm17, ymm17, ymm29
vpaddq ymm17, ymm17, ymm31
vpsrlq ymm31, ymm18, 47
vpandq ymm18, ymm18, ymm29
vpaddq ymm18, ymm18, ymm30
vpsrlq ymm30, ymm19, 48
vpandq ymm19, ymm19, ymm28
vpaddq ymm19, ymm19, ymm31
vpsrlq ymm31, ymm20, 47
vpandq ymm20, ymm20, ymm29
vpaddq ymm20, ymm20, ymm30
vpsrlq ymm30, ymm21, 47
vpandq ymm21, ymm21, ymm29
vpaddq ymm21, ymm21, ymm31
vpaddq ymm11, ymm11, ymm30
call {c6_vg_p521_mulk_ifma}
vmovdqu64 YMMWORD PTR [rdx], ymm0
vmovdqu64 YMMWORD PTR [rdx+32], ymm1
vmovdqu64 YMMWORD PTR [rdx+64], ymm2
vmovdqu64 YMMWORD PTR [rdx+96], ymm3
vmovdqu64 YMMWORD PTR [rdx+128], ymm4
vmovdqu64 YMMWORD PTR [rdx+160], ymm5
vmovdqu64 YMMWORD PTR [rdx+192], ymm6
vmovdqu64 YMMWORD PTR [rdx+224], ymm7
vmovdqu64 YMMWORD PTR [rdx+256], ymm8
vmovdqu64 YMMWORD PTR [rdx+288], ymm9
vmovdqu64 YMMWORD PTR [rdx+320], ymm10
ret"#,
        c6_vg_p521_mulk_ifma = sym self::c6_vg_p521_mulk_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_mul_cb_r_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm0, YMMWORD PTR [r8]
vmovdqu64 ymm1, YMMWORD PTR [r8+32]
vmovdqu64 ymm2, YMMWORD PTR [r8+64]
vmovdqu64 ymm3, YMMWORD PTR [r8+96]
vmovdqu64 ymm4, YMMWORD PTR [r8+128]
vmovdqu64 ymm5, YMMWORD PTR [r8+160]
vmovdqu64 ymm6, YMMWORD PTR [r8+192]
vmovdqu64 ymm7, YMMWORD PTR [r8+224]
vmovdqu64 ymm8, YMMWORD PTR [r8+256]
vmovdqu64 ymm9, YMMWORD PTR [r8+288]
vmovdqu64 ymm10, YMMWORD PTR [r8+320]
vmovdqu64 ymm11, YMMWORD PTR [r9]
vmovdqu64 ymm12, YMMWORD PTR [r9+32]
vmovdqu64 ymm13, YMMWORD PTR [r9+64]
vmovdqu64 ymm14, YMMWORD PTR [r9+96]
vmovdqu64 ymm15, YMMWORD PTR [r9+128]
vmovdqu64 ymm16, YMMWORD PTR [r9+160]
vmovdqu64 ymm17, YMMWORD PTR [r9+192]
vmovdqu64 ymm18, YMMWORD PTR [r9+224]
vmovdqu64 ymm19, YMMWORD PTR [r9+256]
vmovdqu64 ymm20, YMMWORD PTR [r9+288]
vmovdqu64 ymm21, YMMWORD PTR [r9+320]
vmovdqu64 ymm28, YMMWORD PTR [r10+448]
vmovdqu64 ymm29, YMMWORD PTR [r10+160]
vpsrlq ymm30, ymm11, 48
vpandq ymm11, ymm11, ymm28
vpsrlq ymm31, ymm12, 47
vpandq ymm12, ymm12, ymm29
vpaddq ymm12, ymm12, ymm30
vpsrlq ymm30, ymm13, 48
vpandq ymm13, ymm13, ymm28
vpaddq ymm13, ymm13, ymm31
vpsrlq ymm31, ymm14, 47
vpandq ymm14, ymm14, ymm29
vpaddq ymm14, ymm14, ymm30
vpsrlq ymm30, ymm15, 47
vpandq ymm15, ymm15, ymm29
vpaddq ymm15, ymm15, ymm31
vpsrlq ymm31, ymm16, 48
vpandq ymm16, ymm16, ymm28
vpaddq ymm16, ymm16, ymm30
vpsrlq ymm30, ymm17, 47
vpandq ymm17, ymm17, ymm29
vpaddq ymm17, ymm17, ymm31
vpsrlq ymm31, ymm18, 47
vpandq ymm18, ymm18, ymm29
vpaddq ymm18, ymm18, ymm30
vpsrlq ymm30, ymm19, 48
vpandq ymm19, ymm19, ymm28
vpaddq ymm19, ymm19, ymm31
vpsrlq ymm31, ymm20, 47
vpandq ymm20, ymm20, ymm29
vpaddq ymm20, ymm20, ymm30
vpsrlq ymm30, ymm21, 47
vpandq ymm21, ymm21, ymm29
vpaddq ymm21, ymm21, ymm31
vpaddq ymm11, ymm11, ymm30
call {c6_vg_p521_mulk_ifma}
ret"#,
        c6_vg_p521_mulk_ifma = sym self::c6_vg_p521_mulk_ifma,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_p521_words_ifma() {
    core::arch::naked_asm!(
        r#"vmovdqu64 ymm31, YMMWORD PTR [r10]
vpaddq ymm31, ymm0, ymm31
vmovdqu64 ymm30, YMMWORD PTR [r10+32]
vpaddq ymm30, ymm1, ymm30
vmovdqu64 ymm29, YMMWORD PTR [r10]
vpaddq ymm29, ymm2, ymm29
vmovdqu64 ymm28, YMMWORD PTR [r10+32]
vpaddq ymm28, ymm3, ymm28
vmovdqu64 ymm27, YMMWORD PTR [r10]
vpaddq ymm27, ymm4, ymm27
vmovdqu64 ymm26, YMMWORD PTR [r10]
vpaddq ymm26, ymm5, ymm26
vmovdqu64 ymm25, YMMWORD PTR [r10+32]
vpaddq ymm25, ymm6, ymm25
vmovdqu64 ymm24, YMMWORD PTR [r10]
vpaddq ymm24, ymm7, ymm24
vmovdqu64 ymm23, YMMWORD PTR [r10]
vpaddq ymm23, ymm8, ymm23
vmovdqu64 ymm22, YMMWORD PTR [r10+32]
vpaddq ymm22, ymm9, ymm22
vmovdqu64 ymm21, YMMWORD PTR [r10]
vpaddq ymm21, ymm10, ymm21
vmovdqu64 ymm20, YMMWORD PTR [r10+96]
vpandq ymm20, ymm31, ymm20
vmovdqu64 ymm19, YMMWORD PTR [r10+64]
vpandq ymm19, ymm30, ymm19
vmovdqu64 ymm18, YMMWORD PTR [r10+96]
vpandq ymm18, ymm29, ymm18
vmovdqu64 ymm17, YMMWORD PTR [r10+64]
vpandq ymm17, ymm28, ymm17
vmovdqu64 ymm16, YMMWORD PTR [r10+64]
vpandq ymm16, ymm27, ymm16
vmovdqu64 ymm15, YMMWORD PTR [r10+96]
vpandq ymm15, ymm26, ymm15
vmovdqu64 ymm14, YMMWORD PTR [r10+64]
vpandq ymm14, ymm25, ymm14
vmovdqu64 ymm13, YMMWORD PTR [r10+64]
vpandq ymm13, ymm24, ymm13
vmovdqu64 ymm12, YMMWORD PTR [r10+96]
vpandq ymm12, ymm23, ymm12
vmovdqu64 ymm11, YMMWORD PTR [r10+64]
vpandq ymm11, ymm22, ymm11
vmovdqu64 ymm10, YMMWORD PTR [r10+64]
vpandq ymm10, ymm21, ymm10
vpsrlq ymm31, ymm31, 48
vpsrlq ymm30, ymm30, 47
vpsrlq ymm29, ymm29, 48
vpsrlq ymm28, ymm28, 47
vpsrlq ymm27, ymm27, 47
vpsrlq ymm26, ymm26, 48
vpsrlq ymm25, ymm25, 47
vpsrlq ymm24, ymm24, 47
vpsrlq ymm23, ymm23, 48
vpsrlq ymm22, ymm22, 47
vpsrlq ymm21, ymm21, 47
vpaddq ymm0, ymm20, ymm21
vpaddq ymm1, ymm19, ymm31
vpaddq ymm2, ymm18, ymm30
vpaddq ymm3, ymm17, ymm29
vpaddq ymm4, ymm16, ymm28
vpaddq ymm5, ymm15, ymm27
vpaddq ymm6, ymm14, ymm26
vpaddq ymm7, ymm13, ymm25
vpaddq ymm8, ymm12, ymm24
vpaddq ymm9, ymm11, ymm23
vpaddq ymm10, ymm10, ymm22
vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
vzeroupper
movq xmm10, rsi
mov r8, QWORD PTR [rdi+4384]
mov r9, QWORD PTR [rdi+4448]
mov r10, r9
shl r9, 31
shr r10, 33
mov r11, QWORD PTR [rdi+4512]
mov rax, r11
shl rax, 62
shr r11, 2
add r10, rax
mov r12, QWORD PTR [rdi+4576]
mov r13, r12
shl r12, 29
shr r13, 35
mov r14, QWORD PTR [rdi+4640]
mov rax, r14
shl rax, 59
shr r14, 5
add r13, rax
mov rcx, QWORD PTR [rdi+4704]
shl rcx, 17
shr rcx, 17
mov rbx, rcx
shl rcx, 26
shr rbx, 38
mov QWORD PTR [rdi+1072], r8
mov QWORD PTR [rdi+1080], r9
mov QWORD PTR [rdi+1088], r10
mov QWORD PTR [rdi+1096], r11
mov QWORD PTR [rdi+1104], r12
mov QWORD PTR [rdi+1112], r13
mov QWORD PTR [rdi+1120], r14
mov QWORD PTR [rdi+1128], rcx
mov QWORD PTR [rdi+1136], rbx
mov r8, QWORD PTR [rdi+4416]
mov r9, r8
shl r8, 48
shr r9, 16
mov rax, QWORD PTR [rdi+4704]
shr rax, 47
add r8, rax
mov r10, QWORD PTR [rdi+4480]
shl r10, 15
mov r11, QWORD PTR [rdi+4544]
mov r12, r11
shl r11, 45
shr r12, 19
mov r13, QWORD PTR [rdi+4608]
shl r13, 12
mov r14, QWORD PTR [rdi+4672]
mov rcx, r14
shl r14, 43
shr rcx, 21
xor ebx, ebx
mov QWORD PTR [rdi+1992], r8
mov QWORD PTR [rdi+2000], r9
mov QWORD PTR [rdi+2008], r10
mov QWORD PTR [rdi+2016], r11
mov QWORD PTR [rdi+2024], r12
mov QWORD PTR [rdi+2032], r13
mov QWORD PTR [rdi+2040], r14
mov QWORD PTR [rdi+2048], rcx
mov QWORD PTR [rdi+2056], rbx
mov r8, QWORD PTR [rdi+4392]
mov r9, QWORD PTR [rdi+4456]
mov r10, r9
shl r9, 31
shr r10, 33
mov r11, QWORD PTR [rdi+4520]
mov rax, r11
shl rax, 62
shr r11, 2
add r10, rax
mov r12, QWORD PTR [rdi+4584]
mov r13, r12
shl r12, 29
shr r13, 35
mov r14, QWORD PTR [rdi+4648]
mov rax, r14
shl rax, 59
shr r14, 5
add r13, rax
mov rcx, QWORD PTR [rdi+4712]
shl rcx, 17
shr rcx, 17
mov rbx, rcx
shl rcx, 26
shr rbx, 38
mov QWORD PTR [rdi+1144], r8
mov QWORD PTR [rdi+1152], r9
mov QWORD PTR [rdi+1160], r10
mov QWORD PTR [rdi+1168], r11
mov QWORD PTR [rdi+1176], r12
mov QWORD PTR [rdi+1184], r13
mov QWORD PTR [rdi+1192], r14
mov QWORD PTR [rdi+1200], rcx
mov QWORD PTR [rdi+1208], rbx
mov r8, QWORD PTR [rdi+4424]
mov r9, r8
shl r8, 48
shr r9, 16
mov rax, QWORD PTR [rdi+4712]
shr rax, 47
add r8, rax
mov r10, QWORD PTR [rdi+4488]
shl r10, 15
mov r11, QWORD PTR [rdi+4552]
mov r12, r11
shl r11, 45
shr r12, 19
mov r13, QWORD PTR [rdi+4616]
shl r13, 12
mov r14, QWORD PTR [rdi+4680]
mov rcx, r14
shl r14, 43
shr rcx, 21
xor ebx, ebx
mov QWORD PTR [rdi+2064], r8
mov QWORD PTR [rdi+2072], r9
mov QWORD PTR [rdi+2080], r10
mov QWORD PTR [rdi+2088], r11
mov QWORD PTR [rdi+2096], r12
mov QWORD PTR [rdi+2104], r13
mov QWORD PTR [rdi+2112], r14
mov QWORD PTR [rdi+2120], rcx
mov QWORD PTR [rdi+2128], rbx
mov r8, QWORD PTR [rdi+4400]
mov r9, QWORD PTR [rdi+4464]
mov r10, r9
shl r9, 31
shr r10, 33
mov r11, QWORD PTR [rdi+4528]
mov rax, r11
shl rax, 62
shr r11, 2
add r10, rax
mov r12, QWORD PTR [rdi+4592]
mov r13, r12
shl r12, 29
shr r13, 35
mov r14, QWORD PTR [rdi+4656]
mov rax, r14
shl rax, 59
shr r14, 5
add r13, rax
mov rcx, QWORD PTR [rdi+4720]
shl rcx, 17
shr rcx, 17
mov rbx, rcx
shl rcx, 26
shr rbx, 38
mov QWORD PTR [rdi+1216], r8
mov QWORD PTR [rdi+1224], r9
mov QWORD PTR [rdi+1232], r10
mov QWORD PTR [rdi+1240], r11
mov QWORD PTR [rdi+1248], r12
mov QWORD PTR [rdi+1256], r13
mov QWORD PTR [rdi+1264], r14
mov QWORD PTR [rdi+1272], rcx
mov QWORD PTR [rdi+1280], rbx
mov r8, QWORD PTR [rdi+4432]
mov r9, r8
shl r8, 48
shr r9, 16
mov rax, QWORD PTR [rdi+4720]
shr rax, 47
add r8, rax
mov r10, QWORD PTR [rdi+4496]
shl r10, 15
mov r11, QWORD PTR [rdi+4560]
mov r12, r11
shl r11, 45
shr r12, 19
mov r13, QWORD PTR [rdi+4624]
shl r13, 12
mov r14, QWORD PTR [rdi+4688]
mov rcx, r14
shl r14, 43
shr rcx, 21
xor ebx, ebx
mov QWORD PTR [rdi+1288], r8
mov QWORD PTR [rdi+1296], r9
mov QWORD PTR [rdi+1304], r10
mov QWORD PTR [rdi+1312], r11
mov QWORD PTR [rdi+1320], r12
mov QWORD PTR [rdi+1328], r13
mov QWORD PTR [rdi+1336], r14
mov QWORD PTR [rdi+1344], rcx
mov QWORD PTR [rdi+1352], rbx
xor eax, eax
mov QWORD PTR [rdi+2224], rax
movabs rax, 140737488355328
mov QWORD PTR [rdi+2232], rax
xor eax, eax
mov QWORD PTR [rdi+2240], rax
mov QWORD PTR [rdi+2248], rax
mov QWORD PTR [rdi+2256], rax
mov QWORD PTR [rdi+2264], rax
mov QWORD PTR [rdi+2272], rax
mov QWORD PTR [rdi+2280], rax
mov QWORD PTR [rdi+2288], rax
ret"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn c6_vg_inv9_ifma() {
    core::arch::naked_asm!(
        r#"add rdi, 4640
mov QWORD PTR [rdi+1024], rbx
mov QWORD PTR [rdi+1032], r12
mov QWORD PTR [rdi+1040], r13
mov QWORD PTR [rdi+1048], r15
movabs r15, 4503599627370495
movabs rax, 2251799813685248
mov QWORD PTR [rdi+136], rax
movabs rax, 1152921504606846976
mov QWORD PTR [rdi], rax
movabs rax, 4503599627370495
vmovq xmm26, rax
vpbroadcastq ymm26, xmm26
movabs rax, 2251799813685248
vmovq xmm27, rax
vpbroadcastq ymm27, xmm27
mov rax, QWORD PTR [rdi-616]
and rax, r15
vmovq xmm28, rax
vpbroadcastq ymm28, xmm28
vpxorq ymm25, ymm25, ymm25
mov QWORD PTR [rdi+672], 0
mov QWORD PTR [rdi+680], 0
mov QWORD PTR [rdi+688], -1
mov QWORD PTR [rdi+696], -1
vmovdqu64 ymm29, YMMWORD PTR [rdi+672]
mov rax, QWORD PTR [rdi-3352]
and rax, r15
mov QWORD PTR [rdi+320], rax
mov rax, QWORD PTR [rdi+320]
mov QWORD PTR [rdi+328], rax
mov QWORD PTR [rdi+336], rax
mov QWORD PTR [rdi+344], rax
mov rax, QWORD PTR [rdi-3352]
mov rdx, QWORD PTR [rdi-3344]
shld rdx, rax, 12
and rdx, r15
mov QWORD PTR [rdi+352], rdx
mov rax, QWORD PTR [rdi+352]
mov QWORD PTR [rdi+360], rax
mov QWORD PTR [rdi+368], rax
mov QWORD PTR [rdi+376], rax
mov rax, QWORD PTR [rdi-3344]
mov rdx, QWORD PTR [rdi-3336]
shld rdx, rax, 24
and rdx, r15
mov QWORD PTR [rdi+384], rdx
mov rax, QWORD PTR [rdi+384]
mov QWORD PTR [rdi+392], rax
mov QWORD PTR [rdi+400], rax
mov QWORD PTR [rdi+408], rax
mov rax, QWORD PTR [rdi-3336]
mov rdx, QWORD PTR [rdi-3328]
shld rdx, rax, 36
and rdx, r15
mov QWORD PTR [rdi+416], rdx
mov rax, QWORD PTR [rdi+416]
mov QWORD PTR [rdi+424], rax
mov QWORD PTR [rdi+432], rax
mov QWORD PTR [rdi+440], rax
mov rax, QWORD PTR [rdi-3328]
mov rdx, QWORD PTR [rdi-3320]
shld rdx, rax, 48
and rdx, r15
mov QWORD PTR [rdi+448], rdx
mov rax, QWORD PTR [rdi+448]
mov QWORD PTR [rdi+456], rax
mov QWORD PTR [rdi+464], rax
mov QWORD PTR [rdi+472], rax
mov rax, QWORD PTR [rdi-3320]
mov rdx, QWORD PTR [rdi-3312]
shld rdx, rax, 60
and rdx, r15
mov QWORD PTR [rdi+480], rdx
mov rax, QWORD PTR [rdi+480]
mov QWORD PTR [rdi+488], rax
mov QWORD PTR [rdi+496], rax
mov QWORD PTR [rdi+504], rax
mov rax, QWORD PTR [rdi-3320]
mov rdx, QWORD PTR [rdi-3312]
shld rdx, rax, 8
and rdx, r15
mov QWORD PTR [rdi+512], rdx
mov rax, QWORD PTR [rdi+512]
mov QWORD PTR [rdi+520], rax
mov QWORD PTR [rdi+528], rax
mov QWORD PTR [rdi+536], rax
mov rax, QWORD PTR [rdi-3312]
mov rdx, QWORD PTR [rdi-3304]
shld rdx, rax, 20
and rdx, r15
mov QWORD PTR [rdi+544], rdx
mov rax, QWORD PTR [rdi+544]
mov QWORD PTR [rdi+552], rax
mov QWORD PTR [rdi+560], rax
mov QWORD PTR [rdi+568], rax
mov rax, QWORD PTR [rdi-3304]
mov rdx, QWORD PTR [rdi-3296]
shld rdx, rax, 32
and rdx, r15
mov QWORD PTR [rdi+576], rdx
mov rax, QWORD PTR [rdi+576]
mov QWORD PTR [rdi+584], rax
mov QWORD PTR [rdi+592], rax
mov QWORD PTR [rdi+600], rax
mov rax, QWORD PTR [rdi-3296]
mov rdx, QWORD PTR [rdi-3288]
shld rdx, rax, 44
and rdx, r15
mov QWORD PTR [rdi+608], rdx
mov rax, QWORD PTR [rdi+608]
mov QWORD PTR [rdi+616], rax
mov QWORD PTR [rdi+624], rax
mov QWORD PTR [rdi+632], rax
mov rax, QWORD PTR [rdi-3288]
shr rax, 8
and rax, r15
mov QWORD PTR [rdi+640], rax
mov rax, QWORD PTR [rdi+640]
mov QWORD PTR [rdi+648], rax
mov QWORD PTR [rdi+656], rax
mov QWORD PTR [rdi+664], rax
mov rax, QWORD PTR [rdi-3352]
and rax, r15
mov QWORD PTR [rdi+672], rax
mov rax, QWORD PTR [rdi-3352]
mov rdx, QWORD PTR [rdi-3344]
shld rdx, rax, 12
and rdx, r15
mov QWORD PTR [rdi+704], rdx
mov rax, QWORD PTR [rdi-3344]
mov rdx, QWORD PTR [rdi-3336]
shld rdx, rax, 24
and rdx, r15
mov QWORD PTR [rdi+736], rdx
mov rax, QWORD PTR [rdi-3336]
mov rdx, QWORD PTR [rdi-3328]
shld rdx, rax, 36
and rdx, r15
mov QWORD PTR [rdi+768], rdx
mov rax, QWORD PTR [rdi-3328]
mov rdx, QWORD PTR [rdi-3320]
shld rdx, rax, 48
and rdx, r15
mov QWORD PTR [rdi+800], rdx
mov rax, QWORD PTR [rdi-3320]
mov rdx, QWORD PTR [rdi-3312]
shld rdx, rax, 60
and rdx, r15
mov QWORD PTR [rdi+832], rdx
mov rax, QWORD PTR [rdi-3320]
mov rdx, QWORD PTR [rdi-3312]
shld rdx, rax, 8
and rdx, r15
mov QWORD PTR [rdi+864], rdx
mov rax, QWORD PTR [rdi-3312]
mov rdx, QWORD PTR [rdi-3304]
shld rdx, rax, 20
and rdx, r15
mov QWORD PTR [rdi+896], rdx
mov rax, QWORD PTR [rdi-3304]
mov rdx, QWORD PTR [rdi-3296]
shld rdx, rax, 32
and rdx, r15
mov QWORD PTR [rdi+928], rdx
mov rax, QWORD PTR [rdi-3296]
mov rdx, QWORD PTR [rdi-3288]
shld rdx, rax, 44
and rdx, r15
mov QWORD PTR [rdi+960], rdx
mov rax, QWORD PTR [rdi-3288]
shr rax, 8
and rax, r15
mov QWORD PTR [rdi+992], rax
mov rax, QWORD PTR [rdi-3280]
and rax, r15
mov QWORD PTR [rdi+680], rax
mov rax, QWORD PTR [rdi-3280]
mov rdx, QWORD PTR [rdi-3272]
shld rdx, rax, 12
and rdx, r15
mov QWORD PTR [rdi+712], rdx
mov rax, QWORD PTR [rdi-3272]
mov rdx, QWORD PTR [rdi-3264]
shld rdx, rax, 24
and rdx, r15
mov QWORD PTR [rdi+744], rdx
mov rax, QWORD PTR [rdi-3264]
mov rdx, QWORD PTR [rdi-3256]
shld rdx, rax, 36
and rdx, r15
mov QWORD PTR [rdi+776], rdx
mov rax, QWORD PTR [rdi-3256]
mov rdx, QWORD PTR [rdi-3248]
shld rdx, rax, 48
and rdx, r15
mov QWORD PTR [rdi+808], rdx
mov rax, QWORD PTR [rdi-3248]
mov rdx, QWORD PTR [rdi-3240]
shld rdx, rax, 60
and rdx, r15
mov QWORD PTR [rdi+840], rdx
mov rax, QWORD PTR [rdi-3248]
mov rdx, QWORD PTR [rdi-3240]
shld rdx, rax, 8
and rdx, r15
mov QWORD PTR [rdi+872], rdx
mov rax, QWORD PTR [rdi-3240]
mov rdx, QWORD PTR [rdi-3232]
shld rdx, rax, 20
and rdx, r15
mov QWORD PTR [rdi+904], rdx
mov rax, QWORD PTR [rdi-3232]
mov rdx, QWORD PTR [rdi-3224]
shld rdx, rax, 32
and rdx, r15
mov QWORD PTR [rdi+936], rdx
mov rax, QWORD PTR [rdi-3224]
mov rdx, QWORD PTR [rdi-3216]
shld rdx, rax, 44
and rdx, r15
mov QWORD PTR [rdi+968], rdx
mov rax, QWORD PTR [rdi-3216]
shr rax, 8
and rax, r15
mov QWORD PTR [rdi+1000], rax
mov rax, QWORD PTR [rdi-2416]
and rax, r15
mov QWORD PTR [rdi+696], rax
mov rax, QWORD PTR [rdi-2416]
mov rdx, QWORD PTR [rdi-2408]
shld rdx, rax, 12
and rdx, r15
mov QWORD PTR [rdi+728], rdx
mov rax, QWORD PTR [rdi-2408]
mov rdx, QWORD PTR [rdi-2400]
shld rdx, rax, 24
and rdx, r15
mov QWORD PTR [rdi+760], rdx
mov rax, QWORD PTR [rdi-2400]
mov rdx, QWORD PTR [rdi-2392]
shld rdx, rax, 36
and rdx, r15
mov QWORD PTR [rdi+792], rdx
mov rax, QWORD PTR [rdi-2392]
mov rdx, QWORD PTR [rdi-2384]
shld rdx, rax, 48
and rdx, r15
mov QWORD PTR [rdi+824], rdx
mov rax, QWORD PTR [rdi-2384]
mov rdx, QWORD PTR [rdi-2376]
shld rdx, rax, 60
and rdx, r15
mov QWORD PTR [rdi+856], rdx
mov rax, QWORD PTR [rdi-2384]
mov rdx, QWORD PTR [rdi-2376]
shld rdx, rax, 8
and rdx, r15
mov QWORD PTR [rdi+888], rdx
mov rax, QWORD PTR [rdi-2376]
mov rdx, QWORD PTR [rdi-2368]
shld rdx, rax, 20
and rdx, r15
mov QWORD PTR [rdi+920], rdx
mov rax, QWORD PTR [rdi-2368]
mov rdx, QWORD PTR [rdi-2360]
shld rdx, rax, 32
and rdx, r15
mov QWORD PTR [rdi+952], rdx
mov rax, QWORD PTR [rdi-2360]
mov rdx, QWORD PTR [rdi-2352]
shld rdx, rax, 44
and rdx, r15
mov QWORD PTR [rdi+984], rdx
mov rax, QWORD PTR [rdi-2352]
shr rax, 8
and rax, r15
mov QWORD PTR [rdi+1016], rax
mov QWORD PTR [rdi+688], 0
mov QWORD PTR [rdi+720], 0
mov QWORD PTR [rdi+752], 0
mov QWORD PTR [rdi+784], 0
mov QWORD PTR [rdi+816], 0
mov QWORD PTR [rdi+848], 0
mov QWORD PTR [rdi+880], 0
mov QWORD PTR [rdi+912], 0
mov QWORD PTR [rdi+944], 0
mov QWORD PTR [rdi+976], 0
mov QWORD PTR [rdi+1008], 0
vmovdqu64 ymm0, YMMWORD PTR [rdi+672]
vmovdqu64 ymm2, YMMWORD PTR [rdi+704]
vmovdqu64 ymm3, YMMWORD PTR [rdi+736]
vmovdqu64 ymm4, YMMWORD PTR [rdi+768]
vmovdqu64 ymm5, YMMWORD PTR [rdi+800]
vmovdqu64 ymm6, YMMWORD PTR [rdi+832]
vmovdqu64 ymm7, YMMWORD PTR [rdi+864]
vmovdqu64 ymm8, YMMWORD PTR [rdi+896]
vmovdqu64 ymm9, YMMWORD PTR [rdi+928]
vmovdqu64 ymm11, YMMWORD PTR [rdi+960]
vmovdqu64 ymm12, YMMWORD PTR [rdi+992]
vpaddq ymm12, ymm12, ymm27
movabs rax, -4503599627370496
mov QWORD PTR [rdi+160], rax
mov QWORD PTR [rdi+192], 0
mov QWORD PTR [rdi+168], rax
mov QWORD PTR [rdi+200], 0
mov QWORD PTR [rdi+176], rax
mov QWORD PTR [rdi+208], 0
mov QWORD PTR [rdi+184], rax
mov QWORD PTR [rdi+216], 0
mov eax, 15
kmovw k1, eax
mov eax, 0
kmovw k2, eax
mov r9, QWORD PTR [rdi-3352]
neg r9
mov r12, r9
and r12d, 67108863
mov rax, r9
shr rax, 26
mov QWORD PTR [rdi+32], rax
shl r9, 38
shr r9, 32
mov rbx, QWORD PTR [rdi-3280]
neg rbx
mov eax, ebx
and eax, 67108863
mov QWORD PTR [rdi+24], rax
mov rax, rbx
shr rax, 26
mov QWORD PTR [rdi+40], rax
shl rbx, 38
shr rbx, 31
or rbx, QWORD PTR [rdi]
xor r11d, r11d
xor r10d, r10d
mov eax, 24
kmovw k3, eax
20:
mov rax, r9
test rbx, 128
cmove rax, r10
mov rcx, rbx
sar rcx, 1
mov rdx, r11
sar rdx, 63
lea rsi, QWORD PTR [r11+1]
mov r8, r11
neg r8
cmp rdx, rax
cmovb r9, rcx
cmovb rsi, r8
xor rax, rdx
sub rcx, rax
lea r13, QWORD PTR [r12+r12*2]
xor r13, 2
mov rbx, r9
test rcx, 128
cmove rbx, r10
mov r11, rcx
sar r11, 1
mov rax, rsi
sar rax, 63
lea rdx, QWORD PTR [rsi+1]
mov r8, rsi
neg r8
cmp rax, rbx
cmovb r9, r11
cmovb rdx, r8
xor rbx, rax
sub r11, rbx
vmovdqu64 ymm17, YMMWORD PTR [rdi+160]
vmovdqu64 ymm18, YMMWORD PTR [rdi+192]
vpaddq ymm19, ymm17, ymm18
vpsraq ymm19, ymm19, 1
vpsubq ymm19, ymm19, ymm27
vpandq ymm17, ymm17, ymm26
vpandq ymm18, ymm18, ymm26
vpermq ymm23, ymm0, 177
vpxorq ymm22, ymm22, ymm22
vpmadd52luq ymm22, ymm17, ymm0
vpmadd52luq ymm22, ymm18, ymm23
vpandq ymm21, ymm22, ymm26
vpxorq ymm20, ymm20, ymm20
vpmadd52luq ymm20, ymm21, ymm28
vpandq ymm20, ymm20, ymm29
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+320]
vpsrlq ymm21, ymm22, 52
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm0
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm0
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+320]
vpermq ymm24, ymm2, 177
vpmadd52luq ymm22, ymm17, ymm2
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+352]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm0, ymm22, ymm26
vmovdqu64 YMMWORD PTR [rdi+224], ymm0
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov rcx, r9
test r11, 128
cmove rcx, r10
mov rsi, r11
sar rsi, 1
mov rbx, rdx
sar rbx, 63
lea rax, QWORD PTR [rdx+1]
mov r8, rdx
neg r8
cmp rbx, rcx
cmovb r9, rsi
cmovb rax, r8
xor rcx, rbx
sub rsi, rcx
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov r11, r9
test rsi, 128
cmove r11, r10
mov rdx, rsi
sar rdx, 1
mov rcx, rax
sar rcx, 63
lea rbx, QWORD PTR [rax+1]
mov r8, rax
neg r8
cmp rcx, r11
cmovb r9, rdx
cmovb rbx, r8
xor r11, rcx
sub rdx, r11
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm2
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm2
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+352]
vpermq ymm23, ymm3, 177
vpmadd52luq ymm22, ymm17, ymm3
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+384]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm2, ymm22, ymm26
vmovdqu64 YMMWORD PTR [rdi+256], ymm2
mov r14, r12
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov rsi, r9
test rdx, 128
cmove rsi, r10
mov rax, rdx
sar rax, 1
mov r11, rbx
sar r11, 63
lea rcx, QWORD PTR [rbx+1]
mov r8, rbx
neg r8
cmp r11, rsi
cmovb r9, rax
cmovb rcx, r8
xor rsi, r11
sub rax, rsi
mov QWORD PTR [rdi+48], r13
mov rdx, r9
test rax, 128
cmove rdx, r10
mov rbx, rax
sar rbx, 1
mov rsi, rcx
sar rsi, 63
lea r11, QWORD PTR [rcx+1]
mov r8, rcx
neg r8
cmp rsi, rdx
cmovb r9, rbx
cmovb r11, r8
xor rdx, rsi
sub rbx, rdx
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm3
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm3
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+384]
vpermq ymm24, ymm4, 177
vpmadd52luq ymm22, ymm17, ymm4
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+416]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm3, ymm22, ymm26
vmovdqu64 YMMWORD PTR [rdi+288], ymm3
mov r14, QWORD PTR [rdi+24]
imul r14, r13
mov r15, QWORD PTR [rdi+32]
imul r14, r15
mov rax, r9
test rbx, 128
cmove rax, r10
mov rcx, rbx
sar rcx, 1
mov rdx, r11
sar rdx, 63
lea rsi, QWORD PTR [r11+1]
mov r8, r11
neg r8
cmp rdx, rax
cmovb r9, rcx
cmovb rsi, r8
xor rax, rdx
sub rcx, rax
mov r15, QWORD PTR [rdi+40]
sub r15, r14
and r15d, 33554431
mov rbx, r9
test rcx, 128
cmove rbx, r10
mov r11, rcx
sar r11, 1
mov rax, rsi
sar rax, 63
lea rdx, QWORD PTR [rsi+1]
mov r8, rsi
neg r8
cmp rax, rbx
cmovb r9, r11
cmovb rdx, r8
xor rbx, rax
sub r11, rbx
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm4
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm4
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+416]
vpermq ymm23, ymm5, 177
vpmadd52luq ymm22, ymm17, ymm5
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+448]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm4, ymm22, ymm26
shl r15, 6
mov QWORD PTR [rdi+56], r15
add r15, r15
mov QWORD PTR [rdi+64], r15
mov rcx, r9
test r11, 128
cmove rcx, r10
mov rsi, r11
sar rsi, 1
mov rbx, rdx
sar rbx, 63
lea rax, QWORD PTR [rdx+1]
mov r8, rdx
neg r8
cmp rbx, rcx
cmovb r9, rsi
cmovb rax, r8
xor rcx, rbx
sub rsi, rcx
mov r11, r9
test rsi, 128
cmove r11, r10
mov rdx, rsi
sar rdx, 1
mov rcx, rax
sar rcx, 63
lea rbx, QWORD PTR [rax+1]
mov r8, rax
neg r8
cmp rcx, r11
cmovb r9, rdx
cmovb rbx, r8
xor r11, rcx
sub rdx, r11
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm5
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm5
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+448]
vpermq ymm24, ymm6, 177
vpmadd52luq ymm22, ymm17, ymm6
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+480]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm5, ymm22, ymm26
mov rsi, r9
test rdx, 128
cmove rsi, r10
mov rax, rdx
sar rax, 1
mov r11, rbx
sar r11, 63
lea rcx, QWORD PTR [rbx+1]
mov r8, rbx
neg r8
cmp r11, rsi
cmovb r9, rax
cmovb rcx, r8
xor rsi, r11
sub rax, rsi
mov rdx, r9
test rax, 128
cmove rdx, r10
mov rbx, rax
sar rbx, 1
mov rsi, rcx
sar rsi, 63
lea r11, QWORD PTR [rcx+1]
mov r8, rcx
neg r8
cmp rsi, rdx
cmovb r9, rbx
cmovb r11, r8
xor rdx, rsi
sub rbx, rdx
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm6
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm6
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+480]
vpermq ymm23, ymm7, 177
vpmadd52luq ymm22, ymm17, ymm7
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+512]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm6, ymm22, ymm26
mov rax, r9
test rbx, 128
cmove rax, r10
mov rcx, rbx
sar rcx, 1
mov rdx, r11
sar rdx, 63
lea rsi, QWORD PTR [r11+1]
mov r8, r11
neg r8
cmp rdx, rax
cmovb r9, rcx
cmovb rsi, r8
xor rax, rdx
sub rcx, rax
mov rbx, r9
test rcx, 128
cmove rbx, r10
mov r11, rcx
sar r11, 1
mov rax, rsi
sar rax, 63
lea rdx, QWORD PTR [rsi+1]
mov r8, rsi
neg r8
cmp rax, rbx
cmovb r9, r11
cmovb rdx, r8
xor rbx, rax
sub r11, rbx
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm7
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm7
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+512]
vpermq ymm24, ymm8, 177
vpmadd52luq ymm22, ymm17, ymm8
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+544]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm7, ymm22, ymm26
mov rcx, r9
test r11, 128
cmove rcx, r10
mov rsi, r11
sar rsi, 1
mov rbx, rdx
sar rbx, 63
lea rax, QWORD PTR [rdx+1]
mov r8, rdx
neg r8
cmp rbx, rcx
cmovb r9, rsi
cmovb rax, r8
xor rcx, rbx
sub rsi, rcx
mov r11, r9
test rsi, 128
cmove r11, r10
mov rdx, rsi
sar rdx, 1
mov rcx, rax
sar rcx, 63
lea rbx, QWORD PTR [rax+1]
mov r8, rax
neg r8
cmp rcx, r11
cmovb r9, rdx
cmovb rbx, r8
xor r11, rcx
sub rdx, r11
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm8
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm8
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+544]
vpermq ymm23, ymm9, 177
vpmadd52luq ymm22, ymm17, ymm9
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+576]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm8, ymm22, ymm26
mov rsi, r9
test rdx, 128
cmove rsi, r10
mov rax, rdx
sar rax, 1
mov r11, rbx
sar r11, 63
lea rcx, QWORD PTR [rbx+1]
mov r8, rbx
neg r8
cmp r11, rsi
cmovb r9, rax
cmovb rcx, r8
xor rsi, r11
sub rax, rsi
mov rdx, r9
test rax, 128
cmove rdx, r10
mov rbx, rax
sar rbx, 1
mov rsi, rcx
sar rsi, 63
lea r11, QWORD PTR [rcx+1]
mov r8, rcx
neg r8
cmp rsi, rdx
cmovb r9, rbx
cmovb r11, r8
xor rdx, rsi
sub rbx, rdx
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm9
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm9
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+576]
vpermq ymm24, ymm11, 177
vpmadd52luq ymm22, ymm17, ymm11
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+608]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm9, ymm22, ymm26
mov rax, r9
test rbx, 128
cmove rax, r10
mov rcx, rbx
sar rcx, 1
mov rdx, r11
sar rdx, 63
lea rsi, QWORD PTR [r11+1]
mov r8, r11
neg r8
cmp rdx, rax
cmovb r9, rcx
cmovb rsi, r8
xor rax, rdx
sub rcx, rax
mov rbx, r9
test rcx, 128
cmove rbx, r10
mov r11, rcx
sar r11, 1
mov rax, rsi
sar rax, 63
lea rdx, QWORD PTR [rsi+1]
mov r8, rsi
neg r8
cmp rax, rbx
cmovb r9, r11
cmovb rdx, r8
xor rbx, rax
sub r11, rbx
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm11
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm11
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+608]
vpermq ymm23, ymm12, 177
vpmadd52luq ymm22, ymm17, ymm12
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+640]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm11, ymm22, ymm26
mov rcx, r9
test r11, 128
cmove rcx, r10
mov rsi, r11
sar rsi, 1
mov rbx, rdx
sar rbx, 63
lea rax, QWORD PTR [rdx+1]
mov r8, rdx
neg r8
cmp rbx, rcx
cmovb r9, rsi
cmovb rax, r8
xor rcx, rbx
sub rsi, rcx
mov r11, r9
test rsi, 128
cmove r11, r10
mov rdx, rsi
sar rdx, 1
mov rcx, rax
sar rcx, 63
lea rbx, QWORD PTR [rax+1]
mov r8, rax
neg r8
cmp rcx, r11
cmovb r9, rdx
cmovb rbx, r8
xor r11, rcx
sub rdx, r11
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm12
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm12
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+640]
vpsubq ymm22, ymm22, ymm19
vpaddq ymm12, ymm22, ymm21
mov rsi, r9
test rdx, 128
cmove rsi, r10
mov rax, rdx
sar rax, 1
mov r11, rbx
sar r11, 63
lea rcx, QWORD PTR [rbx+1]
mov r8, rbx
neg r8
cmp r11, rsi
cmovb r9, rax
cmovb rcx, r8
xor rsi, r11
sub rax, rsi
mov rdx, r9
test rax, 128
cmove rdx, r10
mov rbx, rax
sar rbx, 1
mov rsi, rcx
sar rsi, 63
lea r11, QWORD PTR [rcx+1]
mov r8, rcx
neg r8
cmp rsi, rdx
cmovb r9, rbx
cmovb r11, r8
xor rdx, rsi
sub rbx, rdx
mov rax, r9
test rbx, 128
cmove rax, r10
mov rcx, rbx
sar rcx, 1
mov rdx, r11
sar rdx, 63
lea rsi, QWORD PTR [r11+1]
mov r8, r11
neg r8
cmp rdx, rax
cmovb r9, rcx
cmovb rsi, r8
xor rax, rdx
sub rcx, rax
mov rbx, r9
test rcx, 128
cmove rbx, r10
mov r11, rcx
sar r11, 1
mov rax, rsi
sar rax, 63
lea rdx, QWORD PTR [rsi+1]
mov r8, rsi
neg r8
cmp rax, rbx
cmovb r9, r11
cmovb rdx, r8
xor rbx, rax
sub r11, rbx
movabs r12, 4294967296
lea r13, QWORD PTR [r9+r12*1]
sar r13, 33
lea r14, QWORD PTR [r11+r12*2]
sar r14, 34
mov QWORD PTR [rdi+120], r9
mov QWORD PTR [rdi+128], r11
mov r15, r13
mov r12, QWORD PTR [rdi+56]
imul r15, r12
add r15, r9
and r15d, 2147483584
mov r12, r14
mov rcx, QWORD PTR [rdi+64]
imul r12, rcx
add r12, r11
and r12d, -128
mov r9, r15
mov rcx, r12
or rcx, QWORD PTR [rdi]
shr r15, 6
shr r12, 7
mov QWORD PTR [rdi+72], r12
mov rsi, r9
test rcx, 128
cmove rsi, r10
mov rbx, rcx
sar rbx, 1
mov rax, rdx
sar rax, 63
lea r8, QWORD PTR [rdx+1]
mov r11, rdx
neg r11
cmp rax, rsi
cmovb r9, rbx
cmovb r8, r11
xor rsi, rax
sub rbx, rsi
lea r12, QWORD PTR [r13+r13*1]
neg r12
mov QWORD PTR [rdi+104], r12
mov rcx, r9
test rbx, 128
cmove rcx, r10
mov rdx, rbx
sar rdx, 1
mov rsi, r8
sar rsi, 63
lea rax, QWORD PTR [r8+1]
mov r11, r8
neg r11
cmp rsi, rcx
cmovb r9, rdx
cmovb rax, r11
xor rcx, rsi
sub rdx, rcx
lea r12, QWORD PTR [r14+r14*1]
neg r12
mov QWORD PTR [rdi+112], r12
mov rbx, r9
test rdx, 128
cmove rbx, r10
mov r8, rdx
sar r8, 1
mov rcx, rax
sar rcx, 63
lea rsi, QWORD PTR [rax+1]
mov r11, rax
neg r11
cmp rcx, rbx
cmovb r9, r8
cmovb rsi, r11
xor rbx, rcx
sub r8, rbx
mov r12, QWORD PTR [rdi+24]
imul r13, r12
mov r12, QWORD PTR [rdi+120]
and r12, -64
shl r12, 20
sub r12, r13
mov rdx, r9
test r8, 128
cmove rdx, r10
mov rax, r8
sar rax, 1
mov rbx, rsi
sar rbx, 63
lea rcx, QWORD PTR [rsi+1]
mov r11, rsi
neg r11
cmp rbx, rdx
cmovb r9, rax
cmovb rcx, r11
xor rdx, rbx
sub rax, rdx
mov r13, QWORD PTR [rdi+48]
imul r12, r13
shl r12, 32
sar r12, 32
add r12, r12
neg r12
mov QWORD PTR [rdi+88], r12
mov r8, r9
test rax, 128
cmove r8, r10
mov rsi, rax
sar rsi, 1
mov rdx, rcx
sar rdx, 63
lea rbx, QWORD PTR [rcx+1]
mov r11, rcx
neg r11
cmp rdx, r8
cmovb r9, rsi
cmovb rbx, r11
xor r8, rdx
sub rsi, r8
mov r12, QWORD PTR [rdi+24]
imul r14, r12
mov r12, QWORD PTR [rdi+128]
and r12, -128
shl r12, 19
sub r12, r14
mov rax, r9
test rsi, 128
cmove rax, r10
mov rcx, rsi
sar rcx, 1
mov r8, rbx
sar r8, 63
lea rdx, QWORD PTR [rbx+1]
mov r11, rbx
neg r11
cmp r8, rax
cmovb r9, rcx
cmovb rdx, r11
xor rax, r8
sub rcx, rax
mov r13, QWORD PTR [rdi+48]
imul r12, r13
shl r12, 32
sar r12, 32
add r12, r12
neg r12
mov QWORD PTR [rdi+96], r12
mov rsi, r9
test rcx, 128
cmove rsi, r10
mov rbx, rcx
sar rbx, 1
mov rax, rdx
sar rax, 63
lea r8, QWORD PTR [rdx+1]
mov r11, rdx
neg r11
cmp rax, rsi
cmovb r9, rbx
cmovb r8, r11
xor rsi, rax
sub rbx, rsi
lea r13, QWORD PTR [r15+r15*2]
xor r13, 2
mov rcx, r9
test rbx, 128
cmove rcx, r10
mov rdx, rbx
sar rdx, 1
mov rsi, r8
sar rsi, 63
lea rax, QWORD PTR [r8+1]
mov r11, r8
neg r11
cmp rsi, rcx
cmovb r9, rdx
cmovb rax, r11
xor rcx, rsi
sub rdx, rcx
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov rbx, r9
test rdx, 128
cmove rbx, r10
mov r8, rdx
sar r8, 1
mov rcx, rax
sar rcx, 63
lea rsi, QWORD PTR [rax+1]
mov r11, rax
neg r11
cmp rcx, rbx
cmovb r9, r8
cmovb rsi, r11
xor rbx, rcx
sub r8, rbx
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov rdx, r9
test r8, 128
cmove rdx, r10
mov rax, r8
sar rax, 1
mov rbx, rsi
sar rbx, 63
lea rcx, QWORD PTR [rsi+1]
mov r11, rsi
neg r11
cmp rbx, rdx
cmovb r9, rax
cmovb rcx, r11
xor rdx, rbx
sub rax, rdx
mov r14, r15
imul r14, r13
neg r14
add r14, 2
imul r13, r14
mov r8, r9
test rax, 128
cmove r8, r10
mov rsi, rax
sar rsi, 1
mov rdx, rcx
sar rdx, 63
lea rbx, QWORD PTR [rcx+1]
mov r11, rcx
neg r11
cmp rdx, r8
cmovb r9, rsi
cmovb rbx, r11
xor r8, rdx
sub rsi, r8
mov QWORD PTR [rdi+80], r13
mov rax, r9
test rsi, 128
cmove rax, r10
mov rcx, rsi
sar rcx, 1
mov r8, rbx
sar r8, 63
lea rdx, QWORD PTR [rbx+1]
mov r11, rbx
neg r11
cmp r8, rax
cmovb r9, rcx
cmovb rdx, r11
xor rax, r8
sub rcx, rax
mov rsi, r9
test rcx, 128
cmove rsi, r10
mov rbx, rcx
sar rbx, 1
mov rax, rdx
sar rax, 63
lea r8, QWORD PTR [rdx+1]
mov r11, rdx
neg r11
cmp rax, rsi
cmovb r9, rbx
cmovb r8, r11
xor rsi, rax
sub rbx, rsi
mov rcx, r9
test rbx, 128
cmove rcx, r10
mov rdx, rbx
sar rdx, 1
mov rsi, r8
sar rsi, 63
lea rax, QWORD PTR [r8+1]
mov r11, r8
neg r11
cmp rsi, rcx
cmovb r9, rdx
cmovb rax, r11
xor rcx, rsi
sub rdx, rcx
mov rbx, r9
test rdx, 128
cmove rbx, r10
mov r8, rdx
sar r8, 1
mov rcx, rax
sar rcx, 63
lea rsi, QWORD PTR [rax+1]
mov r11, rax
neg r11
cmp rcx, rbx
cmovb r9, r8
cmovb rsi, r11
xor rbx, rcx
sub r8, rbx
mov rdx, r9
test r8, 128
cmove rdx, r10
mov rax, r8
sar rax, 1
mov rbx, rsi
sar rbx, 63
lea rcx, QWORD PTR [rsi+1]
mov r11, rsi
neg r11
cmp rbx, rdx
cmovb r9, rax
cmovb rcx, r11
xor rdx, rbx
sub rax, rdx
mov r8, r9
test rax, 128
cmove r8, r10
mov rsi, rax
sar rsi, 1
mov rdx, rcx
sar rdx, 63
lea rbx, QWORD PTR [rcx+1]
mov r11, rcx
neg r11
cmp rdx, r8
cmovb r9, rsi
cmovb rbx, r11
xor r8, rdx
sub rsi, r8
mov rax, r9
test rsi, 128
cmove rax, r10
mov rcx, rsi
sar rcx, 1
mov r8, rbx
sar r8, 63
lea rdx, QWORD PTR [rbx+1]
mov r11, rbx
neg r11
cmp r8, rax
cmovb r9, rcx
cmovb rdx, r11
xor rax, r8
sub rcx, rax
mov rsi, r9
test rcx, 128
cmove rsi, r10
mov rbx, rcx
sar rbx, 1
mov rax, rdx
sar rax, 63
lea r8, QWORD PTR [rdx+1]
mov r11, rdx
neg r11
cmp rax, rsi
cmovb r9, rbx
cmovb r8, r11
xor rsi, rax
sub rbx, rsi
mov rcx, r9
test rbx, 128
cmove rcx, r10
mov rdx, rbx
sar rdx, 1
mov rsi, r8
sar rsi, 63
lea rax, QWORD PTR [r8+1]
mov r11, r8
neg r11
cmp rsi, rcx
cmovb r9, rdx
cmovb rax, r11
xor rcx, rsi
sub rdx, rcx
mov rbx, r9
test rdx, 128
cmove rbx, r10
mov r8, rdx
sar r8, 1
mov rcx, rax
sar rcx, 63
lea rsi, QWORD PTR [rax+1]
mov r11, rax
neg r11
cmp rcx, rbx
cmovb r9, r8
cmovb rsi, r11
xor rbx, rcx
sub r8, rbx
mov rdx, r9
test r8, 128
cmove rdx, r10
mov rax, r8
sar rax, 1
mov rbx, rsi
sar rbx, 63
lea rcx, QWORD PTR [rsi+1]
mov r11, rsi
neg r11
cmp rbx, rdx
cmovb r9, rax
cmovb rcx, r11
xor rdx, rbx
sub rax, rdx
mov r8, r9
test rax, 128
cmove r8, r10
mov rsi, rax
sar rsi, 1
mov rdx, rcx
sar rdx, 63
lea rbx, QWORD PTR [rcx+1]
mov r11, rcx
neg r11
cmp rdx, r8
cmovb r9, rsi
cmovb rbx, r11
xor r8, rdx
sub rsi, r8
mov rax, r9
test rsi, 128
cmove rax, r10
mov rcx, rsi
sar rcx, 1
mov r8, rbx
sar r8, 63
lea rdx, QWORD PTR [rbx+1]
mov r11, rbx
neg r11
cmp r8, rax
cmovb r9, rcx
cmovb rdx, r11
xor rax, r8
sub rcx, rax
mov rsi, r9
test rcx, 128
cmove rsi, r10
mov rbx, rcx
sar rbx, 1
mov rax, rdx
sar rax, 63
lea r8, QWORD PTR [rdx+1]
mov r11, rdx
neg r11
cmp rax, rsi
cmovb r9, rbx
cmovb r8, r11
xor rsi, rax
sub rbx, rsi
mov QWORD PTR [rdi+16], r8
movabs r12, 8589934592
lea r13, QWORD PTR [r9+r12*1]
sar r13, 34
lea r14, QWORD PTR [rbx+r12*2]
sar r14, 35
mov r15, r13
mov r10, QWORD PTR [rdi+72]
imul r15, r10
and r9, -64
shl r9, 19
sub r9, r15
mov r10, QWORD PTR [rdi+80]
imul r9, r10
shl r9, 32
sar r9, 32
mov r15, r14
mov r10, QWORD PTR [rdi+72]
imul r15, r10
and rbx, -128
shl rbx, 18
sub rbx, r15
mov r10, QWORD PTR [rdi+80]
imul rbx, r10
shl rbx, 32
sar rbx, 32
mov r12, r9
mov r10, QWORD PTR [rdi+88]
imul r12, r10
mov r11, r13
mov r10, QWORD PTR [rdi+96]
imul r11, r10
add r12, r11
mov r15, r9
mov r10, QWORD PTR [rdi+104]
imul r15, r10
mov r11, r13
mov r10, QWORD PTR [rdi+112]
imul r11, r10
add r15, r11
mov rcx, rbx
mov r10, QWORD PTR [rdi+88]
imul rcx, r10
mov r11, r14
mov r10, QWORD PTR [rdi+96]
imul r11, r10
add rcx, r11
mov rsi, rbx
mov r10, QWORD PTR [rdi+104]
imul rsi, r10
mov r11, r14
mov r10, QWORD PTR [rdi+112]
imul r11, r10
add rsi, r11
mov QWORD PTR [rdi+160], r12
mov QWORD PTR [rdi+168], rsi
mov QWORD PTR [rdi+176], r12
mov QWORD PTR [rdi+184], rsi
mov QWORD PTR [rdi+192], r15
mov QWORD PTR [rdi+200], rcx
mov QWORD PTR [rdi+208], r15
mov QWORD PTR [rdi+216], rcx
mov rax, r12
shr rax, 63
lea rax, QWORD PTR [rax+rax*4]
mov rdx, rsi
shr rdx, 63
lea rdx, QWORD PTR [rdx+rdx*4]
add rdx, rdx
add rax, rdx
kmovw k1, eax
mov rax, r15
shr rax, 63
lea rax, QWORD PTR [rax+rax*4]
mov rdx, rcx
shr rdx, 63
lea rdx, QWORD PTR [rdx+rdx*4]
add rdx, rdx
add rax, rdx
kmovw k2, eax
mov rax, QWORD PTR [rdi+224]
mul r12
mov r9, rax
mov r13, rdx
mov r11, r12
sar r11, 63
and r11, QWORD PTR [rdi+224]
sub r13, r11
mov rax, QWORD PTR [rdi+232]
mul r15
add r9, rax
adc r13, rdx
mov r11, r15
sar r11, 63
and r11, QWORD PTR [rdi+232]
sub r13, r11
shld r13, r9, 12
mov r11, QWORD PTR [rdi+256]
imul r11, r12
add r13, r11
mov r11, QWORD PTR [rdi+264]
imul r11, r15
add r13, r11
mov r11, QWORD PTR [rdi+288]
imul r11, r12
mov r14, QWORD PTR [rdi+296]
imul r14, r15
add r11, r14
shl r11, 52
add r13, r11
mov r10, r13
mov rax, QWORD PTR [rdi+224]
mul rcx
mov r9, rax
mov r13, rdx
mov r11, rcx
sar r11, 63
and r11, QWORD PTR [rdi+224]
sub r13, r11
mov rax, QWORD PTR [rdi+232]
mul rsi
add r9, rax
adc r13, rdx
mov r11, rsi
sar r11, 63
and r11, QWORD PTR [rdi+232]
sub r13, r11
shld r13, r9, 12
mov r11, QWORD PTR [rdi+256]
imul r11, rcx
add r13, r11
mov r11, QWORD PTR [rdi+264]
imul r11, rsi
add r13, r11
mov r11, QWORD PTR [rdi+288]
imul r11, rcx
mov r14, QWORD PTR [rdi+296]
imul r14, rsi
add r11, r14
shl r11, 52
add r13, r11
mov rbx, r13
mov r9, r10
shl r9, 38
shr r9, 32
mov r12, r10
and r12d, 67108863
shr r10, 26
mov QWORD PTR [rdi+32], r10
mov eax, ebx
and eax, 67108863
mov QWORD PTR [rdi+24], rax
mov rax, rbx
shr rax, 26
mov QWORD PTR [rdi+40], rax
shl rbx, 38
shr rbx, 31
or rbx, QWORD PTR [rdi]
mov r11, QWORD PTR [rdi+16]
xor r10d, r10d
kmovw eax, k3
sub rax, 1
kmovw k3, eax
jne 20b
vmovdqu64 ymm17, YMMWORD PTR [rdi+160]
vmovdqu64 ymm18, YMMWORD PTR [rdi+192]
vpaddq ymm19, ymm17, ymm18
vpsraq ymm19, ymm19, 1
vpsubq ymm19, ymm19, ymm27
vpandq ymm17, ymm17, ymm26
vpandq ymm18, ymm18, ymm26
vpermq ymm23, ymm0, 177
vpxorq ymm22, ymm22, ymm22
vpmadd52luq ymm22, ymm17, ymm0
vpmadd52luq ymm22, ymm18, ymm23
vpandq ymm21, ymm22, ymm26
vpxorq ymm20, ymm20, ymm20
vpmadd52luq ymm20, ymm21, ymm28
vpandq ymm20, ymm20, ymm29
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+320]
vpsrlq ymm21, ymm22, 52
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm0
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm0
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+320]
vpermq ymm24, ymm2, 177
vpmadd52luq ymm22, ymm17, ymm2
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+352]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm0, ymm22, ymm26
vmovdqu64 YMMWORD PTR [rdi+224], ymm0
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm2
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm2
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+352]
vpermq ymm23, ymm3, 177
vpmadd52luq ymm22, ymm17, ymm3
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+384]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm2, ymm22, ymm26
vmovdqu64 YMMWORD PTR [rdi+256], ymm2
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm3
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm3
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+384]
vpermq ymm24, ymm4, 177
vpmadd52luq ymm22, ymm17, ymm4
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+416]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm3, ymm22, ymm26
vmovdqu64 YMMWORD PTR [rdi+288], ymm3
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm4
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm4
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+416]
vpermq ymm23, ymm5, 177
vpmadd52luq ymm22, ymm17, ymm5
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+448]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm4, ymm22, ymm26
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm5
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm5
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+448]
vpermq ymm24, ymm6, 177
vpmadd52luq ymm22, ymm17, ymm6
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+480]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm5, ymm22, ymm26
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm6
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm6
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+480]
vpermq ymm23, ymm7, 177
vpmadd52luq ymm22, ymm17, ymm7
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+512]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm6, ymm22, ymm26
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm7
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm7
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+512]
vpermq ymm24, ymm8, 177
vpmadd52luq ymm22, ymm17, ymm8
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+544]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm7, ymm22, ymm26
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm8
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm8
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+544]
vpermq ymm23, ymm9, 177
vpmadd52luq ymm22, ymm17, ymm9
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+576]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm8, ymm22, ymm26
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm9
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm9
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+576]
vpermq ymm24, ymm11, 177
vpmadd52luq ymm22, ymm17, ymm11
vpmadd52luq ymm22, ymm18, ymm24
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+608]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm9, ymm22, ymm26
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm11
vpsubq ymm22 {{k2}}, ymm22, ymm24
vpmadd52huq ymm22, ymm17, ymm11
vpmadd52huq ymm22, ymm18, ymm24
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+608]
vpermq ymm23, ymm12, 177
vpmadd52luq ymm22, ymm17, ymm12
vpmadd52luq ymm22, ymm18, ymm23
vpmadd52luq ymm22, ymm20, YMMWORD PTR [rdi+640]
vpaddq ymm22, ymm22, ymm21
vpsraq ymm21, ymm22, 52
vpandq ymm11, ymm22, ymm26
vpxorq ymm22, ymm22, ymm22
vpsubq ymm22 {{k1}}, ymm25, ymm12
vpsubq ymm22 {{k2}}, ymm22, ymm23
vpmadd52huq ymm22, ymm17, ymm12
vpmadd52huq ymm22, ymm18, ymm23
vpmadd52huq ymm22, ymm20, YMMWORD PTR [rdi+640]
vpsubq ymm22, ymm22, ymm19
vpaddq ymm12, ymm22, ymm21
vmovdqu64 YMMWORD PTR [rdi+672], ymm0
vmovdqu64 YMMWORD PTR [rdi+704], ymm2
vmovdqu64 YMMWORD PTR [rdi+736], ymm3
vmovdqu64 YMMWORD PTR [rdi+768], ymm4
vmovdqu64 YMMWORD PTR [rdi+800], ymm5
vmovdqu64 YMMWORD PTR [rdi+832], ymm6
vmovdqu64 YMMWORD PTR [rdi+864], ymm7
vmovdqu64 YMMWORD PTR [rdi+896], ymm8
vmovdqu64 YMMWORD PTR [rdi+928], ymm9
vmovdqu64 YMMWORD PTR [rdi+960], ymm11
vmovdqu64 YMMWORD PTR [rdi+992], ymm12
sub rdi, 4640
mov rax, QWORD PTR [rdi+5648]
sub rax, QWORD PTR [rdi+4776]
mov QWORD PTR [rdi+5648], rax
mov rax, QWORD PTR [rdi+5328]
mov rdx, QWORD PTR [rdi+5360]
shl rdx, 52
or rax, rdx
mov QWORD PTR [rdi+4960], rax
mov rax, QWORD PTR [rdi+5360]
shr rax, 12
mov rdx, QWORD PTR [rdi+5392]
shl rdx, 40
or rax, rdx
mov QWORD PTR [rdi+4968], rax
mov rax, QWORD PTR [rdi+5392]
shr rax, 24
mov rdx, QWORD PTR [rdi+5424]
shl rdx, 28
or rax, rdx
mov QWORD PTR [rdi+4976], rax
mov rax, QWORD PTR [rdi+5424]
shr rax, 36
mov rdx, QWORD PTR [rdi+5456]
shl rdx, 16
or rax, rdx
mov QWORD PTR [rdi+4984], rax
mov rax, QWORD PTR [rdi+5456]
shr rax, 48
mov rdx, QWORD PTR [rdi+5488]
shl rdx, 4
or rax, rdx
mov rdx, QWORD PTR [rdi+5520]
shl rdx, 56
or rax, rdx
mov QWORD PTR [rdi+4992], rax
mov rax, QWORD PTR [rdi+5520]
shr rax, 8
mov rdx, QWORD PTR [rdi+5552]
shl rdx, 44
or rax, rdx
mov QWORD PTR [rdi+5000], rax
mov rax, QWORD PTR [rdi+5552]
shr rax, 20
mov rdx, QWORD PTR [rdi+5584]
shl rdx, 32
or rax, rdx
mov QWORD PTR [rdi+5008], rax
mov rax, QWORD PTR [rdi+5584]
shr rax, 32
mov rdx, QWORD PTR [rdi+5616]
shl rdx, 20
or rax, rdx
mov QWORD PTR [rdi+5016], rax
mov rax, QWORD PTR [rdi+5616]
shr rax, 44
mov rdx, QWORD PTR [rdi+5648]
shl rdx, 8
or rax, rdx
mov QWORD PTR [rdi+5024], rax
mov rax, QWORD PTR [rdi+5648]
sar rax, 56
mov QWORD PTR [rdi+5032], rax
xor r8d, r8d
mov QWORD PTR [rdi+5040], r8
mov QWORD PTR [rdi+5048], r8
mov QWORD PTR [rdi+5056], r8
mov QWORD PTR [rdi+5064], r8
mov QWORD PTR [rdi+5072], r8
mov QWORD PTR [rdi+5080], r8
mov QWORD PTR [rdi+5088], r8
mov QWORD PTR [rdi+5096], r8
mov QWORD PTR [rdi+5104], r8
mov QWORD PTR [rdi+5112], r8
mov r8, QWORD PTR [rdi+5040]
sub r8, QWORD PTR [rdi+4960]
mov QWORD PTR [rdi+5040], r8
mov r8, QWORD PTR [rdi+5048]
sbb r8, QWORD PTR [rdi+4968]
mov QWORD PTR [rdi+5048], r8
mov r8, QWORD PTR [rdi+5056]
sbb r8, QWORD PTR [rdi+4976]
mov QWORD PTR [rdi+5056], r8
mov r8, QWORD PTR [rdi+5064]
sbb r8, QWORD PTR [rdi+4984]
mov QWORD PTR [rdi+5064], r8
mov r8, QWORD PTR [rdi+5072]
sbb r8, QWORD PTR [rdi+4992]
mov QWORD PTR [rdi+5072], r8
mov r8, QWORD PTR [rdi+5080]
sbb r8, QWORD PTR [rdi+5000]
mov QWORD PTR [rdi+5080], r8
mov r8, QWORD PTR [rdi+5088]
sbb r8, QWORD PTR [rdi+5008]
mov QWORD PTR [rdi+5088], r8
mov r8, QWORD PTR [rdi+5096]
sbb r8, QWORD PTR [rdi+5016]
mov QWORD PTR [rdi+5096], r8
mov r8, QWORD PTR [rdi+5104]
sbb r8, QWORD PTR [rdi+5024]
mov QWORD PTR [rdi+5104], r8
mov r8, QWORD PTR [rdi+5112]
sbb r8, QWORD PTR [rdi+5032]
mov QWORD PTR [rdi+5112], r8
mov rax, QWORD PTR [rdi+5312]
shr rax, 1
and eax, 1
sub rax, 1
mov rdx, QWORD PTR [rdi+4960]
mov r8, QWORD PTR [rdi+5040]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+4960], rdx
mov rdx, QWORD PTR [rdi+4968]
mov r8, QWORD PTR [rdi+5048]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+4968], rdx
mov rdx, QWORD PTR [rdi+4976]
mov r8, QWORD PTR [rdi+5056]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+4976], rdx
mov rdx, QWORD PTR [rdi+4984]
mov r8, QWORD PTR [rdi+5064]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+4984], rdx
mov rdx, QWORD PTR [rdi+4992]
mov r8, QWORD PTR [rdi+5072]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+4992], rdx
mov rdx, QWORD PTR [rdi+5000]
mov r8, QWORD PTR [rdi+5080]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+5000], rdx
mov rdx, QWORD PTR [rdi+5008]
mov r8, QWORD PTR [rdi+5088]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+5008], rdx
mov rdx, QWORD PTR [rdi+5016]
mov r8, QWORD PTR [rdi+5096]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+5016], rdx
mov rdx, QWORD PTR [rdi+5024]
mov r8, QWORD PTR [rdi+5104]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+5024], rdx
mov rdx, QWORD PTR [rdi+5032]
mov r8, QWORD PTR [rdi+5112]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+5032], rdx
xor r8d, r8d
mov QWORD PTR [rdi+5040], r8
mov QWORD PTR [rdi+5048], r8
mov QWORD PTR [rdi+5056], r8
mov QWORD PTR [rdi+5064], r8
mov QWORD PTR [rdi+5072], r8
mov QWORD PTR [rdi+5080], r8
mov QWORD PTR [rdi+5088], r8
mov QWORD PTR [rdi+5096], r8
mov QWORD PTR [rdi+5104], r8
mov ecx, 32
xor esi, esi
mov r8, QWORD PTR [rdi+5040]
mov rax, QWORD PTR [rdi+1288]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5040], r8
mov r8, QWORD PTR [rdi+5048]
mov rax, QWORD PTR [rdi+1296]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5048], r8
mov r8, QWORD PTR [rdi+5056]
mov rax, QWORD PTR [rdi+1304]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5056], r8
mov r8, QWORD PTR [rdi+5064]
mov rax, QWORD PTR [rdi+1312]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5064], r8
mov r8, QWORD PTR [rdi+5072]
mov rax, QWORD PTR [rdi+1320]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5072], r8
mov r8, QWORD PTR [rdi+5080]
mov rax, QWORD PTR [rdi+1328]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5080], r8
mov r8, QWORD PTR [rdi+5088]
mov rax, QWORD PTR [rdi+1336]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5088], r8
mov r8, QWORD PTR [rdi+5096]
mov rax, QWORD PTR [rdi+1344]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5096], r8
mov r8, QWORD PTR [rdi+5104]
mov rax, QWORD PTR [rdi+1352]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5104], r8
mov QWORD PTR [rdi+5112], rsi
mov r8, QWORD PTR [rdi+4960]
add r8, QWORD PTR [rdi+5040]
mov QWORD PTR [rdi+4960], r8
mov r8, QWORD PTR [rdi+4968]
adc r8, QWORD PTR [rdi+5048]
mov QWORD PTR [rdi+4968], r8
mov r8, QWORD PTR [rdi+4976]
adc r8, QWORD PTR [rdi+5056]
mov QWORD PTR [rdi+4976], r8
mov r8, QWORD PTR [rdi+4984]
adc r8, QWORD PTR [rdi+5064]
mov QWORD PTR [rdi+4984], r8
mov r8, QWORD PTR [rdi+4992]
adc r8, QWORD PTR [rdi+5072]
mov QWORD PTR [rdi+4992], r8
mov r8, QWORD PTR [rdi+5000]
adc r8, QWORD PTR [rdi+5080]
mov QWORD PTR [rdi+5000], r8
mov r8, QWORD PTR [rdi+5008]
adc r8, QWORD PTR [rdi+5088]
mov QWORD PTR [rdi+5008], r8
mov r8, QWORD PTR [rdi+5016]
adc r8, QWORD PTR [rdi+5096]
mov QWORD PTR [rdi+5016], r8
mov r8, QWORD PTR [rdi+5024]
adc r8, QWORD PTR [rdi+5104]
mov QWORD PTR [rdi+5024], r8
mov r8, QWORD PTR [rdi+5032]
adc r8, QWORD PTR [rdi+5112]
mov QWORD PTR [rdi+5032], r8
mov r8, QWORD PTR [rdi+4960]
mov rcx, QWORD PTR [rdi+4024]
imul rcx, r8
xor esi, esi
mov r8, QWORD PTR [rdi+4960]
mov rax, QWORD PTR [rdi+1288]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+4960], r8
mov r8, QWORD PTR [rdi+4968]
mov rax, QWORD PTR [rdi+1296]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+4968], r8
mov r8, QWORD PTR [rdi+4976]
mov rax, QWORD PTR [rdi+1304]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+4976], r8
mov r8, QWORD PTR [rdi+4984]
mov rax, QWORD PTR [rdi+1312]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+4984], r8
mov r8, QWORD PTR [rdi+4992]
mov rax, QWORD PTR [rdi+1320]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+4992], r8
mov r8, QWORD PTR [rdi+5000]
mov rax, QWORD PTR [rdi+1328]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5000], r8
mov r8, QWORD PTR [rdi+5008]
mov rax, QWORD PTR [rdi+1336]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5008], r8
mov r8, QWORD PTR [rdi+5016]
mov rax, QWORD PTR [rdi+1344]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5016], r8
mov r8, QWORD PTR [rdi+5024]
mov rax, QWORD PTR [rdi+1352]
mul rcx
add rax, rsi
adc rdx, 0
add r8, rax
adc rdx, 0
mov rsi, rdx
mov QWORD PTR [rdi+5024], r8
mov r8, QWORD PTR [rdi+5032]
add r8, rsi
mov QWORD PTR [rdi+5032], r8
xor r9d, r9d
mov r8, QWORD PTR [rdi+4968]
sub r8, QWORD PTR [rdi+1288]
mov QWORD PTR [rdi+2152], r8
mov r8, QWORD PTR [rdi+4976]
sbb r8, QWORD PTR [rdi+1296]
mov QWORD PTR [rdi+2160], r8
mov r8, QWORD PTR [rdi+4984]
sbb r8, QWORD PTR [rdi+1304]
mov QWORD PTR [rdi+2168], r8
mov r8, QWORD PTR [rdi+4992]
sbb r8, QWORD PTR [rdi+1312]
mov QWORD PTR [rdi+2176], r8
mov r8, QWORD PTR [rdi+5000]
sbb r8, QWORD PTR [rdi+1320]
mov QWORD PTR [rdi+2184], r8
mov r8, QWORD PTR [rdi+5008]
sbb r8, QWORD PTR [rdi+1328]
mov QWORD PTR [rdi+2192], r8
mov r8, QWORD PTR [rdi+5016]
sbb r8, QWORD PTR [rdi+1336]
mov QWORD PTR [rdi+2200], r8
mov r8, QWORD PTR [rdi+5024]
sbb r8, QWORD PTR [rdi+1344]
mov QWORD PTR [rdi+2208], r8
mov r8, QWORD PTR [rdi+5032]
sbb r8, QWORD PTR [rdi+1352]
mov QWORD PTR [rdi+2216], r8
mov rax, r9
sbb rax, 0
sbb rax, rax
xor rax, -1
mov rdx, QWORD PTR [rdi+2152]
mov r8, QWORD PTR [rdi+4968]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2152], rdx
mov rdx, QWORD PTR [rdi+2160]
mov r8, QWORD PTR [rdi+4976]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2160], rdx
mov rdx, QWORD PTR [rdi+2168]
mov r8, QWORD PTR [rdi+4984]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2168], rdx
mov rdx, QWORD PTR [rdi+2176]
mov r8, QWORD PTR [rdi+4992]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2176], rdx
mov rdx, QWORD PTR [rdi+2184]
mov r8, QWORD PTR [rdi+5000]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2184], rdx
mov rdx, QWORD PTR [rdi+2192]
mov r8, QWORD PTR [rdi+5008]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2192], rdx
mov rdx, QWORD PTR [rdi+2200]
mov r8, QWORD PTR [rdi+5016]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2200], rdx
mov rdx, QWORD PTR [rdi+2208]
mov r8, QWORD PTR [rdi+5024]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2208], rdx
mov rdx, QWORD PTR [rdi+2216]
mov r8, QWORD PTR [rdi+5032]
xor rdx, r8
and rdx, rax
xor rdx, r8
mov QWORD PTR [rdi+2216], rdx
mov rbx, QWORD PTR [rdi+5664]
mov r12, QWORD PTR [rdi+5672]
mov r13, QWORD PTR [rdi+5680]
mov r15, QWORD PTR [rdi+5688]
mov eax, 0
kmovw k1, eax
kmovw k2, eax
vzeroupper
ret"#,
    )
}
