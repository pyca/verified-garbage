// The functions of `src/internal/vg_p521_comb6_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_comb6_ifma:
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
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1776
	mov edx, 3160
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	call {vg_p521_limbs_ifma}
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
20:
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
	jne 20b
	lea r10, {VG_P521_ECDH_IFMA}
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
21:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3328]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm16, 244
	vpaddq ymm17 {k6}, ymm17, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm17 {k3}, ymm17, ymm30
	vmovdqu64 YMMWORD PTR [r11+7648], ymm17
	add r11, 32
	sub rcx, 1
	jne 21b
	mov eax, 3
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
22:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7648]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpsllq ymm30, ymm17, 1
	vpaddq ymm18 {k2}, ymm18, ymm30
	vpsubq ymm18 {k2}, ymm18, QWORD PTR [r11+7664]{1to4}
	vpxorq ymm19, ymm19, ymm19
	vmovdqa64 ymm30, ymm16
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm16, 230
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpaddq ymm19 {k3}, ymm19, ymm16
	vmovdqu64 YMMWORD PTR [r11+8000], ymm18
	vmovdqu64 YMMWORD PTR [r11+8352], ymm19
	add r11, 32
	sub rcx, 1
	jne 22b
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+8352]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 7
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
23:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm16, 212
	vpaddq ymm17 {k6}, ymm17, ymm30
	vpaddq ymm17 {k3}, ymm17, QWORD PTR [r11+7648]{1to4}
	vpermq ymm18, ymm17, 232
	vmovdqu64 YMMWORD PTR [r11+8704], ymm17
	vmovdqu64 YMMWORD PTR [r11+9056], ymm18
	add r11, 32
	sub rcx, 1
	jne 23b
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+9056]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_ifma}
	mov eax, 3
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
24:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8704]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vpxorq ymm18, ymm18, ymm18
	vpermq ymm30, ymm16, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm18 {k2}, ymm18, ymm30
	vpsllq ymm30, ymm17, 1
	vpaddq ymm18 {k2}, ymm18, ymm30
	vpaddq ymm18 {k3}, ymm18, QWORD PTR [r11+8000]{1to4}
	vpsubq ymm18 {k2}, ymm18, ymm16
	vpermq ymm19, ymm18, 160
	vmovdqu64 YMMWORD PTR [r11+9408], ymm18
	vmovdqu64 YMMWORD PTR [r11+9760], ymm19
	add r11, 32
	sub rcx, 1
	jne 24b
	lea r8, QWORD PTR [rdi+9408]
	lea r9, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+9408]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 12
	kmovw k6, eax
	mov eax, 14
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
25:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+7648]
	vmovdqu64 ymm18, YMMWORD PTR [r11+8704]
	vmovdqu64 ymm19, YMMWORD PTR [r11+3680]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, ymm16
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpermq ymm30, ymm16, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpermq ymm30, ymm19, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k4}, ymm20, ymm30
	vpsubq ymm20 {k4}, ymm20, ymm18
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm18, 229
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k2}, ymm21, ymm30
	vpermq ymm30, ymm19, 0
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21, ymm21, ymm30
	vpermq ymm30, ymm16, 84
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpermq ymm30, ymm18, 168
	vpsubq ymm21, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+10112], ymm20
	vmovdqu64 YMMWORD PTR [r11+10464], ymm21
	add r11, 32
	sub rcx, 1
	jne 25b
	lea r8, QWORD PTR [rdi+10112]
	lea r9, QWORD PTR [rdi+10464]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
26:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10112]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vmovdqa64 ymm18, ymm16
	vpermq ymm30, ymm17, 36
	vpsllq ymm30, ymm30, 1
	vpaddq ymm18 {k5}, ymm18, ymm30
	vpsubq ymm18 {k5}, ymm18, QWORD PTR [r11+10128]{1to4}
	vmovdqu64 YMMWORD PTR [r11+10816], ymm18
	add r11, 32
	sub rcx, 1
	jne 26b
	lea r8, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_carry_ifma}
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
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+5536], ymm16
	add r11, 32
	sub rcx, 1
	jne 27b
	call {vg_p521_plane_dbl_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+5888], ymm16
	add r11, 32
	sub rcx, 1
	jne 28b
	mov ebx, 86
29:
	call {vg_p521_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 29b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+6240], ymm16
	add r11, 32
	sub rcx, 1
	jne 210b
	mov ebx, 87
211:
	call {vg_p521_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 211b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+6592], ymm16
	add r11, 32
	sub rcx, 1
	jne 212b
	mov ebx, 87
213:
	call {vg_p521_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 213b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+6944], ymm16
	add r11, 32
	sub rcx, 1
	jne 214b
	mov ebx, 87
215:
	call {vg_p521_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 215b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
216:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+7296], ymm16
	add r11, 32
	sub rcx, 1
	jne 216b
	mov ebx, 87
217:
	call {vg_p521_plane_dbl_ifma}
	sub rbx, 1
	test rbx, rbx
	jne 217b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5536]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+6592]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6944]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, ymm16
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+6240]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+6592]{1to4}
	vpaddq ymm20 {k5}, ymm20, QWORD PTR [r11+6944]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+5544]{1to4}
	vpaddq ymm21 {k3}, ymm21, ymm17
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+6600]{1to4}
	vpaddq ymm21 {k5}, ymm21, QWORD PTR [r11+6952]{1to4}
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [r11+5552]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [r11+6256]{1to4}
	vpaddq ymm22 {k4}, ymm22, ymm18
	vpaddq ymm22 {k5}, ymm22, QWORD PTR [r11+6960]{1to4}
	vpxorq ymm23, ymm23, ymm23
	vpaddq ymm23 {k2}, ymm23, QWORD PTR [r11+5560]{1to4}
	vpaddq ymm23 {k3}, ymm23, QWORD PTR [r11+6264]{1to4}
	vpaddq ymm23 {k4}, ymm23, QWORD PTR [r11+6616]{1to4}
	vpaddq ymm23 {k5}, ymm23, ymm19
	vmovdqu64 YMMWORD PTR [r11+11168], ymm20
	vmovdqu64 YMMWORD PTR [r11+11520], ymm21
	vmovdqu64 YMMWORD PTR [r11+11872], ymm22
	vmovdqu64 YMMWORD PTR [r11+12224], ymm23
	add r11, 32
	sub rcx, 1
	jne 218b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12224]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11872]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+12576], ymm18
	add r11, 32
	sub rcx, 1
	jne 219b
	lea r8, QWORD PTR [rdi+11872]
	lea r9, QWORD PTR [rdi+12224]
	lea rdx, QWORD PTR [rdi+12224]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+12576]
	lea r9, QWORD PTR [rdi+12576]
	lea rdx, QWORD PTR [rdi+12928]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+11168]
	lea r9, QWORD PTR [rdi+11872]
	lea rdx, QWORD PTR [rdi+11872]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+11520]
	lea r9, QWORD PTR [rdi+11520]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+11520]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+11168]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+12224]
	lea r9, QWORD PTR [rdi+11168]
	lea rdx, QWORD PTR [rdi+12224]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
220:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11872]
	vmovdqa64 ymm18, ymm16
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+13632], ymm18
	add r11, 32
	sub rcx, 1
	jne 220b
	lea r8, QWORD PTR [rdi+13632]
	lea r9, QWORD PTR [rdi+13632]
	lea rdx, QWORD PTR [rdi+13984]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+12224]
	lea r9, QWORD PTR [rdi+12576]
	lea rdx, QWORD PTR [rdi+12576]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
221:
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
	jne 221b
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+14688]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	mov eax, 12
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+7296]
	vmovdqu64 ymm17, YMMWORD PTR [r11+4032]
	vmovdqu64 ymm18, YMMWORD PTR [r11+5888]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, ymm16
	vpaddq ymm19 {k3}, ymm19, QWORD PTR [r11+4032]{1to4}
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [r11+5888]{1to4}
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+7304]{1to4}
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+5896]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+7312]{1to4}
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [r11+4048]{1to4}
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+5904]{1to4}
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k2}, ymm22, QWORD PTR [r11+7320]{1to4}
	vpaddq ymm22 {k3}, ymm22, QWORD PTR [r11+4056]{1to4}
	vpaddq ymm22 {k6}, ymm22, QWORD PTR [r11+5912]{1to4}
	vmovdqu64 YMMWORD PTR [r11+15040], ymm19
	vmovdqu64 YMMWORD PTR [r11+15392], ymm20
	vmovdqu64 YMMWORD PTR [r11+15744], ymm21
	vmovdqu64 YMMWORD PTR [r11+8352], ymm22
	add r11, 32
	sub rcx, 1
	jne 222b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
223:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15744]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+9056], ymm18
	add r11, 32
	sub rcx, 1
	jne 223b
	lea r8, QWORD PTR [rdi+15744]
	lea r9, QWORD PTR [rdi+8352]
	lea rdx, QWORD PTR [rdi+8352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+9056]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_ca_ifma}
	lea r8, QWORD PTR [rdi+15040]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+15744]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+15392]
	lea r9, QWORD PTR [rdi+15392]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9760]
	lea r9, QWORD PTR [rdi+15392]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9760]
	lea r9, QWORD PTR [rdi+15040]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8352]
	lea r9, QWORD PTR [rdi+15040]
	lea rdx, QWORD PTR [rdi+8352]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
224:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15744]
	vmovdqa64 ymm18, ymm16
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+7648], ymm18
	add r11, 32
	sub rcx, 1
	jne 224b
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+8352]
	lea r9, QWORD PTR [rdi+9056]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
225:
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
	jne 225b
	lea r8, QWORD PTR [rdi+9760]
	lea r9, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10464]
	lea r9, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14336]
	lea r9, QWORD PTR [rdi+9408]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
226:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10112]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+10816], ymm17
	add r11, 32
	sub rcx, 1
	jne 226b
	lea r8, QWORD PTR [rdi+10112]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
227:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5536]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+6240], ymm17
	add r11, 32
	sub rcx, 1
	jne 227b
	lea r8, QWORD PTR [rdi+10816]
	lea r9, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+10816]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10112]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10816]
	lea r9, QWORD PTR [rdi+9408]
	lea rdx, QWORD PTR [rdi+9408]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+10816]
	lea r9, QWORD PTR [rdi+14336]
	lea rdx, QWORD PTR [rdi+10816]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9408]
	lea r9, QWORD PTR [rdi+9408]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+9408]
	lea rdx, QWORD PTR [rdi+9408]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+14688]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea r9, QWORD PTR [rdi+13632]
	lea rdx, QWORD PTR [rdi+14688]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
228:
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
	jne 228b
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+9408]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+12224]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+12224]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
229:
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
	jne 229b
	lea r8, QWORD PTR [rdi+10816]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+11168]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+11168]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+10816]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10464]
	lea r9, QWORD PTR [rdi+11168]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10464]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
230:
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
	jne 230b
	lea r8, QWORD PTR [rdi+9760]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8352]
	lea r9, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+8352]
	call {vg_p521_mul_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
231:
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
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+11880]{1to4}
	vpaddq ymm20 {k7}, ymm20, QWORD PTR [r11+6960]{1to4}
	vmovdqu64 YMMWORD PTR [r11+12928], ymm19
	vmovdqu64 YMMWORD PTR [r11+12576], ymm20
	add r11, 32
	sub rcx, 1
	jne 231b
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
232:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11520]
	vmovdqu64 ymm18, YMMWORD PTR [r11+11872]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6944]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+12936]{1to4}
	vpaddq ymm20 {k7}, ymm20, QWORD PTR [r11+11536]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k6}, ymm21, QWORD PTR [r11+11872]{1to4}
	vpaddq ymm21 {k7}, ymm21, QWORD PTR [r11+6952]{1to4}
	vpxorq ymm22, ymm22, ymm22
	vpaddq ymm22 {k6}, ymm22, QWORD PTR [r11+12928]{1to4}
	vpaddq ymm22 {k7}, ymm22, QWORD PTR [r11+11528]{1to4}
	vpxorq ymm23, ymm23, ymm23
	vpaddq ymm23 {k2}, ymm23, QWORD PTR [r11+6968]{1to4}
	vpaddq ymm23 {k3}, ymm23, QWORD PTR [r11+6944]{1to4}
	vpaddq ymm23 {k4}, ymm23, QWORD PTR [r11+11888]{1to4}
	vpaddq ymm23 {k5}, ymm23, QWORD PTR [r11+11888]{1to4}
	vmovdqu64 YMMWORD PTR [r11+13984], ymm20
	vmovdqu64 YMMWORD PTR [r11+4032], ymm21
	vmovdqu64 YMMWORD PTR [r11+5888], ymm22
	vmovdqu64 YMMWORD PTR [r11+7296], ymm23
	add r11, 32
	sub rcx, 1
	jne 232b
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
233:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11520]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12928]
	vmovdqu64 ymm18, YMMWORD PTR [r11+4032]
	vmovdqu64 ymm19, YMMWORD PTR [r11+12576]
	vmovdqu64 ymm20, YMMWORD PTR [r11+3680]
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 227
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpaddq ymm21 {k7}, ymm21, QWORD PTR [r11+12944]{1to4}
	vmovdqa64 ymm22, ymm18
	vpermq ymm30, ymm20, 0
	vpsllq ymm30, ymm30, 2
	vpaddq ymm22, ymm22, ymm30
	vpsubq ymm22, ymm22, ymm19
	vmovdqu64 YMMWORD PTR [r11+15392], ymm21
	vmovdqu64 YMMWORD PTR [r11+15040], ymm22
	add r11, 32
	sub rcx, 1
	jne 233b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
234:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15040]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+15744], ymm17
	add r11, 32
	sub rcx, 1
	jne 234b
	lea r8, QWORD PTR [rdi+15040]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
235:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+9056], ymm17
	add r11, 32
	sub rcx, 1
	jne 235b
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+15040]
	lea rdx, QWORD PTR [rdi+15040]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+15040]
	lea r9, QWORD PTR [rdi+15040]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+15040]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+12576]
	lea rdx, QWORD PTR [rdi+12576]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+13984]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
236:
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
	jne 236b
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+14336]
	lea rdx, QWORD PTR [rdi+14336]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+14336]
	lea r9, QWORD PTR [rdi+14336]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
237:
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
	jne 237b
	lea r8, QWORD PTR [rdi+14336]
	lea r9, QWORD PTR [rdi+14688]
	lea rdx, QWORD PTR [rdi+14336]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
238:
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
	jne 238b
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+9056]
	lea rdx, QWORD PTR [rdi+12224]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
239:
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
	jne 239b
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
240:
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
	jne 240b
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+15392]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+10112]
	lea r9, QWORD PTR [rdi+15040]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_mul_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
241:
	vmovdqu64 ymm16, YMMWORD PTR [r11+13632]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11168]
	vmovdqu64 ymm18, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm19, YMMWORD PTR [r11+10464]
	vmovdqu64 ymm20, YMMWORD PTR [r11+8704]
	vmovdqu64 ymm21, YMMWORD PTR [r11+5536]
	vpxorq ymm22, ymm22, ymm22
	vpermq ymm30, ymm16, 212
	vpaddq ymm22 {k6}, ymm22, ymm30
	vpermq ymm30, ymm17, 96
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpxorq ymm23, ymm23, ymm23
	vpermq ymm30, ymm18, 212
	vpaddq ymm23 {k6}, ymm23, ymm30
	vpermq ymm30, ymm19, 96
	vpaddq ymm23 {k7}, ymm23, ymm30
	vpermq ymm24, ymm20, 80
	vpermq ymm25, ymm21, 80
	vmovdqu64 YMMWORD PTR [r11+10816], ymm22
	vmovdqu64 YMMWORD PTR [r11+9760], ymm23
	vmovdqu64 YMMWORD PTR [r11+8352], ymm24
	vmovdqu64 YMMWORD PTR [r11+6944], ymm25
	add r11, 32
	sub rcx, 1
	jne 241b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
242:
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
	jne 242b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
243:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+8000], ymm17
	add r11, 32
	sub rcx, 1
	jne 243b
	lea r8, QWORD PTR [rdi+12928]
	lea r9, QWORD PTR [rdi+8000]
	lea rdx, QWORD PTR [rdi+15744]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
244:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15744]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+6592], ymm17
	add r11, 32
	sub rcx, 1
	jne 244b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+8000]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+12928]
	lea rdx, QWORD PTR [rdi+12928]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+12928]
	lea r9, QWORD PTR [rdi+12928]
	lea rdx, QWORD PTR [rdi+14688]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea r9, QWORD PTR [rdi+12928]
	lea rdx, QWORD PTR [rdi+14336]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+10816]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea r9, QWORD PTR [rdi+8352]
	lea rdx, QWORD PTR [rdi+8352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14336]
	lea r9, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+13984]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
245:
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
	jne 245b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
246:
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
	jne 246b
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
247:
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
	jne 247b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
248:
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
	jne 248b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
249:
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
	jne 249b
	lea r8, QWORD PTR [rdi+11872]
	lea r9, QWORD PTR [rdi+14688]
	lea rdx, QWORD PTR [rdi+11872]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+11520]
	lea r9, QWORD PTR [rdi+14336]
	lea rdx, QWORD PTR [rdi+11520]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10112]
	lea r9, QWORD PTR [rdi+12928]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_mul_ifma}
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
250:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12576]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6240]
	vmovdqu64 ymm18, YMMWORD PTR [r11+12224]
	vmovdqu64 ymm19, YMMWORD PTR [r11+15392]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 212
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpermq ymm30, ymm17, 96
	vpaddq ymm20 {k7}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm18, 212
	vpaddq ymm21 {k6}, ymm21, ymm30
	vpermq ymm30, ymm19, 96
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpxorq ymm22, ymm22, ymm22
	vpermq ymm30, ymm16, 246
	vpaddq ymm22 {k6}, ymm22, ymm30
	vpermq ymm30, ymm17, 232
	vpaddq ymm22 {k7}, ymm22, ymm30
	vpxorq ymm23, ymm23, ymm23
	vpermq ymm30, ymm18, 246
	vpaddq ymm23 {k6}, ymm23, ymm30
	vpermq ymm30, ymm19, 232
	vpaddq ymm23 {k7}, ymm23, ymm30
	vmovdqu64 YMMWORD PTR [r11+15040], ymm20
	vmovdqu64 YMMWORD PTR [r11+13632], ymm21
	vmovdqu64 YMMWORD PTR [r11+11168], ymm22
	vmovdqu64 YMMWORD PTR [r11+9408], ymm23
	add r11, 32
	sub rcx, 1
	jne 250b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
251:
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
	jne 251b
	lea r8, QWORD PTR [rdi+10464]
	lea r9, QWORD PTR [rdi+8704]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
252:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+5888], ymm17
	add r11, 32
	sub rcx, 1
	jne 252b
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
253:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9760]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+6944], ymm17
	add r11, 32
	sub rcx, 1
	jne 253b
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+8704]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+10464]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+15744]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+7648]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+10816]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10112]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+11168]
	lea rdx, QWORD PTR [rdi+11168]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea r9, QWORD PTR [rdi+15040]
	lea rdx, QWORD PTR [rdi+15040]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+11872]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+11872]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+11520]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+11520]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+10816]
	lea r9, QWORD PTR [rdi+13632]
	lea rdx, QWORD PTR [rdi+10816]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
254:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vpermq ymm17, ymm16, 255
	vmovdqu64 YMMWORD PTR [r11+8352], ymm17
	add r11, 32
	sub rcx, 1
	jne 254b
	lea r8, QWORD PTR [rdi+8352]
	lea r9, QWORD PTR [rdi+10112]
	lea rdx, QWORD PTR [rdi+8352]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+8352]
	lea r9, QWORD PTR [rdi+8352]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+8352]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
255:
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
	jne 255b
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
256:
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
	jne 256b
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+14688]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
257:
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
	jne 257b
	lea r8, QWORD PTR [rdi+13984]
	lea rdx, QWORD PTR [rdi+13984]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+14336]
	lea rdx, QWORD PTR [rdi+14336]
	call {vg_p521_carry_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
258:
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
	jne 258b
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+12928]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+8704]
	lea rdx, QWORD PTR [rdi+12576]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
259:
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
	jne 259b
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+12224]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
260:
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
	jne 260b
	lea r8, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+15392]
	lea rdx, QWORD PTR [rdi+15392]
	call {vg_p521_carry_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
261:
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
	jne 261b
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9760]
	lea r9, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
262:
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
	jne 262b
	lea r8, QWORD PTR [rdi+9760]
	lea r9, QWORD PTR [rdi+10464]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
263:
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
	jne 263b
	lea r8, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_carry_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
264:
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
	jne 264b
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+7648]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
265:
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
	jne 265b
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
266:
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
	jne 266b
	lea r8, QWORD PTR [rdi+10112]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea rdx, QWORD PTR [rdi+14688]
	call {vg_p521_carry_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
267:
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
	jne 267b
	lea r8, QWORD PTR [rdi+15744]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+12928]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
268:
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
	jne 268b
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+12224]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
269:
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
	jne 269b
	lea r8, QWORD PTR [rdi+12576]
	lea rdx, QWORD PTR [rdi+12576]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+8704]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_carry_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
270:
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
	jne 270b
	lea r8, QWORD PTR [rdi+15744]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+15744]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+15744]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
271:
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
	jne 271b
	lea r8, QWORD PTR [rdi+15744]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+15744]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
272:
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
	jne 272b
	lea r8, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+7648]
	call {vg_p521_carry_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
273:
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
	jne 273b
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
274:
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
	jne 274b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+12224]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
275:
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
	jne 275b
	lea r8, QWORD PTR [rdi+12928]
	lea rdx, QWORD PTR [rdi+12928]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_carry_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
276:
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
	jne 276b
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+8000]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
277:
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
	jne 277b
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
278:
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
	jne 278b
	lea r8, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_carry_ifma}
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
279:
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
	vpsubq ymm17 {k7}, ymm18, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [r11+12224]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm19 {k4}, ymm16, ymm18
	vpaddq ymm19 {k5}, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r11+12224], ymm19
	add r11, 32
	sub rcx, 1
	jne 279b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
280:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12224]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vpermq ymm18, ymm16, 238
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k5}, ymm19, ymm17
	vmovdqu64 YMMWORD PTR [r11+12224], ymm18
	vmovdqu64 YMMWORD PTR [r11+6592], ymm19
	add r11, 32
	sub rcx, 1
	jne 280b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
281:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11520]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k2}, ymm18, ymm16
	vpaddq ymm18 {k3}, ymm18, QWORD PTR [r11+3704]{1to4}
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [r11+11872]{1to4}
	vpaddq ymm18 {k5}, ymm18, QWORD PTR [r11+12224]{1to4}
	vpermq ymm19, ymm18, 85
	vmovdqu64 YMMWORD PTR [r11+13632], ymm18
	vmovdqu64 YMMWORD PTR [r11+9408], ymm19
	add r11, 32
	sub rcx, 1
	jne 281b
	lea r8, QWORD PTR [rdi+9408]
	lea r9, QWORD PTR [rdi+13632]
	lea rdx, QWORD PTR [rdi+9408]
	call {vg_p521_mul_ifma}
	mov ebx, 87
282:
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
283:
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
	vpsubq ymm17 {k7}, ymm18, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [r11+12224]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm19 {k4}, ymm16, ymm18
	vpaddq ymm19 {k5}, ymm17, ymm18
	vmovdqu64 YMMWORD PTR [r11+12224], ymm19
	add r11, 32
	sub rcx, 1
	jne 283b
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
284:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+6592]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+12224]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+9432]{1to4}
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm19
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+6600]{1to4}
	vpsubq ymm20 {k2}, ymm20, QWORD PTR [r11+9424]{1to4}
	vpsllq ymm30, ymm17, 2
	vpsubq ymm20 {k2}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm16, 215
	vpaddq ymm21 {k6}, ymm21, ymm30
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm21 {k2}, ymm21, ymm30
	vpsubq ymm21 {k2}, ymm21, QWORD PTR [r11+9424]{1to4}
	vpsllq ymm30, ymm17, 2
	vpsubq ymm21 {k2}, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+6944], ymm20
	vmovdqu64 YMMWORD PTR [r11+15040], ymm21
	add r11, 32
	sub rcx, 1
	jne 284b
	lea r8, QWORD PTR [rdi+15040]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+15040]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 3
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
285:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15040]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6592]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 225
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k2}, ymm20, QWORD PTR [r11+15056]{1to4}
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+9432]{1to4}
	vpermq ymm30, ymm18, 196
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm20 {k4}, ymm20, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm20 {k2}, ymm20, ymm30
	vpsubq ymm20 {k4}, ymm20, ymm17
	vpermq ymm30, ymm19, 196
	vpsllq ymm30, ymm30, 2
	vpsubq ymm20 {k4}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+15048]{1to4}
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+15056]{1to4}
	vmovdqa64 ymm30, ymm18
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm21 {k2}, ymm21, ymm30
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [r11+9432]{1to4}
	vpermq ymm30, ymm17, 200
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k7}, ymm21, ymm30
	vpermq ymm30, ymm19, 224
	vpsllq ymm30, ymm30, 3
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpermq ymm30, ymm18, 196
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k4}, ymm21, ymm30
	vpsllq ymm30, ymm17, 1
	vpsubq ymm21 {k2}, ymm21, ymm30
	vpsubq ymm21 {k4}, ymm21, ymm16
	vmovdqu64 YMMWORD PTR [r11+6944], ymm20
	vmovdqu64 YMMWORD PTR [r11+11168], ymm21
	add r11, 32
	sub rcx, 1
	jne 285b
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+11168]
	lea rdx, QWORD PTR [rdi+11168]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 3
	kmovw k6, eax
	mov eax, 6
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
286:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm18, YMMWORD PTR [r11+11168]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+15048]{1to4}
	vpaddq ymm19 {k2}, ymm19, QWORD PTR [r11+15056]{1to4}
	vmovdqa64 ymm30, ymm17
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k2}, ymm19, ymm30
	vpermq ymm30, ymm18, 224
	vpaddq ymm19 {k7}, ymm19, ymm30
	vpermq ymm30, ymm17, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpsllq ymm30, ymm16, 1
	vpsubq ymm19 {k2}, ymm19, ymm30
	vpsllq ymm30, ymm18, 2
	vpsubq ymm19 {k3}, ymm19, ymm30
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+11168]{1to4}
	vpermq ymm30, ymm17, 224
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+15040]{1to4}
	vpermq ymm30, ymm18, 229
	vpsllq ymm30, ymm30, 2
	vpsubq ymm20 {k6}, ymm20, ymm30
	vmovdqu64 YMMWORD PTR [r11+6944], ymm19
	vmovdqu64 YMMWORD PTR [r11+10464], ymm20
	add r11, 32
	sub rcx, 1
	jne 286b
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+10464]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 11
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
287:
	vmovdqu64 ymm16, YMMWORD PTR [r11+11168]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+10464]
	vmovdqu64 ymm20, YMMWORD PTR [r11+6592]
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+11184]{1to4}
	vpermq ymm30, ymm17, 224
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpermq ymm30, ymm18, 224
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k3}, ymm21, ymm30
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+10472]{1to4}
	vpaddq ymm21 {k5}, ymm21, ymm20
	vpsubq ymm21 {k3}, ymm21, QWORD PTR [r11+15056]{1to4}
	vpxorq ymm22, ymm22, ymm22
	vpermq ymm30, ymm19, 96
	vpaddq ymm22 {k6}, ymm22, ymm30
	vpermq ymm30, ymm19, 230
	vpsllq ymm30, ymm30, 2
	vpaddq ymm22 {k2}, ymm22, ymm30
	vpermq ymm30, ymm19, 232
	vpsllq ymm30, ymm30, 3
	vpaddq ymm22 {k3}, ymm22, ymm30
	vpaddq ymm22 {k4}, ymm22, QWORD PTR [r11+11168]{1to4}
	vpermq ymm30, ymm18, 196
	vmovdqa64 ymm31, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm30
	vpaddq ymm30, ymm30, ymm31
	vpaddq ymm22 {k4}, ymm22, ymm30
	vpermq ymm30, ymm16, 212
	vpsllq ymm30, ymm30, 2
	vpsubq ymm22 {k4}, ymm22, ymm30
	vmovdqu64 YMMWORD PTR [r11+6944], ymm21
	vmovdqu64 YMMWORD PTR [r11+6592], ymm22
	add r11, 32
	sub rcx, 1
	jne 287b
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 12
	kmovw k6, eax
	mov eax, 14
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
288:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10464]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm18, YMMWORD PTR [r11+12224]
	vmovdqu64 ymm19, YMMWORD PTR [r11+6592]
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, ymm16
	vpermq ymm30, ymm16, 230
	vpsllq ymm30, ymm30, 2
	vpaddq ymm20 {k2}, ymm20, ymm30
	vpaddq ymm20 {k3}, ymm20, ymm17
	vpermq ymm30, ymm18, 132
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpxorq ymm21, ymm21, ymm21
	vpermq ymm30, ymm19, 229
	vpsllq ymm30, ymm30, 1
	vpaddq ymm21 {k2}, ymm21, ymm30
	vpaddq ymm21 {k2}, ymm21, QWORD PTR [r11+10472]{1to4}
	vpermq ymm30, ymm19, 248
	vpaddq ymm21 {k7}, ymm21, ymm30
	vmovdqu64 YMMWORD PTR [r11+6944], ymm20
	vmovdqu64 YMMWORD PTR [r11+9408], ymm21
	add r11, 32
	sub rcx, 1
	jne 288b
	lea r8, QWORD PTR [rdi+9408]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+9408]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 13
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
289:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6592]
	vmovdqu64 ymm17, YMMWORD PTR [r11+12224]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k6}, ymm18, ymm16
	vpaddq ymm18 {k3}, ymm18, ymm17
	vpermq ymm19, ymm17, 238
	vmovdqu64 YMMWORD PTR [r11+6592], ymm18
	vmovdqu64 YMMWORD PTR [r11+12224], ymm19
	add r11, 32
	sub rcx, 1
	jne 289b
	sub rbx, 1
	jne 282b
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
290:
	vmovdqu64 ymm16, YMMWORD PTR [r11+6592]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm18 {k2}, ymm18, QWORD PTR [r11+6600]{1to4}
	vpermq ymm30, ymm17, 232
	vpsllq ymm30, ymm30, 1
	vpaddq ymm18 {k3}, ymm18, ymm30
	vpermq ymm30, ymm16, 224
	vpsllq ymm30, ymm30, 3
	vpaddq ymm18 {k3}, ymm18, ymm30
	vpermq ymm30, ymm16, 244
	vpsllq ymm30, ymm30, 1
	vpaddq ymm18 {k4}, ymm18, ymm30
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k6}, ymm19, QWORD PTR [r11+9416]{1to4}
	vmovdqu64 YMMWORD PTR [r11+15744], ymm18
	vmovdqu64 YMMWORD PTR [r11+8000], ymm19
	add r11, 32
	sub rcx, 1
	jne 290b
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_cb_ifma}
	mov eax, 5
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
291:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
	vmovdqu64 ymm17, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm18, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm19, YMMWORD PTR [r11+8352]
	vpxorq ymm20, ymm20, ymm20
	vpermq ymm30, ymm16, 229
	vpaddq ymm20 {k6}, ymm20, ymm30
	vpermq ymm30, ymm17, 224
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpermq ymm30, ymm18, 224
	vpsllq ymm30, ymm30, 1
	vpaddq ymm20 {k3}, ymm20, ymm30
	vpsubq ymm20 {k3}, ymm20, QWORD PTR [r11+8000]{1to4}
	vpxorq ymm21, ymm21, ymm21
	vpaddq ymm21 {k2}, ymm21, ymm19
	vpaddq ymm21 {k3}, ymm21, QWORD PTR [r11+6616]{1to4}
	vpaddq ymm21 {k4}, ymm21, QWORD PTR [r11+9056]{1to4}
	vmovdqu64 YMMWORD PTR [r11+10816], ymm20
	vmovdqu64 YMMWORD PTR [r11+11872], ymm21
	add r11, 32
	sub rcx, 1
	jne 291b
	lea r8, QWORD PTR [rdi+11872]
	lea r9, QWORD PTR [rdi+10816]
	call {vg_p521_mul_cb_r_ifma}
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
	call {vg_p521_words_ifma}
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
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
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
	ret
	.p2align 6
