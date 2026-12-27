// The functions of `src/ecdh_p521.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p521_ifma:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p521_setup}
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
	call {vg_p521_peer}
	call {vg_p521_check_point_adx}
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
22:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3328]
	vpxorq ymm17, ymm17, ymm17
	vpermq ymm30, ymm16, 244
	vpaddq ymm17 {k6}, ymm17, ymm30
	vpsllq ymm30, ymm16, 1
	vpaddq ymm17 {k3}, ymm17, ymm30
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
	jne 23b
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
24:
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
	jne 24b
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+9056]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_ifma}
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
	jne 25b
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
26:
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
	jne 26b
	lea r8, QWORD PTR [rdi+10112]
	lea r9, QWORD PTR [rdi+10464]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
27:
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
	jne 27b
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
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+5536], ymm16
	add r11, 32
	sub rcx, 1
	jne 28b
	call {vg_p521_plane_dbl_ifma}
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
	call {vg_p521_plane_dbl_ifma}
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
	call {vg_p521_plane_dbl_ifma}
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
	call {vg_p521_plane_dbl_ifma}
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
	call {vg_p521_plane_dbl_ifma}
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
	call {vg_p521_plane_dbl_ifma}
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
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+12224]
	lea r9, QWORD PTR [rdi+12576]
	lea rdx, QWORD PTR [rdi+12576]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
	mov eax, 12
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
223:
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
	call {vg_p521_mul_ca_cb_ifma}
	lea r8, QWORD PTR [rdi+8352]
	lea r9, QWORD PTR [rdi+9056]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_ifma}
	lea r8, QWORD PTR [rdi+12224]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+12224]
	call {vg_p521_mul_ifma}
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
	vpaddq ymm20 {k6}, ymm20, QWORD PTR [r11+11880]{1to4}
	vpaddq ymm20 {k7}, ymm20, QWORD PTR [r11+6960]{1to4}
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
	call {vg_p521_mul_ca_cb_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+14336]
	lea r9, QWORD PTR [rdi+14336]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+9056]
	lea rdx, QWORD PTR [rdi+12224]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
242:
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
	call {vg_p521_mul_ca_cb_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
251:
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
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+14336]
	lea rdx, QWORD PTR [rdi+14336]
	call {vg_p521_carry_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+8704]
	lea rdx, QWORD PTR [rdi+12576]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+15392]
	lea rdx, QWORD PTR [rdi+15392]
	call {vg_p521_carry_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+9760]
	lea r9, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+6944]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_carry_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+7648]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea rdx, QWORD PTR [rdi+14688]
	call {vg_p521_carry_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+12928]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+8704]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_carry_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+15744]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+7648]
	call {vg_p521_carry_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_carry_ifma}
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
	call {vg_p521_mul_cb_ifma}
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+8000]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_ifma}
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
	call {vg_p521_mul_cb_ifma}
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
	vpsubq ymm17 {k7}, ymm18, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [r11+12224]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm19 {k4}, ymm16, ymm18
	vpaddq ymm19 {k5}, ymm17, ymm18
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
	vpaddq ymm19 {k5}, ymm19, ymm17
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
	vpaddq ymm18 {k2}, ymm18, ymm16
	vpaddq ymm18 {k3}, ymm18, QWORD PTR [r11+3704]{1to4}
	vpaddq ymm18 {k4}, ymm18, QWORD PTR [r11+11872]{1to4}
	vpaddq ymm18 {k5}, ymm18, QWORD PTR [r11+12224]{1to4}
	vpermq ymm19, ymm18, 85
	vmovdqu64 YMMWORD PTR [r11+13632], ymm18
	vmovdqu64 YMMWORD PTR [r11+9408], ymm19
	add r11, 32
	sub rcx, 1
	jne 282b
	lea r8, QWORD PTR [rdi+9408]
	lea r9, QWORD PTR [rdi+13632]
	lea rdx, QWORD PTR [rdi+9408]
	call {vg_p521_mul_ifma}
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
	vpsubq ymm17 {k7}, ymm18, ymm17
	vmovdqu64 ymm19, YMMWORD PTR [r11+12224]
	vpxorq ymm18, ymm18, ymm18
	vpaddq ymm19 {k4}, ymm16, ymm18
	vpaddq ymm19 {k5}, ymm17, ymm18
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
	jne 285b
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
286:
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
	jne 286b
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
287:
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
	jne 287b
	lea r8, QWORD PTR [rdi+6944]
	lea r9, QWORD PTR [rdi+10464]
	lea rdx, QWORD PTR [rdi+10464]
	call {vg_p521_mul_ca_cb_ifma}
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
	jne 288b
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
289:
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
	jne 289b
	lea r8, QWORD PTR [rdi+9408]
	lea r9, QWORD PTR [rdi+6944]
	lea rdx, QWORD PTR [rdi+9408]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 13
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
290:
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
	jne 291b
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_cb_ifma}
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
	jne 292b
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
	call {vg_inv9_ifma}
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p_adx}
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p_adx}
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
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdh_p521_avx2:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p521_setup}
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
	call {vg_p521_peer}
	call {vg_p521_check_point}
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
	mov eax, 536870911
	mov QWORD PTR [rdi+2440], rax
	mov QWORD PTR [rdi+2448], rax
	mov QWORD PTR [rdi+2456], rax
	mov QWORD PTR [rdi+2464], rax
	movabs rax, 9223372036854775776
	mov QWORD PTR [rdi+2472], rax
	mov QWORD PTR [rdi+2480], rax
	mov QWORD PTR [rdi+2488], rax
	mov QWORD PTR [rdi+2496], rax
	movabs rax, 9223372036854775744
	mov QWORD PTR [rdi+2504], rax
	mov QWORD PTR [rdi+2512], rax
	mov QWORD PTR [rdi+2520], rax
	mov QWORD PTR [rdi+2528], rax
	movabs rax, 2305843009213693952
	mov QWORD PTR [rdi+2536], rax
	mov QWORD PTR [rdi+2544], rax
	mov QWORD PTR [rdi+2552], rax
	mov QWORD PTR [rdi+2560], rax
	mov eax, 268435455
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	mov QWORD PTR [rdi+2584], rax
	mov QWORD PTR [rdi+2592], rax
	xor eax, eax
	mov QWORD PTR [rdi+2600], rax
	mov QWORD PTR [rdi+2608], rax
	mov QWORD PTR [rdi+2616], rax
	mov QWORD PTR [rdi+2624], rax
	mov esi, 1704
	mov edx, 2800
	mov ecx, 1920
	call {vg_p521_mul_mod_p}
	mov esi, 1776
	mov edx, 3160
	mov ecx, 1920
	call {vg_p521_mul_mod_p}
	call {vg_p521_limbs_avx2}
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	call {vg_p521_table_double_avx2}
	xor ebx, ebx
21:
	call {vg_p521_table_add_avx2}
	mov rax, rbx
	shl rax, 5
	mov rdx, rax
	shl rdx, 3
	add rdx, rax
	add rdx, rdi
	add rdx, 6176
	vmovdqu ymm15, YMMWORD PTR [rdi+4192]
	vmovdqu YMMWORD PTR [rdx], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4224]
	vmovdqu YMMWORD PTR [rdx+32], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4256]
	vmovdqu YMMWORD PTR [rdx+64], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4288]
	vmovdqu YMMWORD PTR [rdx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4320]
	vmovdqu YMMWORD PTR [rdx+128], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4352]
	vmovdqu YMMWORD PTR [rdx+160], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4384]
	vmovdqu YMMWORD PTR [rdx+192], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4416]
	vmovdqu YMMWORD PTR [rdx+224], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4448]
	vmovdqu YMMWORD PTR [rdx+256], ymm15
	add rbx, 1
	cmp rbx, 15
	jne 21b
	vmovdqu ymm0, YMMWORD PTR [rdi+3616]
	vpermq ymm0, ymm0, 255
	vmovdqu ymm1, YMMWORD PTR [rdi+3648]
	vpermq ymm1, ymm1, 255
	vmovdqu ymm2, YMMWORD PTR [rdi+3680]
	vpermq ymm2, ymm2, 255
	vmovdqu ymm3, YMMWORD PTR [rdi+3712]
	vpermq ymm3, ymm3, 255
	vmovdqu ymm4, YMMWORD PTR [rdi+3744]
	vpermq ymm4, ymm4, 255
	vmovdqu ymm5, YMMWORD PTR [rdi+3776]
	vpermq ymm5, ymm5, 255
	vmovdqu ymm6, YMMWORD PTR [rdi+3808]
	vpermq ymm6, ymm6, 255
	vmovdqu ymm7, YMMWORD PTR [rdi+3840]
	vpermq ymm7, ymm7, 255
	vmovdqu ymm8, YMMWORD PTR [rdi+3872]
	vpermq ymm8, ymm8, 255
	call {vg_p521_to_w_avx2_noadx}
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
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov eax, 8388608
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
	call {vg_inv9}
	call {vg_p521_table_inv_avx2_noadx}
	call {vg_p521_limbs_avx2}
	mov ebx, 15
22:
	call {vg_p521_table_entry_avx2}
	jne 22b
	movq xmm10, rsi
	mov esi, 1704
	mov edx, 2800
	mov ecx, 1920
	call {vg_p521_mul_mod_p}
	mov esi, 1776
	mov edx, 3160
	mov ecx, 1920
	call {vg_p521_mul_mod_p}
	call {vg_p521_limbs_avx2}
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	vpxor ymm15, ymm15, ymm15
	vpblendd ymm0, ymm15, ymm0, 15
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpblendd ymm1, ymm15, ymm1, 15
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpblendd ymm2, ymm15, ymm2, 15
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpblendd ymm3, ymm15, ymm3, 15
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpblendd ymm4, ymm15, ymm4, 15
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpblendd ymm5, ymm15, ymm5, 15
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpblendd ymm6, ymm15, ymm6, 15
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpblendd ymm7, ymm15, ymm7, 15
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpblendd ymm8, ymm15, ymm8, 15
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	mov rdx, rdi
	add rdx, 5888
	vmovdqu ymm15, YMMWORD PTR [rdi+4192]
	vmovdqu YMMWORD PTR [rdx], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4224]
	vmovdqu YMMWORD PTR [rdx+32], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4256]
	vmovdqu YMMWORD PTR [rdx+64], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4288]
	vmovdqu YMMWORD PTR [rdx+96], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4320]
	vmovdqu YMMWORD PTR [rdx+128], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4352]
	vmovdqu YMMWORD PTR [rdx+160], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4384]
	vmovdqu YMMWORD PTR [rdx+192], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4416]
	vmovdqu YMMWORD PTR [rdx+224], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdi+4448]
	vmovdqu YMMWORD PTR [rdx+256], ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	call {vg_p521_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3328]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm0, ymm0, 0
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpsubq ymm0, ymm0, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3616], ymm13
	vpaddq ymm11, ymm0, ymm0
	vpaddq ymm11, ymm11, ymm0
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3904], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3360]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm1, ymm1, 0
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpsubq ymm1, ymm1, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3648], ymm13
	vpaddq ymm11, ymm1, ymm1
	vpaddq ymm11, ymm11, ymm1
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3936], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3392]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm2, ymm2, 0
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpsubq ymm2, ymm2, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3680], ymm13
	vpaddq ymm11, ymm2, ymm2
	vpaddq ymm11, ymm11, ymm2
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+3968], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3424]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm3, ymm3, 0
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpsubq ymm3, ymm3, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3712], ymm13
	vpaddq ymm11, ymm3, ymm3
	vpaddq ymm11, ymm11, ymm3
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4000], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3456]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm4, ymm4, 0
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpsubq ymm4, ymm4, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3744], ymm13
	vpaddq ymm11, ymm4, ymm4
	vpaddq ymm11, ymm11, ymm4
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4032], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3488]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm5, ymm5, 0
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpsubq ymm5, ymm5, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3776], ymm13
	vpaddq ymm11, ymm5, ymm5
	vpaddq ymm11, ymm11, ymm5
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4064], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3520]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm6, ymm6, 0
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpsubq ymm6, ymm6, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3808], ymm13
	vpaddq ymm11, ymm6, ymm6
	vpaddq ymm11, ymm11, ymm6
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4096], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3552]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm7, ymm7, 0
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpsubq ymm7, ymm7, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3840], ymm13
	vpaddq ymm11, ymm7, ymm7
	vpaddq ymm11, ymm11, ymm7
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4128], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3584]
	vpermq ymm11, ymm10, 0
	vpxor ymm12, ymm12, ymm12
	vpsubq ymm11, ymm12, ymm11
	vpermq ymm13, ymm10, 255
	vpermq ymm8, ymm8, 0
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vpsubq ymm8, ymm8, ymm13
	vpblendd ymm13, ymm13, ymm11, 192
	vmovdqu YMMWORD PTR [rdi+3872], ymm13
	vpaddq ymm11, ymm8, ymm8
	vpaddq ymm11, ymm11, ymm8
	vpsubq ymm12, ymm12, ymm11
	vpblendd ymm12, ymm12, ymm11, 192
	vpermq ymm10, ymm10, 85
	vpaddq ymm10, ymm10, ymm10
	vpblendd ymm12, ymm12, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+4160], ymm12
	mov ebx, 104
	mov rax, -1
	mov QWORD PTR [rdi+1288], rax
	mov QWORD PTR [rdi+1296], rax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov eax, 8191
	mov QWORD PTR [rdi+1352], rax
	xor eax, eax
	mov QWORD PTR [rdi+1360], rax
	mov r8, QWORD PTR [rdi+1288]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+1288], r8
	mov r8, QWORD PTR [rdi+1296]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+1296], r8
	mov r8, QWORD PTR [rdi+1304]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+1304], r8
	mov r8, QWORD PTR [rdi+1312]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+1312], r8
	mov r8, QWORD PTR [rdi+1320]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+1320], r8
	mov r8, QWORD PTR [rdi+1328]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+1328], r8
	mov r8, QWORD PTR [rdi+1336]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+1336], r8
	mov r8, QWORD PTR [rdi+1344]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+1344], r8
	mov r8, QWORD PTR [rdi+1352]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+1352], r8
	mov r8, QWORD PTR [rdi+1360]
	adc r8, 0
	mov QWORD PTR [rdi+1360], r8
	mov r10, rdi
	add r10, 2440
23:
	sub rbx, 1
	mov rcx, rbx
	shl rcx, 2
	add rcx, rbx
	add rcx, 1
	mov rdx, rcx
	shr rdx, 3
	add rdx, rdi
	mov rax, QWORD PTR [rdx+1288]
	and rcx, 7
	shrx rax, rax, rcx
	and rax, 31
	mov r9, rax
	shr r9, 4
	sub r9, 1
	xor rax, r9
	and rax, 15
	add rax, 1
	mov r8, rax
	mov rdx, rdi
	add rdx, 5888
	mov QWORD PTR [rdi+2608], r9
	vmovq xmm13, r8
	vpbroadcastd ymm13, xmm13
	mov ecx, 1
	vmovq xmm12, rcx
	vpbroadcastd ymm12, xmm12
	vmovdqa ymm14, ymm12
	vpxor ymm0, ymm0, ymm0
	vpxor ymm1, ymm1, ymm1
	vpxor ymm2, ymm2, ymm2
	vpxor ymm3, ymm3, ymm3
	vpxor ymm4, ymm4, ymm4
	vpxor ymm5, ymm5, ymm5
	vpxor ymm6, ymm6, ymm6
	vpxor ymm7, ymm7, ymm7
	vpxor ymm8, ymm8, ymm8
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+32]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+64]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+96]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+128]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+160]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+192]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+224]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+256]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+288]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+320]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+352]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+384]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+416]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+448]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+480]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+512]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+544]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+576]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+608]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+640]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+672]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+704]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+736]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+768]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+800]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+832]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+864]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+896]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+928]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+960]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+992]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1024]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1056]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1088]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1120]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1152]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1184]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1216]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1248]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1280]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1312]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1344]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1376]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1408]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1440]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1472]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1504]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1536]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1568]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1600]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1632]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1664]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1696]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1728]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1760]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1792]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1824]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1856]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1888]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1920]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1952]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1984]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2016]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2048]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2080]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2112]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2144]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2176]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2208]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2240]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2272]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2304]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2336]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2368]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2400]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2432]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2464]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2496]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2528]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2560]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2592]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2624]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2656]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2688]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2720]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2752]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2784]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2816]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2848]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2880]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2912]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2944]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2976]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3008]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3040]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3072]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3104]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3136]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3168]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3200]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3232]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3264]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3296]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3328]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3360]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3392]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3424]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3456]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3488]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3520]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3552]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3584]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3616]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3648]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3680]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3712]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3744]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3776]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3808]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3840]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3872]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3904]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3936]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+3968]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4000]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4032]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4064]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4096]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4128]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4160]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4192]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4224]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4256]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4288]
	vpor ymm8, ymm8, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4320]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4352]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4384]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4416]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4448]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4480]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4512]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4544]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+4576]
	vpor ymm8, ymm8, ymm11
	vmovdqu YMMWORD PTR [rdi+3328], ymm0
	vmovdqu YMMWORD PTR [rdi+3360], ymm1
	vmovdqu YMMWORD PTR [rdi+3392], ymm2
	vmovdqu YMMWORD PTR [rdi+3424], ymm3
	vmovdqu YMMWORD PTR [rdi+3456], ymm4
	vmovdqu YMMWORD PTR [rdi+3488], ymm5
	vmovdqu YMMWORD PTR [rdi+3520], ymm6
	vmovdqu YMMWORD PTR [rdi+3552], ymm7
	vmovdqu YMMWORD PTR [rdi+3584], ymm8
	vzeroupper
	vmovdqu ymm15, YMMWORD PTR [r10+160]
	vmovdqu ymm9, YMMWORD PTR [rdi+3328]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3328], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3360]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3360], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3392]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3392], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3424]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3424], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3456]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3456], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3488]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3488], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3520]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3520], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3552]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3552], ymm9
	vmovdqu ymm9, YMMWORD PTR [rdi+3584]
	vpand ymm10, ymm9, ymm15
	vpsubq ymm9, ymm9, ymm10
	vpsubq ymm9, ymm9, ymm10
	vmovdqu YMMWORD PTR [rdi+3584], ymm9
	vmovdqu ymm0, YMMWORD PTR [rdi+3904]
	vmovq xmm9, QWORD PTR [rdi+3616]
	vpermq ymm0, ymm0, 117
	vpaddq ymm0, ymm0, ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3936]
	vmovq xmm9, QWORD PTR [rdi+3648]
	vpermq ymm1, ymm1, 117
	vpaddq ymm1, ymm1, ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3968]
	vmovq xmm9, QWORD PTR [rdi+3680]
	vpermq ymm2, ymm2, 117
	vpaddq ymm2, ymm2, ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+4000]
	vmovq xmm9, QWORD PTR [rdi+3712]
	vpermq ymm3, ymm3, 117
	vpaddq ymm3, ymm3, ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+4032]
	vmovq xmm9, QWORD PTR [rdi+3744]
	vpermq ymm4, ymm4, 117
	vpaddq ymm4, ymm4, ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+4064]
	vmovq xmm9, QWORD PTR [rdi+3776]
	vpermq ymm5, ymm5, 117
	vpaddq ymm5, ymm5, ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+4096]
	vmovq xmm9, QWORD PTR [rdi+3808]
	vpermq ymm6, ymm6, 117
	vpaddq ymm6, ymm6, ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+4128]
	vmovq xmm9, QWORD PTR [rdi+3840]
	vpermq ymm7, ymm7, 117
	vpaddq ymm7, ymm7, ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+4160]
	vmovq xmm9, QWORD PTR [rdi+3872]
	vpermq ymm8, ymm8, 117
	vpaddq ymm8, ymm8, ymm9
	mov r11d, 5
24:
	call {vg_p521_double_avx2}
	sub r11, 1
	jne 24b
	call {vg_p521_add_avx2}
	test rbx, rbx
	jne 23b
	vpxor ymm15, ymm15, ymm15
	vpbroadcastq ymm0, QWORD PTR [rdi+3616]
	vpbroadcastq ymm10, QWORD PTR [rdi+3640]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3912]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm0, ymm0, ymm11, 3
	vpblendd ymm0, ymm0, ymm12, 12
	vpbroadcastq ymm1, QWORD PTR [rdi+3648]
	vpbroadcastq ymm10, QWORD PTR [rdi+3672]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3944]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm1, ymm1, ymm11, 3
	vpblendd ymm1, ymm1, ymm12, 12
	vpbroadcastq ymm2, QWORD PTR [rdi+3680]
	vpbroadcastq ymm10, QWORD PTR [rdi+3704]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+3976]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm2, ymm2, ymm11, 3
	vpblendd ymm2, ymm2, ymm12, 12
	vpbroadcastq ymm3, QWORD PTR [rdi+3712]
	vpbroadcastq ymm10, QWORD PTR [rdi+3736]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+4008]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm3, ymm3, ymm11, 3
	vpblendd ymm3, ymm3, ymm12, 12
	vpbroadcastq ymm4, QWORD PTR [rdi+3744]
	vpbroadcastq ymm10, QWORD PTR [rdi+3768]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+4040]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm4, ymm4, ymm11, 3
	vpblendd ymm4, ymm4, ymm12, 12
	vpbroadcastq ymm5, QWORD PTR [rdi+3776]
	vpbroadcastq ymm10, QWORD PTR [rdi+3800]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+4072]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm5, ymm5, ymm11, 3
	vpblendd ymm5, ymm5, ymm12, 12
	vpbroadcastq ymm6, QWORD PTR [rdi+3808]
	vpbroadcastq ymm10, QWORD PTR [rdi+3832]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+4104]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm6, ymm6, ymm11, 3
	vpblendd ymm6, ymm6, ymm12, 12
	vpbroadcastq ymm7, QWORD PTR [rdi+3840]
	vpbroadcastq ymm10, QWORD PTR [rdi+3864]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+4136]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm7, ymm7, ymm11, 3
	vpblendd ymm7, ymm7, ymm12, 12
	vpbroadcastq ymm8, QWORD PTR [rdi+3872]
	vpbroadcastq ymm10, QWORD PTR [rdi+3896]
	vpxor ymm11, ymm11, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpaddq ymm11, ymm11, ymm11
	vpbroadcastq ymm12, QWORD PTR [rdi+4168]
	vpaddq ymm12, ymm12, ymm12
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm12, 12
	call {vg_p521_words_avx2}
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
	call {vg_p521_mul_mod_p}
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	mov esi, 1072
	mov edx, 1072
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov esi, 1704
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov esi, 1216
	mov edx, 1704
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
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
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov eax, 8388608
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
	call {vg_inv9}
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p}
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p}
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
	add rsp, 8
	pop rbp
	ret
	.p2align 6

vg_ecdh_p521:
	push rbp
	mov rbp, rsp
	sub rsp, 8
	test byte ptr [rsp], 0
	mov r8, rcx
	mov r9, rdx
	mov rcx, rsi
	add rdx, 1
	call {vg_p521_setup}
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
	call {vg_p521_peer}
	call {vg_p521_check_point}
	mov r8, QWORD PTR [rdi+2360]
	and r8, 511
	mov QWORD PTR [rdi+2360], r8
	movabs rax, -8608480567731124088
	mov QWORD PTR [rdi+5176], rax
	mov QWORD PTR [rdi+5184], rax
	mov QWORD PTR [rdi+5192], rax
	mov QWORD PTR [rdi+5200], rax
	mov QWORD PTR [rdi+5208], rax
	mov QWORD PTR [rdi+5216], rax
	mov QWORD PTR [rdi+5224], rax
	mov QWORD PTR [rdi+5232], rax
	mov eax, 2184
	mov QWORD PTR [rdi+5240], rax
	xor eax, eax
	mov QWORD PTR [rdi+5248], rax
	mov r8, QWORD PTR [rdi+5176]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+5176], r8
	mov r8, QWORD PTR [rdi+5184]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+5184], r8
	mov r8, QWORD PTR [rdi+5192]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+5192], r8
	mov r8, QWORD PTR [rdi+5200]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+5200], r8
	mov r8, QWORD PTR [rdi+5208]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+5208], r8
	mov r8, QWORD PTR [rdi+5216]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+5216], r8
	mov r8, QWORD PTR [rdi+5224]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+5224], r8
	mov r8, QWORD PTR [rdi+5232]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+5232], r8
	mov r8, QWORD PTR [rdi+5240]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+5240], r8
	mov r8, QWORD PTR [rdi+5248]
	adc r8, 0
	mov QWORD PTR [rdi+5248], r8
	xor ebx, ebx
21:
	movzx eax, BYTE PTR [rdi+rbx*1+5176]
	mov rdx, rax
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+5320], dl
	mov rdx, rax
	shr rdx, 1
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+5321], dl
	mov rdx, rax
	shr rdx, 2
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+5322], dl
	mov rdx, rax
	shr rdx, 3
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+5323], dl
	mov rdx, rax
	shr rdx, 4
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+5324], dl
	mov rdx, rax
	shr rdx, 5
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+5325], dl
	mov rdx, rax
	shr rdx, 6
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+5326], dl
	mov rdx, rax
	shr rdx, 7
	and rdx, 1
	mov BYTE PTR [rdi+rbx*8+5327], dl
	add rbx, 1
	cmp rbx, 80
	jne 21b
	mov rax, QWORD PTR [rdi+2800]
	mov QWORD PTR [rdi+6112], rax
	mov rax, QWORD PTR [rdi+2808]
	mov QWORD PTR [rdi+6120], rax
	mov rax, QWORD PTR [rdi+2816]
	mov QWORD PTR [rdi+6128], rax
	mov rax, QWORD PTR [rdi+2824]
	mov QWORD PTR [rdi+6136], rax
	mov rax, QWORD PTR [rdi+2832]
	mov QWORD PTR [rdi+6144], rax
	mov rax, QWORD PTR [rdi+2840]
	mov QWORD PTR [rdi+6152], rax
	mov rax, QWORD PTR [rdi+2848]
	mov QWORD PTR [rdi+6160], rax
	mov rax, QWORD PTR [rdi+2856]
	mov QWORD PTR [rdi+6168], rax
	mov rax, QWORD PTR [rdi+2864]
	mov QWORD PTR [rdi+6176], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+6184], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+6192], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+6200], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+6208], rax
	mov rax, QWORD PTR [rdi+3192]
	mov QWORD PTR [rdi+6216], rax
	mov rax, QWORD PTR [rdi+3200]
	mov QWORD PTR [rdi+6224], rax
	mov rax, QWORD PTR [rdi+3208]
	mov QWORD PTR [rdi+6232], rax
	mov rax, QWORD PTR [rdi+3216]
	mov QWORD PTR [rdi+6240], rax
	mov rax, QWORD PTR [rdi+3224]
	mov QWORD PTR [rdi+6248], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [rdi+6256], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+6264], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [rdi+6272], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+6280], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [rdi+6288], rax
	mov rax, QWORD PTR [rdi+464]
	mov QWORD PTR [rdi+6296], rax
	mov rax, QWORD PTR [rdi+472]
	mov QWORD PTR [rdi+6304], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rdi+6312], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [rdi+6320], rax
	mov rax, QWORD PTR [rdi+2800]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+2808]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+2816]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+2824]
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [rdi+2832]
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [rdi+2840]
	mov QWORD PTR [rdi+1544], rax
	mov rax, QWORD PTR [rdi+2848]
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rdi+2856]
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rdi+2864]
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rdi+3160]
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+3168]
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+3176]
	mov QWORD PTR [rdi+1592], rax
	mov rax, QWORD PTR [rdi+3184]
	mov QWORD PTR [rdi+1600], rax
	mov rax, QWORD PTR [rdi+3192]
	mov QWORD PTR [rdi+1608], rax
	mov rax, QWORD PTR [rdi+3200]
	mov QWORD PTR [rdi+1616], rax
	mov rax, QWORD PTR [rdi+3208]
	mov QWORD PTR [rdi+1624], rax
	mov rax, QWORD PTR [rdi+3216]
	mov QWORD PTR [rdi+1632], rax
	mov rax, QWORD PTR [rdi+3224]
	mov QWORD PTR [rdi+1640], rax
	mov rax, QWORD PTR [rdi+424]
	mov QWORD PTR [rdi+1648], rax
	mov rax, QWORD PTR [rdi+432]
	mov QWORD PTR [rdi+1656], rax
	mov rax, QWORD PTR [rdi+440]
	mov QWORD PTR [rdi+1664], rax
	mov rax, QWORD PTR [rdi+448]
	mov QWORD PTR [rdi+1672], rax
	mov rax, QWORD PTR [rdi+456]
	mov QWORD PTR [rdi+1680], rax
	mov rax, QWORD PTR [rdi+464]
	mov QWORD PTR [rdi+1688], rax
	mov rax, QWORD PTR [rdi+472]
	mov QWORD PTR [rdi+1696], rax
	mov rax, QWORD PTR [rdi+480]
	mov QWORD PTR [rdi+1704], rax
	mov rax, QWORD PTR [rdi+488]
	mov QWORD PTR [rdi+1712], rax
	mov ebx, 7
22:
	sub rbx, 1
	mov esi, 1720
	mov edx, 1504
	mov ecx, 2800
	call {vg_p521_mul_mod_p}
	mov esi, 1792
	mov edx, 1576
	mov ecx, 3160
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1648
	mov ecx, 424
	call {vg_p521_mul_mod_p}
	add rdi, 1504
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
	add rdi, 360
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
	sub rdi, 1936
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
	add rdi, 360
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
	add rdi, -1152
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
	sub rdi, 2008
	mov esi, 1936
	mov edx, 1936
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	add rdi, 1720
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
	add rdi, 216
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
	sub rdi, 2008
	add rdi, 1936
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
	sub rdi, 1936
	add rdi, 1576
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
	add rdi, 360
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
	sub rdi, 2008
	add rdi, 3160
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -2736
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
	add rdi, 864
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
	sub rdi, 1288
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	add rdi, 1792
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
	add rdi, -576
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
	sub rdi, 1288
	add rdi, 2008
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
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
	add rdi, 720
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
	sub rdi, 2008
	add rdi, 1504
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
	add rdi, -360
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
	sub rdi, 1288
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
	add rdi, -2376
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
	add rdi, 936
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
	sub rdi, 1360
	call {vg_p521_rcb3_tail}
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1544], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+1592], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1600], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1608], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1616], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1624], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1632], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1640], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1648], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1656], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1664], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1672], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1680], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1688], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1696], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1704], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1712], rax
	mov eax, 7
	sub rax, rbx
	mov ecx, 216
	mul rcx
	mov rdx, rdi
	add rdx, 6112
	add rdx, rax
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdx], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdx+8], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdx+16], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdx+24], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdx+32], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdx+40], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdx+48], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdx+56], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdx+64], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdx+72], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdx+80], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdx+88], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdx+96], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdx+104], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdx+112], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdx+120], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdx+128], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdx+136], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdx+144], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdx+152], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdx+160], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdx+168], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdx+176], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdx+184], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdx+192], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdx+200], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdx+208], rax
	test rbx, rbx
	jne 22b
	mov rax, QWORD PTR [rdi+6256]
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+6264]
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+6272]
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+6280]
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+6288]
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+6296]
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+6304]
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+6312]
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+6320]
	mov QWORD PTR [rdi+1496], rax
	mov esi, 1720
	mov edx, 1432
	mov ecx, 6472
	call {vg_p521_mul_mod_p}
	mov esi, 1792
	mov edx, 1720
	mov ecx, 6688
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1792
	mov ecx, 6904
	call {vg_p521_mul_mod_p}
	mov esi, 1936
	mov edx, 1864
	mov ecx, 7120
	call {vg_p521_mul_mod_p}
	mov esi, 2008
	mov edx, 1936
	mov ecx, 7336
	call {vg_p521_mul_mod_p}
	mov esi, 2080
	mov edx, 2008
	mov ecx, 7552
	call {vg_p521_mul_mod_p}
	mov esi, 1216
	mov edx, 2080
	mov ecx, 7768
	call {vg_p521_mul_mod_p}
	mov rax, QWORD PTR [rdi+5320]
	mov QWORD PTR [rdi+4472], rax
	mov rax, QWORD PTR [rdi+5328]
	mov QWORD PTR [rdi+4480], rax
	mov rax, QWORD PTR [rdi+5336]
	mov QWORD PTR [rdi+4488], rax
	mov rax, QWORD PTR [rdi+5344]
	mov QWORD PTR [rdi+4496], rax
	mov rax, QWORD PTR [rdi+5352]
	mov QWORD PTR [rdi+4504], rax
	mov rax, QWORD PTR [rdi+5360]
	mov QWORD PTR [rdi+4512], rax
	mov rax, QWORD PTR [rdi+5368]
	mov QWORD PTR [rdi+4520], rax
	mov rax, QWORD PTR [rdi+5376]
	mov QWORD PTR [rdi+4528], rax
	mov rax, QWORD PTR [rdi+5384]
	mov QWORD PTR [rdi+4536], rax
	mov rax, QWORD PTR [rdi+5392]
	mov QWORD PTR [rdi+4544], rax
	mov rax, QWORD PTR [rdi+5400]
	mov QWORD PTR [rdi+4552], rax
	mov rax, QWORD PTR [rdi+5408]
	mov QWORD PTR [rdi+4560], rax
	mov rax, QWORD PTR [rdi+5416]
	mov QWORD PTR [rdi+4568], rax
	mov rax, QWORD PTR [rdi+5424]
	mov QWORD PTR [rdi+4576], rax
	mov rax, QWORD PTR [rdi+5432]
	mov QWORD PTR [rdi+4584], rax
	mov rax, QWORD PTR [rdi+5440]
	mov QWORD PTR [rdi+4592], rax
	mov rax, QWORD PTR [rdi+5448]
	mov QWORD PTR [rdi+4600], rax
	mov rax, QWORD PTR [rdi+5456]
	mov QWORD PTR [rdi+4608], rax
	mov rax, QWORD PTR [rdi+5464]
	mov QWORD PTR [rdi+4616], rax
	mov rax, QWORD PTR [rdi+5472]
	mov QWORD PTR [rdi+4624], rax
	mov rax, QWORD PTR [rdi+5480]
	mov QWORD PTR [rdi+4632], rax
	mov rax, QWORD PTR [rdi+5488]
	mov QWORD PTR [rdi+4640], rax
	mov rax, QWORD PTR [rdi+5496]
	mov QWORD PTR [rdi+4648], rax
	mov rax, QWORD PTR [rdi+5504]
	mov QWORD PTR [rdi+4656], rax
	mov rax, QWORD PTR [rdi+5512]
	mov QWORD PTR [rdi+4664], rax
	mov rax, QWORD PTR [rdi+5520]
	mov QWORD PTR [rdi+4672], rax
	mov rax, QWORD PTR [rdi+5528]
	mov QWORD PTR [rdi+4680], rax
	mov rax, QWORD PTR [rdi+5536]
	mov QWORD PTR [rdi+4688], rax
	mov rax, QWORD PTR [rdi+5544]
	mov QWORD PTR [rdi+4696], rax
	mov rax, QWORD PTR [rdi+5552]
	mov QWORD PTR [rdi+4704], rax
	mov rax, QWORD PTR [rdi+5560]
	mov QWORD PTR [rdi+4712], rax
	mov rax, QWORD PTR [rdi+5568]
	mov QWORD PTR [rdi+4720], rax
	mov rax, QWORD PTR [rdi+5576]
	mov QWORD PTR [rdi+4728], rax
	mov rax, QWORD PTR [rdi+5584]
	mov QWORD PTR [rdi+4736], rax
	mov rax, QWORD PTR [rdi+5592]
	mov QWORD PTR [rdi+4744], rax
	mov rax, QWORD PTR [rdi+5600]
	mov QWORD PTR [rdi+4752], rax
	mov rax, QWORD PTR [rdi+5608]
	mov QWORD PTR [rdi+4760], rax
	mov rax, QWORD PTR [rdi+5616]
	mov QWORD PTR [rdi+4768], rax
	mov rax, QWORD PTR [rdi+5624]
	mov QWORD PTR [rdi+4776], rax
	mov rax, QWORD PTR [rdi+5632]
	mov QWORD PTR [rdi+4784], rax
	mov rax, QWORD PTR [rdi+5640]
	mov QWORD PTR [rdi+4792], rax
	mov rax, QWORD PTR [rdi+5648]
	mov QWORD PTR [rdi+4800], rax
	mov rax, QWORD PTR [rdi+5656]
	mov QWORD PTR [rdi+4808], rax
	mov rax, QWORD PTR [rdi+5664]
	mov QWORD PTR [rdi+4816], rax
	mov rax, QWORD PTR [rdi+5672]
	mov QWORD PTR [rdi+4824], rax
	mov rax, QWORD PTR [rdi+5680]
	mov QWORD PTR [rdi+4832], rax
	mov rax, QWORD PTR [rdi+5688]
	mov QWORD PTR [rdi+4840], rax
	mov rax, QWORD PTR [rdi+2224]
	mov QWORD PTR [rdi+4848], rax
	mov rax, QWORD PTR [rdi+2232]
	mov QWORD PTR [rdi+4856], rax
	mov rax, QWORD PTR [rdi+2240]
	mov QWORD PTR [rdi+4864], rax
	mov rax, QWORD PTR [rdi+2248]
	mov QWORD PTR [rdi+4872], rax
	mov rax, QWORD PTR [rdi+2256]
	mov QWORD PTR [rdi+4880], rax
	mov rax, QWORD PTR [rdi+2264]
	mov QWORD PTR [rdi+4888], rax
	mov rax, QWORD PTR [rdi+2272]
	mov QWORD PTR [rdi+4896], rax
	mov rax, QWORD PTR [rdi+2280]
	mov QWORD PTR [rdi+4904], rax
	mov rax, QWORD PTR [rdi+2288]
	mov QWORD PTR [rdi+4912], rax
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
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov eax, 8388608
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
	call {vg_inv9}
	mov rax, QWORD PTR [rdi+2152]
	mov QWORD PTR [rdi+1504], rax
	mov rax, QWORD PTR [rdi+2160]
	mov QWORD PTR [rdi+1512], rax
	mov rax, QWORD PTR [rdi+2168]
	mov QWORD PTR [rdi+1520], rax
	mov rax, QWORD PTR [rdi+2176]
	mov QWORD PTR [rdi+1528], rax
	mov rax, QWORD PTR [rdi+2184]
	mov QWORD PTR [rdi+1536], rax
	mov rax, QWORD PTR [rdi+2192]
	mov QWORD PTR [rdi+1544], rax
	mov rax, QWORD PTR [rdi+2200]
	mov QWORD PTR [rdi+1552], rax
	mov rax, QWORD PTR [rdi+2208]
	mov QWORD PTR [rdi+1560], rax
	mov rax, QWORD PTR [rdi+2216]
	mov QWORD PTR [rdi+1568], rax
	mov rax, QWORD PTR [rdi+4848]
	mov QWORD PTR [rdi+2224], rax
	mov rax, QWORD PTR [rdi+4856]
	mov QWORD PTR [rdi+2232], rax
	mov rax, QWORD PTR [rdi+4864]
	mov QWORD PTR [rdi+2240], rax
	mov rax, QWORD PTR [rdi+4872]
	mov QWORD PTR [rdi+2248], rax
	mov rax, QWORD PTR [rdi+4880]
	mov QWORD PTR [rdi+2256], rax
	mov rax, QWORD PTR [rdi+4888]
	mov QWORD PTR [rdi+2264], rax
	mov rax, QWORD PTR [rdi+4896]
	mov QWORD PTR [rdi+2272], rax
	mov rax, QWORD PTR [rdi+4904]
	mov QWORD PTR [rdi+2280], rax
	mov rax, QWORD PTR [rdi+4912]
	mov QWORD PTR [rdi+2288], rax
	mov rax, QWORD PTR [rdi+4472]
	mov QWORD PTR [rdi+5320], rax
	mov rax, QWORD PTR [rdi+4480]
	mov QWORD PTR [rdi+5328], rax
	mov rax, QWORD PTR [rdi+4488]
	mov QWORD PTR [rdi+5336], rax
	mov rax, QWORD PTR [rdi+4496]
	mov QWORD PTR [rdi+5344], rax
	mov rax, QWORD PTR [rdi+4504]
	mov QWORD PTR [rdi+5352], rax
	mov rax, QWORD PTR [rdi+4512]
	mov QWORD PTR [rdi+5360], rax
	mov rax, QWORD PTR [rdi+4520]
	mov QWORD PTR [rdi+5368], rax
	mov rax, QWORD PTR [rdi+4528]
	mov QWORD PTR [rdi+5376], rax
	mov rax, QWORD PTR [rdi+4536]
	mov QWORD PTR [rdi+5384], rax
	mov rax, QWORD PTR [rdi+4544]
	mov QWORD PTR [rdi+5392], rax
	mov rax, QWORD PTR [rdi+4552]
	mov QWORD PTR [rdi+5400], rax
	mov rax, QWORD PTR [rdi+4560]
	mov QWORD PTR [rdi+5408], rax
	mov rax, QWORD PTR [rdi+4568]
	mov QWORD PTR [rdi+5416], rax
	mov rax, QWORD PTR [rdi+4576]
	mov QWORD PTR [rdi+5424], rax
	mov rax, QWORD PTR [rdi+4584]
	mov QWORD PTR [rdi+5432], rax
	mov rax, QWORD PTR [rdi+4592]
	mov QWORD PTR [rdi+5440], rax
	mov rax, QWORD PTR [rdi+4600]
	mov QWORD PTR [rdi+5448], rax
	mov rax, QWORD PTR [rdi+4608]
	mov QWORD PTR [rdi+5456], rax
	mov rax, QWORD PTR [rdi+4616]
	mov QWORD PTR [rdi+5464], rax
	mov rax, QWORD PTR [rdi+4624]
	mov QWORD PTR [rdi+5472], rax
	mov rax, QWORD PTR [rdi+4632]
	mov QWORD PTR [rdi+5480], rax
	mov rax, QWORD PTR [rdi+4640]
	mov QWORD PTR [rdi+5488], rax
	mov rax, QWORD PTR [rdi+4648]
	mov QWORD PTR [rdi+5496], rax
	mov rax, QWORD PTR [rdi+4656]
	mov QWORD PTR [rdi+5504], rax
	mov rax, QWORD PTR [rdi+4664]
	mov QWORD PTR [rdi+5512], rax
	mov rax, QWORD PTR [rdi+4672]
	mov QWORD PTR [rdi+5520], rax
	mov rax, QWORD PTR [rdi+4680]
	mov QWORD PTR [rdi+5528], rax
	mov rax, QWORD PTR [rdi+4688]
	mov QWORD PTR [rdi+5536], rax
	mov rax, QWORD PTR [rdi+4696]
	mov QWORD PTR [rdi+5544], rax
	mov rax, QWORD PTR [rdi+4704]
	mov QWORD PTR [rdi+5552], rax
	mov rax, QWORD PTR [rdi+4712]
	mov QWORD PTR [rdi+5560], rax
	mov rax, QWORD PTR [rdi+4720]
	mov QWORD PTR [rdi+5568], rax
	mov rax, QWORD PTR [rdi+4728]
	mov QWORD PTR [rdi+5576], rax
	mov rax, QWORD PTR [rdi+4736]
	mov QWORD PTR [rdi+5584], rax
	mov rax, QWORD PTR [rdi+4744]
	mov QWORD PTR [rdi+5592], rax
	mov rax, QWORD PTR [rdi+4752]
	mov QWORD PTR [rdi+5600], rax
	mov rax, QWORD PTR [rdi+4760]
	mov QWORD PTR [rdi+5608], rax
	mov rax, QWORD PTR [rdi+4768]
	mov QWORD PTR [rdi+5616], rax
	mov rax, QWORD PTR [rdi+4776]
	mov QWORD PTR [rdi+5624], rax
	mov rax, QWORD PTR [rdi+4784]
	mov QWORD PTR [rdi+5632], rax
	mov rax, QWORD PTR [rdi+4792]
	mov QWORD PTR [rdi+5640], rax
	mov rax, QWORD PTR [rdi+4800]
	mov QWORD PTR [rdi+5648], rax
	mov rax, QWORD PTR [rdi+4808]
	mov QWORD PTR [rdi+5656], rax
	mov rax, QWORD PTR [rdi+4816]
	mov QWORD PTR [rdi+5664], rax
	mov rax, QWORD PTR [rdi+4824]
	mov QWORD PTR [rdi+5672], rax
	mov rax, QWORD PTR [rdi+4832]
	mov QWORD PTR [rdi+5680], rax
	mov rax, QWORD PTR [rdi+4840]
	mov QWORD PTR [rdi+5688], rax
	mov esi, 1288
	mov edx, 1504
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov esi, 1504
	mov edx, 1504
	mov ecx, 7768
	call {vg_p521_mul_mod_p}
	mov esi, 7624
	mov edx, 7624
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 7696
	mov edx, 7696
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 1288
	mov edx, 1504
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	mov esi, 1504
	mov edx, 1504
	mov ecx, 7552
	call {vg_p521_mul_mod_p}
	mov esi, 7408
	mov edx, 7408
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 7480
	mov edx, 7480
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov esi, 1504
	mov edx, 1504
	mov ecx, 7336
	call {vg_p521_mul_mod_p}
	mov esi, 7192
	mov edx, 7192
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 7264
	mov edx, 7264
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov esi, 1504
	mov edx, 1504
	mov ecx, 7120
	call {vg_p521_mul_mod_p}
	mov esi, 6976
	mov edx, 6976
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 7048
	mov edx, 7048
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov esi, 1504
	mov edx, 1504
	mov ecx, 6904
	call {vg_p521_mul_mod_p}
	mov esi, 6760
	mov edx, 6760
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 6832
	mov edx, 6832
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov esi, 1504
	mov edx, 1504
	mov ecx, 6688
	call {vg_p521_mul_mod_p}
	mov esi, 6544
	mov edx, 6544
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 6616
	mov edx, 6616
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov esi, 1504
	mov edx, 1504
	mov ecx, 6472
	call {vg_p521_mul_mod_p}
	mov esi, 6328
	mov edx, 6328
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 6400
	mov edx, 6400
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov esi, 6112
	mov edx, 6112
	mov ecx, 1504
	call {vg_p521_mul_mod_p}
	mov esi, 6184
	mov edx, 6184
	mov ecx, 1504
	call {vg_p521_mul_mod_p}
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+6256], rax
	xor eax, eax
	mov QWORD PTR [rdi+6264], rax
	mov QWORD PTR [rdi+6272], rax
	mov QWORD PTR [rdi+6280], rax
	mov QWORD PTR [rdi+6288], rax
	mov QWORD PTR [rdi+6296], rax
	mov QWORD PTR [rdi+6304], rax
	mov QWORD PTR [rdi+6312], rax
	mov QWORD PTR [rdi+6320], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+6472], rax
	xor eax, eax
	mov QWORD PTR [rdi+6480], rax
	mov QWORD PTR [rdi+6488], rax
	mov QWORD PTR [rdi+6496], rax
	mov QWORD PTR [rdi+6504], rax
	mov QWORD PTR [rdi+6512], rax
	mov QWORD PTR [rdi+6520], rax
	mov QWORD PTR [rdi+6528], rax
	mov QWORD PTR [rdi+6536], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+6688], rax
	xor eax, eax
	mov QWORD PTR [rdi+6696], rax
	mov QWORD PTR [rdi+6704], rax
	mov QWORD PTR [rdi+6712], rax
	mov QWORD PTR [rdi+6720], rax
	mov QWORD PTR [rdi+6728], rax
	mov QWORD PTR [rdi+6736], rax
	mov QWORD PTR [rdi+6744], rax
	mov QWORD PTR [rdi+6752], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+6904], rax
	xor eax, eax
	mov QWORD PTR [rdi+6912], rax
	mov QWORD PTR [rdi+6920], rax
	mov QWORD PTR [rdi+6928], rax
	mov QWORD PTR [rdi+6936], rax
	mov QWORD PTR [rdi+6944], rax
	mov QWORD PTR [rdi+6952], rax
	mov QWORD PTR [rdi+6960], rax
	mov QWORD PTR [rdi+6968], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+7120], rax
	xor eax, eax
	mov QWORD PTR [rdi+7128], rax
	mov QWORD PTR [rdi+7136], rax
	mov QWORD PTR [rdi+7144], rax
	mov QWORD PTR [rdi+7152], rax
	mov QWORD PTR [rdi+7160], rax
	mov QWORD PTR [rdi+7168], rax
	mov QWORD PTR [rdi+7176], rax
	mov QWORD PTR [rdi+7184], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+7336], rax
	xor eax, eax
	mov QWORD PTR [rdi+7344], rax
	mov QWORD PTR [rdi+7352], rax
	mov QWORD PTR [rdi+7360], rax
	mov QWORD PTR [rdi+7368], rax
	mov QWORD PTR [rdi+7376], rax
	mov QWORD PTR [rdi+7384], rax
	mov QWORD PTR [rdi+7392], rax
	mov QWORD PTR [rdi+7400], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+7552], rax
	xor eax, eax
	mov QWORD PTR [rdi+7560], rax
	mov QWORD PTR [rdi+7568], rax
	mov QWORD PTR [rdi+7576], rax
	mov QWORD PTR [rdi+7584], rax
	mov QWORD PTR [rdi+7592], rax
	mov QWORD PTR [rdi+7600], rax
	mov QWORD PTR [rdi+7608], rax
	mov QWORD PTR [rdi+7616], rax
	movabs rax, 36028797018963968
	mov QWORD PTR [rdi+7768], rax
	xor eax, eax
	mov QWORD PTR [rdi+7776], rax
	mov QWORD PTR [rdi+7784], rax
	mov QWORD PTR [rdi+7792], rax
	mov QWORD PTR [rdi+7800], rax
	mov QWORD PTR [rdi+7808], rax
	mov QWORD PTR [rdi+7816], rax
	mov QWORD PTR [rdi+7824], rax
	mov QWORD PTR [rdi+7832], rax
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
	mov ebx, 131
23:
	sub rbx, 1
	add rbx, 16384
24:
	call {vg_p521_ecdh_double}
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1280], rax
	sub rbx, 4096
	cmp rbx, 4096
	jae 24b
	test rbx, rbx
	je 25f
	call {vg_p521_win_entry}
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov esi, 1792
	mov edx, 1504
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1216
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1576
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	add rdi, 1792
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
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
	add rdi, 720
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
	sub rdi, 1792
	add rdi, 1864
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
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
	add rdi, 720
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
	sub rdi, 1864
	mov esi, 1936
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov esi, 2008
	mov edx, 1792
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov esi, 1936
	mov edx, 1072
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov esi, 1288
	mov edx, 1864
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	add rdi, 1288
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 720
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
	add rdi, -720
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
	sub rdi, 1288
	add rdi, 1936
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rsi, rsi
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	mov rax, r15
	shr rax, 9
	add rsi, rax
	and r15, 511
	add rdi, 144
	mov QWORD PTR [rdi], rsi
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2080
	add rdi, 1288
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 792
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
	add rdi, -792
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
	sub rdi, 1288
	add rdi, 1936
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -648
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
	add rdi, 648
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
	sub rdi, 1936
	mov esi, 1936
	mov edx, 1864
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov esi, 2008
	mov edx, 1144
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	add rdi, 1936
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
	add rdi, -648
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
	sub rdi, 1360
	mov esi, 1432
	mov edx, 1216
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rdx, QWORD PTR [rdi+1648]
	or rdx, QWORD PTR [rdi+1656]
	or rdx, QWORD PTR [rdi+1664]
	or rdx, QWORD PTR [rdi+1672]
	or rdx, QWORD PTR [rdi+1680]
	or rdx, QWORD PTR [rdi+1688]
	or rdx, QWORD PTR [rdi+1696]
	or rdx, QWORD PTR [rdi+1704]
	or rdx, QWORD PTR [rdi+1712]
	cmp rdx, 1
	sbb rdx, rdx
	mov rcx, rdx
	mov rax, QWORD PTR [rdi+1288]
	mov rdx, QWORD PTR [rdi+1072]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1288], rax
	mov rax, QWORD PTR [rdi+1296]
	mov rdx, QWORD PTR [rdi+1080]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1296], rax
	mov rax, QWORD PTR [rdi+1304]
	mov rdx, QWORD PTR [rdi+1088]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1304], rax
	mov rax, QWORD PTR [rdi+1312]
	mov rdx, QWORD PTR [rdi+1096]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1312], rax
	mov rax, QWORD PTR [rdi+1320]
	mov rdx, QWORD PTR [rdi+1104]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1320], rax
	mov rax, QWORD PTR [rdi+1328]
	mov rdx, QWORD PTR [rdi+1112]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1328], rax
	mov rax, QWORD PTR [rdi+1336]
	mov rdx, QWORD PTR [rdi+1120]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1336], rax
	mov rax, QWORD PTR [rdi+1344]
	mov rdx, QWORD PTR [rdi+1128]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1344], rax
	mov rax, QWORD PTR [rdi+1352]
	mov rdx, QWORD PTR [rdi+1136]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1352], rax
	mov rax, QWORD PTR [rdi+1360]
	mov rdx, QWORD PTR [rdi+1144]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+1368]
	mov rdx, QWORD PTR [rdi+1152]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+1376]
	mov rdx, QWORD PTR [rdi+1160]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+1384]
	mov rdx, QWORD PTR [rdi+1168]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+1392]
	mov rdx, QWORD PTR [rdi+1176]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+1400]
	mov rdx, QWORD PTR [rdi+1184]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+1408]
	mov rdx, QWORD PTR [rdi+1192]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+1416]
	mov rdx, QWORD PTR [rdi+1200]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+1424]
	mov rdx, QWORD PTR [rdi+1208]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1424], rax
	mov rax, QWORD PTR [rdi+1432]
	mov rdx, QWORD PTR [rdi+1216]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1432], rax
	mov rax, QWORD PTR [rdi+1440]
	mov rdx, QWORD PTR [rdi+1224]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1440], rax
	mov rax, QWORD PTR [rdi+1448]
	mov rdx, QWORD PTR [rdi+1232]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1448], rax
	mov rax, QWORD PTR [rdi+1456]
	mov rdx, QWORD PTR [rdi+1240]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1456], rax
	mov rax, QWORD PTR [rdi+1464]
	mov rdx, QWORD PTR [rdi+1248]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1464], rax
	mov rax, QWORD PTR [rdi+1472]
	mov rdx, QWORD PTR [rdi+1256]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1472], rax
	mov rax, QWORD PTR [rdi+1480]
	mov rdx, QWORD PTR [rdi+1264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1480], rax
	mov rax, QWORD PTR [rdi+1488]
	mov rdx, QWORD PTR [rdi+1272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1488], rax
	mov rax, QWORD PTR [rdi+1496]
	mov rdx, QWORD PTR [rdi+1280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1496], rax
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	cmp rdx, 1
	sbb rdx, rdx
	mov rcx, rdx
	mov rax, QWORD PTR [rdi+1288]
	mov rdx, QWORD PTR [rdi+1504]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov rdx, QWORD PTR [rdi+1512]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1304]
	mov rdx, QWORD PTR [rdi+1520]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1312]
	mov rdx, QWORD PTR [rdi+1528]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1320]
	mov rdx, QWORD PTR [rdi+1536]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1328]
	mov rdx, QWORD PTR [rdi+1544]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1336]
	mov rdx, QWORD PTR [rdi+1552]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1344]
	mov rdx, QWORD PTR [rdi+1560]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1352]
	mov rdx, QWORD PTR [rdi+1568]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1360]
	mov rdx, QWORD PTR [rdi+1576]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1368]
	mov rdx, QWORD PTR [rdi+1584]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1376]
	mov rdx, QWORD PTR [rdi+1592]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1384]
	mov rdx, QWORD PTR [rdi+1600]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1392]
	mov rdx, QWORD PTR [rdi+1608]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1400]
	mov rdx, QWORD PTR [rdi+1616]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1408]
	mov rdx, QWORD PTR [rdi+1624]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1416]
	mov rdx, QWORD PTR [rdi+1632]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1424]
	mov rdx, QWORD PTR [rdi+1640]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1432]
	mov rdx, QWORD PTR [rdi+1648]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+1440]
	mov rdx, QWORD PTR [rdi+1656]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+1448]
	mov rdx, QWORD PTR [rdi+1664]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+1456]
	mov rdx, QWORD PTR [rdi+1672]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+1464]
	mov rdx, QWORD PTR [rdi+1680]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+1472]
	mov rdx, QWORD PTR [rdi+1688]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+1480]
	mov rdx, QWORD PTR [rdi+1696]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+1488]
	mov rdx, QWORD PTR [rdi+1704]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+1496]
	mov rdx, QWORD PTR [rdi+1712]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1280], rax
25:
	test rbx, rbx
	jne 23b
	mov esi, 1288
	mov edx, 1072
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov esi, 1432
	mov edx, 1720
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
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
	add rdi, -864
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
	sub rdi, 1360
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1280], rax
	mov rdx, QWORD PTR [rdi+1216]
	or rdx, QWORD PTR [rdi+1224]
	or rdx, QWORD PTR [rdi+1232]
	or rdx, QWORD PTR [rdi+1240]
	or rdx, QWORD PTR [rdi+1248]
	or rdx, QWORD PTR [rdi+1256]
	or rdx, QWORD PTR [rdi+1264]
	or rdx, QWORD PTR [rdi+1272]
	or rdx, QWORD PTR [rdi+1280]
	cmp rdx, 1
	sbb rdx, rdx
	mov rax, QWORD PTR [rdi+1144]
	movabs r8, 36028797018963968
	xor r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1152]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1160]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1168]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1176]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1184]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1192]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1200]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1208]
	mov r8, rax
	and r8, rdx
	xor rax, r8
	mov QWORD PTR [rdi+1208], rax
	call {vg_p521_win_entry}
	mov esi, 1720
	mov edx, 1072
	mov ecx, 1504
	call {vg_p521_mul_mod_p}
	mov esi, 1792
	mov edx, 1144
	mov ecx, 1576
	call {vg_p521_mul_mod_p}
	mov esi, 1864
	mov edx, 1216
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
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
	add rdi, 792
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
	sub rdi, 1936
	add rdi, 1504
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
	add rdi, 432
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
	sub rdi, 2008
	mov esi, 1936
	mov edx, 1936
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	add rdi, 1720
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
	add rdi, 216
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
	sub rdi, 2008
	add rdi, 1936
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
	sub rdi, 1936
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
	add rdi, 792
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
	sub rdi, 2008
	add rdi, 1576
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
	add rdi, -360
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
	sub rdi, 1288
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	add rdi, 1792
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
	add rdi, -576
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
	sub rdi, 1288
	add rdi, 2008
	mov rsi, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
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
	add rdi, 720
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
	sub rdi, 2008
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
	add rdi, 72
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
	sub rdi, 1288
	add rdi, 1504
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
	add rdi, -288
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
	sub rdi, 1360
	call {vg_p521_rcb3_tail}
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+1072], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+1080], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+1088], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+1096], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+1104], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+1112], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+1120], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+1128], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+1136], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+1144], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+1152], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+1160], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+1168], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+1176], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+1184], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+1192], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+1200], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+1208], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+1216], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+1224], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+1232], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+1240], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+1248], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+1256], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+1264], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+1272], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+1280], rax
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
	xor eax, eax
	mov QWORD PTR [rdi+2240], rax
	mov eax, 8388608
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
	call {vg_inv9}
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p}
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p}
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
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	pxor xmm8, xmm8
	pxor xmm9, xmm9
	pxor xmm10, xmm10
	pxor xmm11, xmm11
	pxor xmm12, xmm12
	pxor xmm13, xmm13
	pxor xmm14, xmm14
	pxor xmm15, xmm15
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
	add rsp, 8
	pop rbp
	ret
	.p2align 6
