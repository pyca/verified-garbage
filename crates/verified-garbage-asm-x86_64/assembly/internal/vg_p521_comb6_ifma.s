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
	mov r9d, 2296
	mov esi, 2296
	mov r8d, 1704
	call {vg_p521_select}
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
	xor eax, eax
	mov QWORD PTR [rdi+7648], rax
	mov QWORD PTR [rdi+7656], rax
	mov eax, 1
	mov QWORD PTR [rdi+7664], rax
	mov QWORD PTR [rdi+7672], rax
	xor eax, eax
	mov QWORD PTR [rdi+7680], rax
	mov QWORD PTR [rdi+7688], rax
	mov QWORD PTR [rdi+7696], rax
	mov QWORD PTR [rdi+7704], rax
	mov QWORD PTR [rdi+7712], rax
	mov QWORD PTR [rdi+7720], rax
	mov QWORD PTR [rdi+7728], rax
	mov QWORD PTR [rdi+7736], rax
	mov QWORD PTR [rdi+7744], rax
	mov QWORD PTR [rdi+7752], rax
	mov QWORD PTR [rdi+7760], rax
	mov QWORD PTR [rdi+7768], rax
	mov QWORD PTR [rdi+7776], rax
	mov QWORD PTR [rdi+7784], rax
	mov QWORD PTR [rdi+7792], rax
	mov QWORD PTR [rdi+7800], rax
	mov QWORD PTR [rdi+7808], rax
	mov QWORD PTR [rdi+7816], rax
	mov QWORD PTR [rdi+7824], rax
	mov QWORD PTR [rdi+7832], rax
	mov QWORD PTR [rdi+7840], rax
	mov QWORD PTR [rdi+7848], rax
	mov QWORD PTR [rdi+7856], rax
	mov QWORD PTR [rdi+7864], rax
	mov QWORD PTR [rdi+7872], rax
	mov QWORD PTR [rdi+7880], rax
	mov QWORD PTR [rdi+7888], rax
	mov QWORD PTR [rdi+7896], rax
	mov QWORD PTR [rdi+7904], rax
	mov QWORD PTR [rdi+7912], rax
	mov QWORD PTR [rdi+7920], rax
	mov QWORD PTR [rdi+7928], rax
	mov QWORD PTR [rdi+7936], rax
	mov QWORD PTR [rdi+7944], rax
	mov QWORD PTR [rdi+7952], rax
	mov QWORD PTR [rdi+7960], rax
	mov QWORD PTR [rdi+7968], rax
	mov QWORD PTR [rdi+7976], rax
	mov QWORD PTR [rdi+7984], rax
	mov QWORD PTR [rdi+7992], rax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
27:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+5536], ymm16
	add r11, 32
	sub rcx, 1
	jne 27b
	mov ebx, 1
	call {vg_p521_plane_dbls_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
28:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+5888], ymm16
	add r11, 32
	sub rcx, 1
	jne 28b
	mov ebx, 86
	call {vg_p521_plane_dbls_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
29:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+6240], ymm16
	add r11, 32
	sub rcx, 1
	jne 29b
	mov ebx, 87
	call {vg_p521_plane_dbls_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
210:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+6592], ymm16
	add r11, 32
	sub rcx, 1
	jne 210b
	mov ebx, 87
	call {vg_p521_plane_dbls_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
211:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+6944], ymm16
	add r11, 32
	sub rcx, 1
	jne 211b
	mov ebx, 87
	call {vg_p521_plane_dbls_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
212:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vmovdqu64 YMMWORD PTR [r11+7296], ymm16
	add r11, 32
	sub rcx, 1
	jne 212b
	mov ebx, 87
	call {vg_p521_plane_dbls_ifma}
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
213:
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
	jne 213b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
214:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12224]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11872]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+12576], ymm18
	add r11, 32
	sub rcx, 1
	jne 214b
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
215:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
	vmovdqu64 ymm17, YMMWORD PTR [r11+11872]
	vmovdqa64 ymm18, ymm16
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+13632], ymm18
	add r11, 32
	sub rcx, 1
	jne 215b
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
216:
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
	jne 216b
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
217:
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
	jne 217b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
218:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8352]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15744]
	vpaddq ymm18, ymm16, ymm17
	vmovdqu64 YMMWORD PTR [r11+9056], ymm18
	add r11, 32
	sub rcx, 1
	jne 218b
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
219:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
	vmovdqu64 ymm17, YMMWORD PTR [r11+15744]
	vmovdqa64 ymm18, ymm16
	vpsllq ymm30, ymm17, 2
	vpaddq ymm18, ymm18, ymm30
	vmovdqu64 YMMWORD PTR [r11+7648], ymm18
	add r11, 32
	sub rcx, 1
	jne 219b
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
220:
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
	jne 220b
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
221:
	vmovdqu64 ymm16, YMMWORD PTR [r11+10112]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+10816], ymm17
	add r11, 32
	sub rcx, 1
	jne 221b
	lea r8, QWORD PTR [rdi+10112]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+5536]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
222:
	vmovdqu64 ymm16, YMMWORD PTR [r11+5536]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+6240], ymm17
	add r11, 32
	sub rcx, 1
	jne 222b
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
223:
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
	jne 223b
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
224:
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
	jne 224b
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
225:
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
	jne 225b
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
226:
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
	jne 226b
	mov eax, 5
	kmovw k6, eax
	mov eax, 10
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
227:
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
	jne 227b
	mov eax, 3
	kmovw k6, eax
	mov eax, 12
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
228:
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
	jne 228b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
229:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15040]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+15744], ymm17
	add r11, 32
	sub rcx, 1
	jne 229b
	lea r8, QWORD PTR [rdi+15040]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
230:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+9056], ymm17
	add r11, 32
	sub rcx, 1
	jne 230b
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
231:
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
	jne 231b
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
232:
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
	jne 232b
	lea r8, QWORD PTR [rdi+14336]
	lea r9, QWORD PTR [rdi+14688]
	lea rdx, QWORD PTR [rdi+14336]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
233:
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
	jne 233b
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
234:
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
	jne 234b
	lea r8, QWORD PTR [rdi+9056]
	lea r9, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+9056]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
235:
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
	jne 235b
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
236:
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
	jne 236b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
237:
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
	jne 237b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
238:
	vmovdqu64 ymm16, YMMWORD PTR [r11+12928]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+8000], ymm17
	add r11, 32
	sub rcx, 1
	jne 238b
	lea r8, QWORD PTR [rdi+12928]
	lea r9, QWORD PTR [rdi+8000]
	lea rdx, QWORD PTR [rdi+15744]
	call {vg_p521_mul_ca_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
239:
	vmovdqu64 ymm16, YMMWORD PTR [r11+15744]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+6592], ymm17
	add r11, 32
	sub rcx, 1
	jne 239b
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
240:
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
	jne 240b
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
241:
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
	jne 241b
	lea r8, QWORD PTR [rdi+5888]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
242:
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
	jne 242b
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
243:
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
	jne 243b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
244:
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
	jne 244b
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
245:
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
	jne 245b
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
246:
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
	jne 246b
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
247:
	vmovdqu64 ymm16, YMMWORD PTR [r11+4032]
	vpermq ymm17, ymm16, 177
	vmovdqu64 YMMWORD PTR [r11+5888], ymm17
	add r11, 32
	sub rcx, 1
	jne 247b
	lea r8, QWORD PTR [rdi+4032]
	lea r9, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
248:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9760]
	vpermq ymm17, ymm16, 78
	vmovdqu64 YMMWORD PTR [r11+6944], ymm17
	add r11, 32
	sub rcx, 1
	jne 248b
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
249:
	vmovdqu64 ymm16, YMMWORD PTR [r11+3680]
	vpermq ymm17, ymm16, 255
	vmovdqu64 YMMWORD PTR [r11+8352], ymm17
	add r11, 32
	sub rcx, 1
	jne 249b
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
250:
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
	jne 250b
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
251:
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
	jne 251b
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+14688]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
252:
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
	jne 252b
	lea r8, QWORD PTR [rdi+13984]
	lea rdx, QWORD PTR [rdi+13984]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+14336]
	lea rdx, QWORD PTR [rdi+14336]
	call {vg_p521_carry_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
253:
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
	jne 253b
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
254:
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
	jne 254b
	lea r8, QWORD PTR [rdi+8704]
	lea r9, QWORD PTR [rdi+12224]
	lea rdx, QWORD PTR [rdi+8704]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
255:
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
	jne 255b
	lea r8, QWORD PTR [rdi+6240]
	lea rdx, QWORD PTR [rdi+6240]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+15392]
	lea rdx, QWORD PTR [rdi+15392]
	call {vg_p521_carry_ifma}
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
	vpermq ymm30, ymm17, 85
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+9760], ymm19
	add r11, 32
	sub rcx, 1
	jne 256b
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
257:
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
	jne 257b
	lea r8, QWORD PTR [rdi+9760]
	lea r9, QWORD PTR [rdi+10464]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
258:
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
	jne 258b
	lea r8, QWORD PTR [rdi+5888]
	lea rdx, QWORD PTR [rdi+5888]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+5536]
	lea rdx, QWORD PTR [rdi+5536]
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
	vpermq ymm30, ymm17, 85
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+4032], ymm19
	add r11, 32
	sub rcx, 1
	jne 259b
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
260:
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
	jne 260b
	lea r8, QWORD PTR [rdi+13280]
	lea r9, QWORD PTR [rdi+6592]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
261:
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
	jne 261b
	lea r8, QWORD PTR [rdi+10112]
	lea rdx, QWORD PTR [rdi+10112]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+14688]
	lea rdx, QWORD PTR [rdi+14688]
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
	vpermq ymm30, ymm17, 170
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+7296], ymm19
	add r11, 32
	sub rcx, 1
	jne 262b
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
263:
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
	jne 263b
	lea r8, QWORD PTR [rdi+7296]
	lea r9, QWORD PTR [rdi+12224]
	lea rdx, QWORD PTR [rdi+7296]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
264:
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
	jne 264b
	lea r8, QWORD PTR [rdi+12576]
	lea rdx, QWORD PTR [rdi+12576]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+8704]
	lea rdx, QWORD PTR [rdi+8704]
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
	vpermq ymm30, ymm17, 170
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+6944], ymm19
	add r11, 32
	sub rcx, 1
	jne 265b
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
266:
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
	jne 266b
	lea r8, QWORD PTR [rdi+15744]
	lea r9, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+15744]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
267:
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
	jne 267b
	lea r8, QWORD PTR [rdi+9760]
	lea rdx, QWORD PTR [rdi+9760]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+7648]
	lea rdx, QWORD PTR [rdi+7648]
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
	vpermq ymm30, ymm17, 255
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+6592], ymm19
	add r11, 32
	sub rcx, 1
	jne 268b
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
269:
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
	jne 269b
	lea r8, QWORD PTR [rdi+6592]
	lea r9, QWORD PTR [rdi+12224]
	lea rdx, QWORD PTR [rdi+6592]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
270:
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
	jne 270b
	lea r8, QWORD PTR [rdi+12928]
	lea rdx, QWORD PTR [rdi+12928]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+7296]
	lea rdx, QWORD PTR [rdi+7296]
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
	vpermq ymm30, ymm17, 255
	vpsubq ymm19, ymm19, ymm30
	vmovdqu64 YMMWORD PTR [r11+6944], ymm19
	add r11, 32
	sub rcx, 1
	jne 271b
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
	jne 272b
	lea r8, QWORD PTR [rdi+8000]
	lea r9, QWORD PTR [rdi+15744]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_cb_ifma}
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
273:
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
	jne 273b
	lea r8, QWORD PTR [rdi+4032]
	lea rdx, QWORD PTR [rdi+4032]
	call {vg_p521_carry_ifma}
	lea r8, QWORD PTR [rdi+13280]
	lea rdx, QWORD PTR [rdi+13280]
	call {vg_p521_carry_ifma}
	mov eax, 85
	kmovw k6, eax
	mov eax, 170
	kmovw k7, eax
	mov ebx, 84
	call {vg_p521_comb_look8_ifma}
	xor eax, eax
	mov QWORD PTR [rdi+6616], rax
	mov QWORD PTR [rdi+6680], rax
	mov QWORD PTR [rdi+6744], rax
	mov QWORD PTR [rdi+6808], rax
	mov QWORD PTR [rdi+6872], rax
	mov QWORD PTR [rdi+6936], rax
	mov QWORD PTR [rdi+7000], rax
	mov QWORD PTR [rdi+7064], rax
	mov QWORD PTR [rdi+7128], rax
	mov QWORD PTR [rdi+7192], rax
	mov QWORD PTR [rdi+7256], rax
	vmovdqu xmm0, XMMWORD PTR [rdi+11968]
	vmovdqu XMMWORD PTR [rdi+4736], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11616]
	vmovdqu XMMWORD PTR [rdi+4928], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+10704]
	vmovdqu XMMWORD PTR [rdi+5120], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+12064]
	vmovdqu XMMWORD PTR [rdi+4752], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11712]
	vmovdqu XMMWORD PTR [rdi+4944], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+10896]
	vmovdqu XMMWORD PTR [rdi+5136], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+12160]
	vmovdqu XMMWORD PTR [rdi+4768], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11808]
	vmovdqu XMMWORD PTR [rdi+4960], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11088]
	vmovdqu XMMWORD PTR [rdi+5152], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11904]
	vmovdqu XMMWORD PTR [rdi+4784], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11552]
	vmovdqu XMMWORD PTR [rdi+4976], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+10576]
	vmovdqu XMMWORD PTR [rdi+5168], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+12000]
	vmovdqu XMMWORD PTR [rdi+4800], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11648]
	vmovdqu XMMWORD PTR [rdi+4992], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+10768]
	vmovdqu XMMWORD PTR [rdi+5184], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+12096]
	vmovdqu XMMWORD PTR [rdi+4816], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11744]
	vmovdqu XMMWORD PTR [rdi+5008], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+10960]
	vmovdqu XMMWORD PTR [rdi+5200], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+12192]
	vmovdqu XMMWORD PTR [rdi+4832], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11840]
	vmovdqu XMMWORD PTR [rdi+5024], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11152]
	vmovdqu XMMWORD PTR [rdi+5216], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11936]
	vmovdqu XMMWORD PTR [rdi+4848], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11584]
	vmovdqu XMMWORD PTR [rdi+5040], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+10640]
	vmovdqu XMMWORD PTR [rdi+5232], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+12032]
	vmovdqu XMMWORD PTR [rdi+4864], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11680]
	vmovdqu XMMWORD PTR [rdi+5056], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+10832]
	vmovdqu XMMWORD PTR [rdi+5248], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+12128]
	vmovdqu XMMWORD PTR [rdi+4880], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11776]
	vmovdqu XMMWORD PTR [rdi+5072], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11024]
	vmovdqu XMMWORD PTR [rdi+5264], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11872]
	vmovdqu XMMWORD PTR [rdi+4896], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+11520]
	vmovdqu XMMWORD PTR [rdi+5088], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+10512]
	vmovdqu XMMWORD PTR [rdi+5280], xmm0
	vmovdqu64 zmm12, ZMMWORD PTR [rdi+5184]
	vmovdqu64 zmm13, ZMMWORD PTR [rdi+5120]
	vmovdqu64 zmm14, ZMMWORD PTR [rdi+4800]
	vmovdqu64 zmm15, ZMMWORD PTR [rdi+4864]
	vmovdqu64 zmm16, ZMMWORD PTR [rdi+4992]
	vmovdqu64 zmm17, ZMMWORD PTR [rdi+5248]
	vmovdqu64 zmm18, ZMMWORD PTR [rdi+5056]
	vmovdqu64 zmm19, ZMMWORD PTR [rdi+4736]
	vmovdqu64 zmm20, ZMMWORD PTR [rdi+4928]
	vmovdqu64 zmm4, ZMMWORD PTR [r10+2624]
	vmovdqu64 zmm3, ZMMWORD PTR [r10+2624]
	vmovdqu64 zmm7, ZMMWORD PTR [r10+2624]
	vmovdqu64 zmm5, ZMMWORD PTR [r10+2688]
	vmovdqu64 zmm6, ZMMWORD PTR [r10+2624]
	vpermq zmm21, zmm12, 177
	vpermq zmm22, zmm15, 160
	vpermq zmm23, zmm17, 177
	vpermq zmm24, zmm19, 160
	vpaddq zmm25, zmm21, ZMMWORD PTR [r10+2496]
	vpermq zmm26, zmm14, 160
	vpermq zmm27, zmm13, 177
	vmovdqu64 zmm8, ZMMWORD PTR [r10+3072]
	vpaddq zmm28, zmm23, ZMMWORD PTR [r10+2560]
	vpermq zmm10, zmm16, 160
	vpblendmq zmm2 {k7}, zmm28, zmm22
	vpermq zmm9, zmm20, 160
	vpblendmq zmm1 {k7}, zmm25, zmm26
	vpaddq zmm29, zmm27, ZMMWORD PTR [r10+2432]
	vpermq zmm11, zmm18, 160
	vpblendmq zmm0 {k7}, zmm29, zmm24
	lea r11, QWORD PTR [rdi+10512]
	mov r8d, 3
	call {vg_p521_comb_cols_ifma}
274:
	sub rbx, 7
	call {vg_p521_comb_look8_ifma}
	lea r11, QWORD PTR [rdi+10544]
	mov r8d, 7
	call {vg_p521_comb_cols_ifma}
	test rbx, rbx
	jne 274b
	vmovdqu64 ZMMWORD PTR [rdi+4736], zmm0
	vmovdqu64 ZMMWORD PTR [rdi+4800], zmm1
	vmovdqu64 ZMMWORD PTR [rdi+4864], zmm2
	vmovdqu64 ZMMWORD PTR [rdi+4928], zmm3
	vmovdqu64 ZMMWORD PTR [rdi+4992], zmm4
	vmovdqu64 ZMMWORD PTR [rdi+5056], zmm5
	vmovdqu64 ZMMWORD PTR [rdi+5120], zmm6
	vmovdqu64 ZMMWORD PTR [rdi+5184], zmm7
	vmovdqu64 ZMMWORD PTR [rdi+5248], zmm8
	vmovdqu64 ZMMWORD PTR [rdi+5312], zmm9
	vmovdqu64 ZMMWORD PTR [rdi+5376], zmm10
	vmovdqu64 ZMMWORD PTR [rdi+5440], zmm11
	vmovdqu xmm0, XMMWORD PTR [rdi+4736]
	vmovdqu XMMWORD PTR [rdi+9504], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4928]
	vmovdqu XMMWORD PTR [rdi+9520], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5120]
	vmovdqu XMMWORD PTR [rdi+8096], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5312]
	vmovdqu XMMWORD PTR [rdi+8112], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+6784]
	vmovdqu XMMWORD PTR [rdi+15136], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4752]
	vmovdqu XMMWORD PTR [rdi+9600], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4944]
	vmovdqu XMMWORD PTR [rdi+9616], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5136]
	vmovdqu XMMWORD PTR [rdi+8192], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5328]
	vmovdqu XMMWORD PTR [rdi+8208], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+6976]
	vmovdqu XMMWORD PTR [rdi+15232], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4768]
	vmovdqu XMMWORD PTR [rdi+9696], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4960]
	vmovdqu XMMWORD PTR [rdi+9712], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5152]
	vmovdqu XMMWORD PTR [rdi+8288], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5344]
	vmovdqu XMMWORD PTR [rdi+8304], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+7168]
	vmovdqu XMMWORD PTR [rdi+15328], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4784]
	vmovdqu XMMWORD PTR [rdi+9440], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4976]
	vmovdqu XMMWORD PTR [rdi+9456], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5168]
	vmovdqu XMMWORD PTR [rdi+8032], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5360]
	vmovdqu XMMWORD PTR [rdi+8048], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+6656]
	vmovdqu XMMWORD PTR [rdi+15072], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4800]
	vmovdqu XMMWORD PTR [rdi+9536], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4992]
	vmovdqu XMMWORD PTR [rdi+9552], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5184]
	vmovdqu XMMWORD PTR [rdi+8128], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5376]
	vmovdqu XMMWORD PTR [rdi+8144], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+6848]
	vmovdqu XMMWORD PTR [rdi+15168], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4816]
	vmovdqu XMMWORD PTR [rdi+9632], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5008]
	vmovdqu XMMWORD PTR [rdi+9648], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5200]
	vmovdqu XMMWORD PTR [rdi+8224], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5392]
	vmovdqu XMMWORD PTR [rdi+8240], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+7040]
	vmovdqu XMMWORD PTR [rdi+15264], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4832]
	vmovdqu XMMWORD PTR [rdi+9728], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5024]
	vmovdqu XMMWORD PTR [rdi+9744], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5216]
	vmovdqu XMMWORD PTR [rdi+8320], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5408]
	vmovdqu XMMWORD PTR [rdi+8336], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+7232]
	vmovdqu XMMWORD PTR [rdi+15360], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4848]
	vmovdqu XMMWORD PTR [rdi+9472], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5040]
	vmovdqu XMMWORD PTR [rdi+9488], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5232]
	vmovdqu XMMWORD PTR [rdi+8064], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5424]
	vmovdqu XMMWORD PTR [rdi+8080], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+6720]
	vmovdqu XMMWORD PTR [rdi+15104], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4864]
	vmovdqu XMMWORD PTR [rdi+9568], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5056]
	vmovdqu XMMWORD PTR [rdi+9584], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5248]
	vmovdqu XMMWORD PTR [rdi+8160], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5440]
	vmovdqu XMMWORD PTR [rdi+8176], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+6912]
	vmovdqu XMMWORD PTR [rdi+15200], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4880]
	vmovdqu XMMWORD PTR [rdi+9664], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5072]
	vmovdqu XMMWORD PTR [rdi+9680], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5264]
	vmovdqu XMMWORD PTR [rdi+8256], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5456]
	vmovdqu XMMWORD PTR [rdi+8272], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+7104]
	vmovdqu XMMWORD PTR [rdi+15296], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+4896]
	vmovdqu XMMWORD PTR [rdi+9408], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5088]
	vmovdqu XMMWORD PTR [rdi+9424], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5280]
	vmovdqu XMMWORD PTR [rdi+8000], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+5472]
	vmovdqu XMMWORD PTR [rdi+8016], xmm0
	vmovdqu xmm0, XMMWORD PTR [rdi+6592]
	vmovdqu XMMWORD PTR [rdi+15040], xmm0
	mov eax, 6
	kmovw k6, eax
	mov eax, 7
	kmovw k7, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
275:
	vmovdqu64 ymm16, YMMWORD PTR [r11+9408]
	vmovdqu64 ymm17, YMMWORD PTR [r11+8000]
	vmovdqu64 ymm18, YMMWORD PTR [r11+15040]
	vpxorq ymm19, ymm19, ymm19
	vpaddq ymm19 {k2}, ymm19, ymm18
	vpermq ymm30, ymm16, 244
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpaddq ymm19 {k5}, ymm19, QWORD PTR [r11+8008]{1to4}
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k7}, ymm20, QWORD PTR [r11+9424]{1to4}
	vpaddq ymm20 {k5}, ymm20, ymm17
	vmovdqu64 YMMWORD PTR [r11+15744], ymm19
	vmovdqu64 YMMWORD PTR [r11+10816], ymm20
	add r11, 32
	sub rcx, 1
	jne 275b
	lea r8, QWORD PTR [rdi+15744]
	lea r9, QWORD PTR [rdi+10816]
	lea rdx, QWORD PTR [rdi+8000]
	call {vg_p521_mul_ca_cb_ifma}
	mov eax, 7
	kmovw k6, eax
	lea r11, QWORD PTR [rdi]
	mov ecx, 11
276:
	vmovdqu64 ymm16, YMMWORD PTR [r11+8000]
	vmovdqu64 ymm17, YMMWORD PTR [r11+3680]
	vmovdqu64 ymm18, YMMWORD PTR [r11+8352]
	vpxorq ymm19, ymm19, ymm19
	vpermq ymm30, ymm16, 237
	vpaddq ymm19 {k6}, ymm19, ymm30
	vpermq ymm30, ymm17, 224
	vpsllq ymm30, ymm30, 1
	vpaddq ymm19 {k3}, ymm19, ymm30
	vpsubq ymm19 {k3}, ymm19, QWORD PTR [r11+8000]{1to4}
	vpxorq ymm20, ymm20, ymm20
	vpaddq ymm20 {k2}, ymm20, ymm18
	vpaddq ymm20 {k3}, ymm20, QWORD PTR [r11+9432]{1to4}
	vpaddq ymm20 {k4}, ymm20, QWORD PTR [r11+9056]{1to4}
	vmovdqu64 YMMWORD PTR [r11+10816], ymm19
	vmovdqu64 YMMWORD PTR [r11+11872], ymm20
	add r11, 32
	sub rcx, 1
	jne 276b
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
	mov eax, 1072
	mov ecx, 1992
	mov edx, 1072
	call {vg_p521_add_mod_p}
	mov eax, 1144
	mov ecx, 2064
	mov edx, 1144
	call {vg_p521_add_mod_p}
	mov eax, 1216
	mov ecx, 1288
	mov edx, 1216
	call {vg_p521_add_mod_p}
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
	mov eax, 280
	mov ecx, 1144
	mov edx, 2224
	call {vg_p521_sub_mod_p}
	movzx ecx, BYTE PTR [rdi+3304]
	sub rcx, 1
	mov r9d, 1144
	mov esi, 1144
	mov r8d, 2224
	call {vg_p521_select}
	ret
	.p2align 6
