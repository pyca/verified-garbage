// The functions of `src/ecdh_p521.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ecdh_p521_ifma:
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
	call {vg_p521_bits_p}
	call {vg_p521_bits_n}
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
	mov rax, -1
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	xor eax, eax
	mov QWORD PTR [rdi+2584], rax
	mov QWORD PTR [rdi+2592], rax
	mov QWORD PTR [rdi+2600], rax
	mov rax, -1
	mov QWORD PTR [rdi+2608], rax
	mov QWORD PTR [rdi+2616], rax
	xor eax, eax
	mov QWORD PTR [rdi+2624], rax
	mov rax, -1
	mov QWORD PTR [rdi+2632], rax
	xor eax, eax
	mov QWORD PTR [rdi+2640], rax
	mov QWORD PTR [rdi+2648], rax
	mov QWORD PTR [rdi+2656], rax
	mov rax, -1
	mov QWORD PTR [rdi+2664], rax
	xor eax, eax
	mov QWORD PTR [rdi+2672], rax
	mov QWORD PTR [rdi+2680], rax
	mov QWORD PTR [rdi+2688], rax
	mov QWORD PTR [rdi+2696], rax
	mov QWORD PTR [rdi+2704], rax
	mov r12, rsi
	mov esi, 1704
	mov edx, 2800
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1776
	mov edx, 3160
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	call {vg_p521_limbs_ifma}
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpermq ymm23, ymm0, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm0, 85
	vmovdqa64 ymm11, ymm25
	vpternlogq ymm11, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm0, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpermq ymm23, ymm1, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm1, 85
	vmovdqa64 ymm12, ymm25
	vpternlogq ymm12, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm1, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpermq ymm23, ymm2, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm2, 85
	vmovdqa64 ymm13, ymm25
	vpternlogq ymm13, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm2, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpermq ymm23, ymm3, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm3, 85
	vmovdqa64 ymm14, ymm25
	vpternlogq ymm14, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm3, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpermq ymm23, ymm4, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm4, 85
	vmovdqa64 ymm15, ymm25
	vpternlogq ymm15, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm4, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpermq ymm23, ymm5, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm5, 85
	vmovdqa64 ymm16, ymm25
	vpternlogq ymm16, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm5, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpermq ymm23, ymm6, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm6, 85
	vmovdqa64 ymm17, ymm25
	vpternlogq ymm17, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm6, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpermq ymm23, ymm7, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm7, 85
	vmovdqa64 ymm18, ymm25
	vpternlogq ymm18, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm7, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpermq ymm23, ymm8, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm8, 85
	vmovdqa64 ymm19, ymm25
	vpternlogq ymm19, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm8, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpermq ymm23, ymm9, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm9, 85
	vmovdqa64 ymm20, ymm25
	vpternlogq ymm20, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm9, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm23
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpermq ymm23, ymm10, 0
	vpermq ymm24, ymm22, 255
	vpsubq ymm23, ymm23, ymm24
	vpaddq ymm24, ymm23, ymm23
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm10, 85
	vmovdqa64 ymm21, ymm25
	vpternlogq ymm21, ymm23, ymm30, 216
	vpternlogq ymm25, ymm22, ymm29, 216
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqa64 ymm10, ymm25
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm23
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm31, YMMWORD PTR [r10+208]
	vpermq ymm22, ymm0, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm0, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm0, 85
	vmovdqa64 ymm11, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4384]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm0, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm11, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm26
	vpermq ymm22, ymm1, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm1, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm1, 85
	vmovdqa64 ymm12, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4416]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm1, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm12, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm26
	vpermq ymm22, ymm2, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm2, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm2, 85
	vmovdqa64 ymm13, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4448]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm2, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm13, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm26
	vpermq ymm22, ymm3, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm3, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm3, 85
	vmovdqa64 ymm14, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4480]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm3, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm14, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm26
	vpermq ymm22, ymm4, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm4, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm4, 85
	vmovdqa64 ymm15, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4512]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm4, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm15, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm26
	vpermq ymm22, ymm5, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm5, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm5, 85
	vmovdqa64 ymm16, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4544]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm5, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm16, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm26
	vpermq ymm22, ymm6, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm6, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm6, 85
	vmovdqa64 ymm17, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4576]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm6, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm17, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm26
	vpermq ymm22, ymm7, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm7, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm7, 85
	vmovdqa64 ymm18, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4608]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm7, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm18, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm26
	vpermq ymm22, ymm8, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm8, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm8, 85
	vmovdqa64 ymm19, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4640]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm8, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm19, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm26
	vpermq ymm22, ymm9, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm9, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm9, 85
	vmovdqa64 ymm20, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4672]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm9, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm20, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm26
	vpermq ymm22, ymm10, 0
	vpsllq ymm23, ymm22, 2
	vpermq ymm24, ymm10, 170
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm24, ymm24, ymm23
	vpsubq ymm25, ymm24, ymm23
	vpermq ymm26, ymm10, 85
	vmovdqa64 ymm21, ymm25
	vmovdqu64 ymm27, YMMWORD PTR [rdi+4704]
	vpternlogq ymm25, ymm27, ymm29, 216
	vmovdqa64 ymm10, ymm25
	vpsllq ymm26, ymm26, 3
	vpternlogq ymm26, ymm24, ymm30, 216
	vpternlogq ymm26, ymm21, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm26
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+144]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm31, YMMWORD PTR [r10+160]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm23, ymm0, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm11, ymm11, ymm11
	vpsubq ymm25, ymm11, ymm25
	vpsubq ymm11, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3328]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm0, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm11, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm22
	vmovdqa64 ymm0, ymm22
	vpternlogq ymm11, ymm23, ymm31, 216
	vpternlogq ymm11, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm23, ymm1, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm12, ymm12, ymm12
	vpsubq ymm25, ymm12, ymm25
	vpsubq ymm12, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3360]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm1, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm12, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm22
	vmovdqa64 ymm1, ymm22
	vpternlogq ymm12, ymm23, ymm31, 216
	vpternlogq ymm12, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm23, ymm2, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm13, ymm13, ymm13
	vpsubq ymm25, ymm13, ymm25
	vpsubq ymm13, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3392]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm2, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm13, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm22
	vmovdqa64 ymm2, ymm22
	vpternlogq ymm13, ymm23, ymm31, 216
	vpternlogq ymm13, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm23, ymm3, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm14, ymm14, ymm14
	vpsubq ymm25, ymm14, ymm25
	vpsubq ymm14, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3424]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm3, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm14, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm22
	vmovdqa64 ymm3, ymm22
	vpternlogq ymm14, ymm23, ymm31, 216
	vpternlogq ymm14, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm23, ymm4, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm15, ymm15, ymm15
	vpsubq ymm25, ymm15, ymm25
	vpsubq ymm15, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3456]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm4, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm15, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm22
	vmovdqa64 ymm4, ymm22
	vpternlogq ymm15, ymm23, ymm31, 216
	vpternlogq ymm15, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm23, ymm5, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm16, ymm16, ymm16
	vpsubq ymm25, ymm16, ymm25
	vpsubq ymm16, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3488]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm5, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm16, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm22
	vmovdqa64 ymm5, ymm22
	vpternlogq ymm16, ymm23, ymm31, 216
	vpternlogq ymm16, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm23, ymm6, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm25, ymm17, ymm25
	vpsubq ymm17, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3520]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm6, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm17, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm22
	vmovdqa64 ymm6, ymm22
	vpternlogq ymm17, ymm23, ymm31, 216
	vpternlogq ymm17, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm23, ymm7, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm18, ymm18, ymm18
	vpsubq ymm25, ymm18, ymm25
	vpsubq ymm18, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3552]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm7, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm18, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm22
	vmovdqa64 ymm7, ymm22
	vpternlogq ymm18, ymm23, ymm31, 216
	vpternlogq ymm18, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm23, ymm8, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm19, ymm19, ymm19
	vpsubq ymm25, ymm19, ymm25
	vpsubq ymm19, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3584]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm8, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm19, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm22
	vmovdqa64 ymm8, ymm22
	vpternlogq ymm19, ymm23, ymm31, 216
	vpternlogq ymm19, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm23, ymm9, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm20, ymm20, ymm20
	vpsubq ymm25, ymm20, ymm25
	vpsubq ymm20, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3616]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm9, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm20, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm22
	vmovdqa64 ymm9, ymm22
	vpternlogq ymm20, ymm23, ymm31, 216
	vpternlogq ymm20, ymm24, ymm28, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm23, ymm10, 0
	vpermq ymm24, ymm22, 0
	vpaddq ymm25, ymm23, ymm24
	vpxorq ymm21, ymm21, ymm21
	vpsubq ymm25, ymm21, ymm25
	vpsubq ymm21, ymm25, ymm24
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm25
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3648]
	vpermq ymm26, ymm26, 85
	vpaddq ymm26, ymm26, ymm26
	vpermq ymm23, ymm10, 85
	vpermq ymm24, ymm22, 170
	vpternlogq ymm22, ymm21, ymm29, 216
	vpternlogq ymm22, ymm26, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm22
	vmovdqa64 ymm10, ymm22
	vpternlogq ymm21, ymm23, ymm31, 216
	vpternlogq ymm21, ymm24, ymm28, 216
	xor ebx, ebx
21:
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vpermq ymm22, ymm0, 85
	vpermq ymm23, ymm0, 170
	vpermq ymm24, ymm0, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm11, ymm22, ymm24
	vpternlogq ymm0, ymm11, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm0, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4032]
	vpternlogq ymm0, ymm26, ymm29, 216
	vpternlogq ymm0, ymm11, ymm30, 216
	vpternlogq ymm11, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm25
	vpermq ymm22, ymm1, 85
	vpermq ymm23, ymm1, 170
	vpermq ymm24, ymm1, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm12, ymm22, ymm24
	vpternlogq ymm1, ymm12, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm1, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4064]
	vpternlogq ymm1, ymm26, ymm29, 216
	vpternlogq ymm1, ymm12, ymm30, 216
	vpternlogq ymm12, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm25
	vpermq ymm22, ymm2, 85
	vpermq ymm23, ymm2, 170
	vpermq ymm24, ymm2, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm13, ymm22, ymm24
	vpternlogq ymm2, ymm13, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm2, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4096]
	vpternlogq ymm2, ymm26, ymm29, 216
	vpternlogq ymm2, ymm13, ymm30, 216
	vpternlogq ymm13, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm25
	vpermq ymm22, ymm3, 85
	vpermq ymm23, ymm3, 170
	vpermq ymm24, ymm3, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm14, ymm22, ymm24
	vpternlogq ymm3, ymm14, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm3, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4128]
	vpternlogq ymm3, ymm26, ymm29, 216
	vpternlogq ymm3, ymm14, ymm30, 216
	vpternlogq ymm14, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm25
	vpermq ymm22, ymm4, 85
	vpermq ymm23, ymm4, 170
	vpermq ymm24, ymm4, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm15, ymm22, ymm24
	vpternlogq ymm4, ymm15, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm4, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4160]
	vpternlogq ymm4, ymm26, ymm29, 216
	vpternlogq ymm4, ymm15, ymm30, 216
	vpternlogq ymm15, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm25
	vpermq ymm22, ymm5, 85
	vpermq ymm23, ymm5, 170
	vpermq ymm24, ymm5, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm16, ymm22, ymm24
	vpternlogq ymm5, ymm16, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm5, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4192]
	vpternlogq ymm5, ymm26, ymm29, 216
	vpternlogq ymm5, ymm16, ymm30, 216
	vpternlogq ymm16, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm25
	vpermq ymm22, ymm6, 85
	vpermq ymm23, ymm6, 170
	vpermq ymm24, ymm6, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm17, ymm22, ymm24
	vpternlogq ymm6, ymm17, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm6, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4224]
	vpternlogq ymm6, ymm26, ymm29, 216
	vpternlogq ymm6, ymm17, ymm30, 216
	vpternlogq ymm17, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm25
	vpermq ymm22, ymm7, 85
	vpermq ymm23, ymm7, 170
	vpermq ymm24, ymm7, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm18, ymm22, ymm24
	vpternlogq ymm7, ymm18, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm7, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4256]
	vpternlogq ymm7, ymm26, ymm29, 216
	vpternlogq ymm7, ymm18, ymm30, 216
	vpternlogq ymm18, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm25
	vpermq ymm22, ymm8, 85
	vpermq ymm23, ymm8, 170
	vpermq ymm24, ymm8, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm19, ymm22, ymm24
	vpternlogq ymm8, ymm19, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm8, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4288]
	vpternlogq ymm8, ymm26, ymm29, 216
	vpternlogq ymm8, ymm19, ymm30, 216
	vpternlogq ymm19, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm25
	vpermq ymm22, ymm9, 85
	vpermq ymm23, ymm9, 170
	vpermq ymm24, ymm9, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm20, ymm22, ymm24
	vpternlogq ymm9, ymm20, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm9, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4320]
	vpternlogq ymm9, ymm26, ymm29, 216
	vpternlogq ymm9, ymm20, ymm30, 216
	vpternlogq ymm20, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm25
	vpermq ymm22, ymm10, 85
	vpermq ymm23, ymm10, 170
	vpermq ymm24, ymm10, 0
	vpsubq ymm24, ymm24, ymm22
	vpsubq ymm24, ymm24, ymm22
	vpaddq ymm24, ymm24, ymm23
	vpsubq ymm21, ymm22, ymm24
	vpternlogq ymm10, ymm21, ymm30, 216
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm10, ymm25, 0
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4352]
	vpternlogq ymm10, ymm26, ymm29, 216
	vpternlogq ymm10, ymm21, ymm30, 216
	vpternlogq ymm21, ymm23, ymm29, 216
	vpternlogq ymm25, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm25
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+144]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vpermq ymm22, ymm0, 0
	vpermq ymm23, ymm0, 85
	vpermq ymm11, ymm0, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4384]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm25
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vpternlogq ymm0, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm25, ymm0, 170
	vpternlogq ymm11, ymm24, ymm29, 216
	vpternlogq ymm11, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm22
	vpermq ymm22, ymm1, 0
	vpermq ymm23, ymm1, 85
	vpermq ymm12, ymm1, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4416]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm25
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vpternlogq ymm1, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm25, ymm1, 170
	vpternlogq ymm12, ymm24, ymm29, 216
	vpternlogq ymm12, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm22
	vpermq ymm22, ymm2, 0
	vpermq ymm23, ymm2, 85
	vpermq ymm13, ymm2, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4448]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm25
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vpternlogq ymm2, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm25, ymm2, 170
	vpternlogq ymm13, ymm24, ymm29, 216
	vpternlogq ymm13, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm22
	vpermq ymm22, ymm3, 0
	vpermq ymm23, ymm3, 85
	vpermq ymm14, ymm3, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4480]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm25
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vpternlogq ymm3, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm25, ymm3, 170
	vpternlogq ymm14, ymm24, ymm29, 216
	vpternlogq ymm14, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm22
	vpermq ymm22, ymm4, 0
	vpermq ymm23, ymm4, 85
	vpermq ymm15, ymm4, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4512]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm25
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vpternlogq ymm4, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm25, ymm4, 170
	vpternlogq ymm15, ymm24, ymm29, 216
	vpternlogq ymm15, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm22
	vpermq ymm22, ymm5, 0
	vpermq ymm23, ymm5, 85
	vpermq ymm16, ymm5, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4544]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm25
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vpternlogq ymm5, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm25, ymm5, 170
	vpternlogq ymm16, ymm24, ymm29, 216
	vpternlogq ymm16, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm22
	vpermq ymm22, ymm6, 0
	vpermq ymm23, ymm6, 85
	vpermq ymm17, ymm6, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4576]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm25
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vpternlogq ymm6, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm25, ymm6, 170
	vpternlogq ymm17, ymm24, ymm29, 216
	vpternlogq ymm17, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm22
	vpermq ymm22, ymm7, 0
	vpermq ymm23, ymm7, 85
	vpermq ymm18, ymm7, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4608]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm25
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vpternlogq ymm7, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm25, ymm7, 170
	vpternlogq ymm18, ymm24, ymm29, 216
	vpternlogq ymm18, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm22
	vpermq ymm22, ymm8, 0
	vpermq ymm23, ymm8, 85
	vpermq ymm19, ymm8, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4640]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm25
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vpternlogq ymm8, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm25, ymm8, 170
	vpternlogq ymm19, ymm24, ymm29, 216
	vpternlogq ymm19, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm22
	vpermq ymm22, ymm9, 0
	vpermq ymm23, ymm9, 85
	vpermq ymm20, ymm9, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4672]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm25
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vpternlogq ymm9, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm25, ymm9, 170
	vpternlogq ymm20, ymm24, ymm29, 216
	vpternlogq ymm20, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm22
	vpermq ymm22, ymm10, 0
	vpermq ymm23, ymm10, 85
	vpermq ymm21, ymm10, 170
	vpsubq ymm23, ymm23, ymm22
	vpsubq ymm24, ymm22, ymm23
	vmovdqu64 ymm25, YMMWORD PTR [rdi+4704]
	vpternlogq ymm25, ymm23, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm25
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vpternlogq ymm10, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm25, ymm10, 170
	vpternlogq ymm21, ymm24, ymm29, 216
	vpternlogq ymm21, ymm25, ymm28, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm22
	mov rax, rbx
	shl rax, 5
	mov rdx, rax
	shl rdx, 1
	add rax, rdx
	shl rdx, 2
	add rdx, rax
	add rdx, rdi
	add rdx, 5728
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdx], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdx+32], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdx+96], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdx+160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdx+224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdx+256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdx+288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdx+320], ymm22
	add rbx, 1
	cmp rbx, 7
	jne 21b
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3680]
	vpermq ymm0, ymm0, 255
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3712]
	vpermq ymm1, ymm1, 255
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3744]
	vpermq ymm2, ymm2, 255
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3776]
	vpermq ymm3, ymm3, 255
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3808]
	vpermq ymm4, ymm4, 255
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3840]
	vpermq ymm5, ymm5, 255
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3872]
	vpermq ymm6, ymm6, 255
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3904]
	vpermq ymm7, ymm7, 255
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3936]
	vpermq ymm8, ymm8, 255
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3968]
	vpermq ymm9, ymm9, 255
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4000]
	vpermq ymm10, ymm10, 255
	call {vg_p521_words_ifma}
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	mov r12, rsi
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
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
	movabs rax, 8589934592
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
	mov r12, rsi
	mov esi, 1704
	mov edx, 2152
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1704
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1704
	call {vg_p521_limbs_ifma}
	mov ebx, 7
22:
	sub rbx, 1
	mov rax, rbx
	shl rax, 5
	mov rdx, rax
	shl rdx, 1
	add rax, rdx
	shl rdx, 2
	add rdx, rax
	add rdx, rdi
	add rdx, 5728
	vmovdqu64 ymm22, YMMWORD PTR [rdx]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+32]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+64]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+96]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+128]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+160]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+192]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+224]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+256]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+288]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdx+320]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm22
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 0
	vmovdqu64 ymm11, YMMWORD PTR [rdi+4384]
	vpternlogq ymm11, ymm0, ymm29, 216
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 0
	vmovdqu64 ymm12, YMMWORD PTR [rdi+4416]
	vpternlogq ymm12, ymm1, ymm29, 216
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 0
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4448]
	vpternlogq ymm13, ymm2, ymm29, 216
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 0
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4480]
	vpternlogq ymm14, ymm3, ymm29, 216
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 0
	vmovdqu64 ymm15, YMMWORD PTR [rdi+4512]
	vpternlogq ymm15, ymm4, ymm29, 216
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 0
	vmovdqu64 ymm16, YMMWORD PTR [rdi+4544]
	vpternlogq ymm16, ymm5, ymm29, 216
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 0
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4576]
	vpternlogq ymm17, ymm6, ymm29, 216
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 0
	vmovdqu64 ymm18, YMMWORD PTR [rdi+4608]
	vpternlogq ymm18, ymm7, ymm29, 216
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 0
	vmovdqu64 ymm19, YMMWORD PTR [rdi+4640]
	vpternlogq ymm19, ymm8, ymm29, 216
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm9, 0
	vmovdqu64 ymm20, YMMWORD PTR [rdi+4672]
	vpternlogq ymm20, ymm9, ymm29, 216
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 0
	vmovdqu64 ymm21, YMMWORD PTR [rdi+4704]
	vpternlogq ymm21, ymm10, ymm29, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vpermq ymm22, ymm0, 170
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4384]
	vpermq ymm11, ymm0, 0
	vpternlogq ymm0, ymm23, ymm29, 216
	vpermq ymm22, ymm1, 170
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4416]
	vpermq ymm12, ymm1, 0
	vpternlogq ymm1, ymm23, ymm29, 216
	vpermq ymm22, ymm2, 170
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4448]
	vpermq ymm13, ymm2, 0
	vpternlogq ymm2, ymm23, ymm29, 216
	vpermq ymm22, ymm3, 170
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4480]
	vpermq ymm14, ymm3, 0
	vpternlogq ymm3, ymm23, ymm29, 216
	vpermq ymm22, ymm4, 170
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4512]
	vpermq ymm15, ymm4, 0
	vpternlogq ymm4, ymm23, ymm29, 216
	vpermq ymm22, ymm5, 170
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4544]
	vpermq ymm16, ymm5, 0
	vpternlogq ymm5, ymm23, ymm29, 216
	vpermq ymm22, ymm6, 170
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4576]
	vpermq ymm17, ymm6, 0
	vpternlogq ymm6, ymm23, ymm29, 216
	vpermq ymm22, ymm7, 170
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4608]
	vpermq ymm18, ymm7, 0
	vpternlogq ymm7, ymm23, ymm29, 216
	vpermq ymm22, ymm8, 170
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4640]
	vpermq ymm19, ymm8, 0
	vpternlogq ymm8, ymm23, ymm29, 216
	vpermq ymm22, ymm9, 170
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4672]
	vpermq ymm20, ymm9, 0
	vpternlogq ymm9, ymm23, ymm29, 216
	vpermq ymm22, ymm10, 170
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm22
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4704]
	vpermq ymm21, ymm10, 0
	vpternlogq ymm10, ymm23, ymm29, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpandq ymm0, ymm0, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm1, ymm1, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm2, ymm2, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm3, ymm3, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm4, ymm4, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm5, ymm5, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm6, ymm6, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm7, ymm7, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm8, ymm8, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm9, ymm9, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm10, ymm10, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdx], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdx+32], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdx+96], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdx+160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdx+224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdx+256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdx+288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdx+320], ymm22
	test rbx, rbx
	jne 22b
	mov r12, rsi
	mov esi, 1704
	mov edx, 2800
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1776
	mov edx, 3160
	mov ecx, 1920
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	call {vg_p521_limbs_ifma}
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vpandq ymm0, ymm0, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm1, ymm1, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm2, ymm2, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm3, ymm3, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm4, ymm4, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm5, ymm5, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm6, ymm6, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm7, ymm7, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm8, ymm8, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm9, ymm9, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm10, ymm10, ymm31
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	mov rdx, rdi
	add rdx, 5376
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdx], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdx+32], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdx+64], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdx+96], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdx+128], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdx+160], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdx+192], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdx+224], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdx+256], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdx+288], ymm22
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdx+320], ymm22
	vmovdqu64 ymm0, YMMWORD PTR [rdi+3328]
	vmovdqu64 ymm1, YMMWORD PTR [rdi+3360]
	vmovdqu64 ymm2, YMMWORD PTR [rdi+3392]
	vmovdqu64 ymm3, YMMWORD PTR [rdi+3424]
	vmovdqu64 ymm4, YMMWORD PTR [rdi+3456]
	vmovdqu64 ymm5, YMMWORD PTR [rdi+3488]
	vmovdqu64 ymm6, YMMWORD PTR [rdi+3520]
	vmovdqu64 ymm7, YMMWORD PTR [rdi+3552]
	vmovdqu64 ymm8, YMMWORD PTR [rdi+3584]
	vmovdqu64 ymm9, YMMWORD PTR [rdi+3616]
	vmovdqu64 ymm10, YMMWORD PTR [rdi+3648]
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3328]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm23
	vpermq ymm26, ymm0, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3360]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm23
	vpermq ymm26, ymm1, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3392]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm23
	vpermq ymm26, ymm2, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3424]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm23
	vpermq ymm26, ymm3, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3456]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm23
	vpermq ymm26, ymm4, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3488]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm23
	vpermq ymm26, ymm5, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3520]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm23
	vpermq ymm26, ymm6, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3552]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm23
	vpermq ymm26, ymm7, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3584]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm23
	vpermq ymm26, ymm8, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3616]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm23
	vpermq ymm26, ymm9, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm24
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3648]
	vpermq ymm23, ymm22, 0
	vpxorq ymm24, ymm24, ymm24
	vpsubq ymm23, ymm24, ymm23
	vpermq ymm25, ymm22, 255
	vpternlogq ymm23, ymm25, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm23
	vpermq ymm26, ymm10, 0
	vpsubq ymm24, ymm26, ymm25
	vpaddq ymm23, ymm24, ymm24
	vpaddq ymm24, ymm24, ymm23
	vpaddq ymm24, ymm24, ymm24
	vpermq ymm23, ymm22, 85
	vpaddq ymm23, ymm23, ymm23
	vpaddq ymm22, ymm23, ymm25
	vpternlogq ymm24, ymm23, ymm28, 216
	vpternlogq ymm24, ymm26, ymm30, 216
	vpternlogq ymm24, ymm22, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm24
	mov ebx, 130
	mov rax, -1
	mov QWORD PTR [rdi+1288], rax
	mov QWORD PTR [rdi+1296], rax
	mov QWORD PTR [rdi+1304], rax
	mov QWORD PTR [rdi+1312], rax
	mov QWORD PTR [rdi+1320], rax
	mov QWORD PTR [rdi+1328], rax
	mov QWORD PTR [rdi+1336], rax
	mov QWORD PTR [rdi+1344], rax
	mov eax, 4095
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
	mov rdx, rbx
	shr rdx, 1
	add rdx, rdi
	mov rax, QWORD PTR [rdx+1288]
	mov rcx, rbx
	and rcx, 1
	shl rcx, 2
	add rcx, 1
	shrx rax, rax, rcx
	and rax, 15
	mov r9, rax
	shr r9, 3
	sub r9, 1
	xor rax, r9
	and rax, 7
	add rax, 1
	mov r8, rax
	mov rdx, rdi
	add rdx, 5376
	mov QWORD PTR [rdi+2688], r9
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
	vpxor ymm9, ymm9, ymm9
	vpxor ymm10, ymm10, ymm10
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
	vpand ymm11, ymm15, YMMWORD PTR [rdx+288]
	vpor ymm9, ymm9, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+320]
	vpor ymm10, ymm10, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+352]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+384]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+416]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+448]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+480]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+512]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+544]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+576]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+608]
	vpor ymm8, ymm8, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+640]
	vpor ymm9, ymm9, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+672]
	vpor ymm10, ymm10, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+704]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+736]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+768]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+800]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+832]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+864]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+896]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+928]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+960]
	vpor ymm8, ymm8, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+992]
	vpor ymm9, ymm9, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1024]
	vpor ymm10, ymm10, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1056]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1088]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1120]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1152]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1184]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1216]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1248]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1280]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1312]
	vpor ymm8, ymm8, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1344]
	vpor ymm9, ymm9, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1376]
	vpor ymm10, ymm10, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1408]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1440]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1472]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1504]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1536]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1568]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1600]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1632]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1664]
	vpor ymm8, ymm8, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1696]
	vpor ymm9, ymm9, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1728]
	vpor ymm10, ymm10, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1760]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1792]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1824]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1856]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1888]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1920]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1952]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+1984]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2016]
	vpor ymm8, ymm8, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2048]
	vpor ymm9, ymm9, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2080]
	vpor ymm10, ymm10, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2112]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2144]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2176]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2208]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2240]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2272]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2304]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2336]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2368]
	vpor ymm8, ymm8, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2400]
	vpor ymm9, ymm9, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2432]
	vpor ymm10, ymm10, ymm11
	vpcmpeqd ymm15, ymm14, ymm13
	vpaddd ymm14, ymm14, ymm12
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2464]
	vpor ymm0, ymm0, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2496]
	vpor ymm1, ymm1, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2528]
	vpor ymm2, ymm2, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2560]
	vpor ymm3, ymm3, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2592]
	vpor ymm4, ymm4, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2624]
	vpor ymm5, ymm5, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2656]
	vpor ymm6, ymm6, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2688]
	vpor ymm7, ymm7, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2720]
	vpor ymm8, ymm8, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2752]
	vpor ymm9, ymm9, ymm11
	vpand ymm11, ymm15, YMMWORD PTR [rdx+2784]
	vpor ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+3328], ymm0
	vmovdqu YMMWORD PTR [rdi+3360], ymm1
	vmovdqu YMMWORD PTR [rdi+3392], ymm2
	vmovdqu YMMWORD PTR [rdi+3424], ymm3
	vmovdqu YMMWORD PTR [rdi+3456], ymm4
	vmovdqu YMMWORD PTR [rdi+3488], ymm5
	vmovdqu YMMWORD PTR [rdi+3520], ymm6
	vmovdqu YMMWORD PTR [rdi+3552], ymm7
	vmovdqu YMMWORD PTR [rdi+3584], ymm8
	vmovdqu YMMWORD PTR [rdi+3616], ymm9
	vmovdqu YMMWORD PTR [rdi+3648], ymm10
	vzeroupper
	vmovdqu64 ymm30, YMMWORD PTR [r10+240]
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3328]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3328], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3360]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3360], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3392]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3392], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3424]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3424], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3456]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3456], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3488]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3488], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3520]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3520], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3552]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3552], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3584]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3584], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3616]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3616], ymm16
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3648]
	vpxorq ymm17, ymm17, ymm17
	vpsubq ymm17, ymm17, ymm16
	vpternlogq ymm16, ymm17, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+3648], ymm16
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4032]
	vpermq ymm0, ymm0, 212
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4064]
	vpermq ymm1, ymm1, 212
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4096]
	vpermq ymm2, ymm2, 212
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4128]
	vpermq ymm3, ymm3, 212
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4160]
	vpermq ymm4, ymm4, 212
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4192]
	vpermq ymm5, ymm5, 212
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4224]
	vpermq ymm6, ymm6, 212
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4256]
	vpermq ymm7, ymm7, 212
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4288]
	vpermq ymm8, ymm8, 212
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm9, 212
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4352]
	vpermq ymm10, ymm10, 212
	mov r11d, 4
24:
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+152]
	vpermq ymm11, ymm0, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3680]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm0, ymm0, ymm11
	vpsubq ymm0, ymm0, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm0
	vpermq ymm11, ymm1, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3712]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm1, ymm1, ymm11
	vpsubq ymm1, ymm1, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm1
	vpermq ymm11, ymm2, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3744]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm2, ymm2, ymm11
	vpsubq ymm2, ymm2, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm2
	vpermq ymm11, ymm3, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3776]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm3, ymm3, ymm11
	vpsubq ymm3, ymm3, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm3
	vpermq ymm11, ymm4, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3808]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm4, ymm4, ymm11
	vpsubq ymm4, ymm4, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm4
	vpermq ymm11, ymm5, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3840]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm5, ymm5, ymm11
	vpsubq ymm5, ymm5, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm5
	vpermq ymm11, ymm6, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3872]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm6, ymm6, ymm11
	vpsubq ymm6, ymm6, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm6
	vpermq ymm11, ymm7, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3904]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm7, ymm7, ymm11
	vpsubq ymm7, ymm7, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm7
	vpermq ymm11, ymm8, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3936]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm8, ymm8, ymm11
	vpsubq ymm8, ymm8, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm8
	vpermq ymm11, ymm9, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3968]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm9, ymm9, ymm11
	vpsubq ymm9, ymm9, ymm12
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm9
	vpermq ymm11, ymm10, 85
	vmovdqu64 ymm12, YMMWORD PTR [rdi+4000]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	vpandq ymm11, ymm11, ymm30
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm10
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+144]
	vmovdqu64 ymm31, YMMWORD PTR [r10+128]
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4032]
	vpermq ymm13, ymm0, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4384]
	vpsubq ymm11, ymm0, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3680]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm0, ymm30, 216
	vmovdqa64 ymm0, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4064]
	vpermq ymm13, ymm1, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4416]
	vpsubq ymm11, ymm1, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3712]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm1, ymm30, 216
	vmovdqa64 ymm1, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4096]
	vpermq ymm13, ymm2, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4448]
	vpsubq ymm11, ymm2, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3744]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm2, ymm30, 216
	vmovdqa64 ymm2, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4128]
	vpermq ymm13, ymm3, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4480]
	vpsubq ymm11, ymm3, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3776]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm3, ymm30, 216
	vmovdqa64 ymm3, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4160]
	vpermq ymm13, ymm4, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4512]
	vpsubq ymm11, ymm4, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3808]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm4, ymm30, 216
	vmovdqa64 ymm4, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4192]
	vpermq ymm13, ymm5, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4544]
	vpsubq ymm11, ymm5, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3840]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm5, ymm30, 216
	vmovdqa64 ymm5, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4224]
	vpermq ymm13, ymm6, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4576]
	vpsubq ymm11, ymm6, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3872]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm6, ymm30, 216
	vmovdqa64 ymm6, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4256]
	vpermq ymm13, ymm7, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4608]
	vpsubq ymm11, ymm7, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3904]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm7, ymm30, 216
	vmovdqa64 ymm7, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4288]
	vpermq ymm13, ymm8, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4640]
	vpsubq ymm11, ymm8, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3936]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm8, ymm30, 216
	vmovdqa64 ymm8, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4320]
	vpermq ymm13, ymm9, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4672]
	vpsubq ymm11, ymm9, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3968]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm9, ymm30, 216
	vmovdqa64 ymm9, ymm11
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm11
	vmovdqu64 ymm17, YMMWORD PTR [rdi+4352]
	vpermq ymm13, ymm10, 85
	vmovdqu64 ymm14, YMMWORD PTR [rdi+4704]
	vpsubq ymm11, ymm10, ymm17
	vpermq ymm14, ymm14, 0
	vpermq ymm11, ymm11, 170
	vmovdqu64 ymm15, YMMWORD PTR [rdi+4000]
	vpsllq ymm16, ymm13, 3
	vpsubq ymm11, ymm11, ymm13
	vpandq ymm15, ymm15, ymm30
	vpaddq ymm16, ymm16, ymm14
	vpaddq ymm12, ymm11, ymm11
	vpsubq ymm16, ymm16, ymm15
	vpaddq ymm11, ymm12, ymm12
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm16
	vpandq ymm12, ymm12, ymm31
	vpsubq ymm11, ymm11, ymm14
	vpandq ymm17, ymm17, ymm29
	vpaddq ymm11, ymm11, ymm12
	vpaddq ymm11, ymm11, ymm17
	vpternlogq ymm11, ymm10, ymm30, 216
	vmovdqa64 ymm10, ymm11
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm11
	call {vg_p521_sqr4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+168]
	vpermq ymm11, ymm0, 2
	vpermq ymm12, ymm0, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4384]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm0, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm0
	vmovdqa64 ymm0, ymm14
	vpermq ymm11, ymm1, 2
	vpermq ymm12, ymm1, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4416]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm1, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm1
	vmovdqa64 ymm1, ymm14
	vpermq ymm11, ymm2, 2
	vpermq ymm12, ymm2, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4448]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm2, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm2
	vmovdqa64 ymm2, ymm14
	vpermq ymm11, ymm3, 2
	vpermq ymm12, ymm3, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4480]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm3, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm3
	vmovdqa64 ymm3, ymm14
	vpermq ymm11, ymm4, 2
	vpermq ymm12, ymm4, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4512]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm4, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm4
	vmovdqa64 ymm4, ymm14
	vpermq ymm11, ymm5, 2
	vpermq ymm12, ymm5, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4544]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm5, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm5
	vmovdqa64 ymm5, ymm14
	vpermq ymm11, ymm6, 2
	vpermq ymm12, ymm6, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4576]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm6, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm6
	vmovdqa64 ymm6, ymm14
	vpermq ymm11, ymm7, 2
	vpermq ymm12, ymm7, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4608]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm7, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm7
	vmovdqa64 ymm7, ymm14
	vpermq ymm11, ymm8, 2
	vpermq ymm12, ymm8, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4640]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm8, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm8
	vmovdqa64 ymm8, ymm14
	vpermq ymm11, ymm9, 2
	vpermq ymm12, ymm9, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4672]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm9, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm9
	vmovdqa64 ymm9, ymm14
	vpermq ymm11, ymm10, 2
	vpermq ymm12, ymm10, 87
	vmovdqu64 ymm13, YMMWORD PTR [rdi+4704]
	vpsubq ymm11, ymm11, ymm12
	vpsubq ymm14, ymm11, ymm13
	vpaddq ymm13, ymm11, ymm11
	vpaddq ymm11, ymm13, ymm13
	vpaddq ymm13, ymm13, ymm11
	vpternlogq ymm14, ymm13, ymm29, 216
	vpternlogq ymm10, ymm14, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm10
	vmovdqa64 ymm10, ymm14
	sub r11, 1
	jne 24b
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3680]
	vpsubq ymm0, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm11, YMMWORD PTR [rdi+3328]
	vpternlogq ymm0, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm0
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3712]
	vpsubq ymm1, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm12, YMMWORD PTR [rdi+3360]
	vpternlogq ymm1, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm1
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3744]
	vpsubq ymm2, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm13, YMMWORD PTR [rdi+3392]
	vpternlogq ymm2, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm2
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3776]
	vpsubq ymm3, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm14, YMMWORD PTR [rdi+3424]
	vpternlogq ymm3, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm3
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3808]
	vpsubq ymm4, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm15, YMMWORD PTR [rdi+3456]
	vpternlogq ymm4, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm4
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3840]
	vpsubq ymm5, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm16, YMMWORD PTR [rdi+3488]
	vpternlogq ymm5, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm5
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3872]
	vpsubq ymm6, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm17, YMMWORD PTR [rdi+3520]
	vpternlogq ymm6, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm6
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3904]
	vpsubq ymm7, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm18, YMMWORD PTR [rdi+3552]
	vpternlogq ymm7, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm7
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3936]
	vpsubq ymm8, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm19, YMMWORD PTR [rdi+3584]
	vpternlogq ymm8, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm8
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+3968]
	vpsubq ymm9, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm20, YMMWORD PTR [rdi+3616]
	vpternlogq ymm9, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm9
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm22, 221
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4000]
	vpsubq ymm10, ymm23, ymm22
	vpermq ymm24, ymm24, 255
	vmovdqu64 ymm21, YMMWORD PTR [rdi+3648]
	vpternlogq ymm10, ymm24, ymm29, 216
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm10
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm0, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4384]
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm0, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm11, ymm23
	vpternlogq ymm11, ymm24, ymm29, 216
	vmovdqa64 ymm0, ymm23
	vpternlogq ymm0, ymm25, ymm29, 216
	vpternlogq ymm0, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm1, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4416]
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm1, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm12, ymm23
	vpternlogq ymm12, ymm24, ymm29, 216
	vmovdqa64 ymm1, ymm23
	vpternlogq ymm1, ymm25, ymm29, 216
	vpternlogq ymm1, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm2, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4448]
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm2, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm13, ymm23
	vpternlogq ymm13, ymm24, ymm29, 216
	vmovdqa64 ymm2, ymm23
	vpternlogq ymm2, ymm25, ymm29, 216
	vpternlogq ymm2, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm3, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4480]
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm3, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm14, ymm23
	vpternlogq ymm14, ymm24, ymm29, 216
	vmovdqa64 ymm3, ymm23
	vpternlogq ymm3, ymm25, ymm29, 216
	vpternlogq ymm3, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm4, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4512]
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm4, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm15, ymm23
	vpternlogq ymm15, ymm24, ymm29, 216
	vmovdqa64 ymm4, ymm23
	vpternlogq ymm4, ymm25, ymm29, 216
	vpternlogq ymm4, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm5, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4544]
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm5, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm16, ymm23
	vpternlogq ymm16, ymm24, ymm29, 216
	vmovdqa64 ymm5, ymm23
	vpternlogq ymm5, ymm25, ymm29, 216
	vpternlogq ymm5, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm6, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4576]
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm6, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm17, ymm23
	vpternlogq ymm17, ymm24, ymm29, 216
	vmovdqa64 ymm6, ymm23
	vpternlogq ymm6, ymm25, ymm29, 216
	vpternlogq ymm6, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm7, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4608]
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm7, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm18, ymm23
	vpternlogq ymm18, ymm24, ymm29, 216
	vmovdqa64 ymm7, ymm23
	vpternlogq ymm7, ymm25, ymm29, 216
	vpternlogq ymm7, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm8, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4640]
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm8, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm19, ymm23
	vpternlogq ymm19, ymm24, ymm29, 216
	vmovdqa64 ymm8, ymm23
	vpternlogq ymm8, ymm25, ymm29, 216
	vpternlogq ymm8, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm9, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4672]
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm9, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm20, ymm23
	vpternlogq ymm20, ymm24, ymm29, 216
	vmovdqa64 ymm9, ymm23
	vpternlogq ymm9, ymm25, ymm29, 216
	vpternlogq ymm9, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 170
	vpermq ymm23, ymm10, 0
	vpaddq ymm22, ymm22, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4704]
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm22
	vpaddq ymm23, ymm22, ymm22
	vpermq ymm25, ymm10, 85
	vpermq ymm26, ymm24, 85
	vmovdqa64 ymm21, ymm23
	vpternlogq ymm21, ymm24, ymm29, 216
	vmovdqa64 ymm10, ymm23
	vpternlogq ymm10, ymm25, ymm29, 216
	vpternlogq ymm10, ymm26, ymm30, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpaddq ymm22, ymm0, ymm0
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4032]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm0, 170
	vpermq ymm11, ymm0, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3680]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm0, YMMWORD PTR [rdi+4384]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4384], ymm24
	vpternlogq ymm0, ymm22, ymm29, 216
	vpternlogq ymm0, ymm26, ymm30, 216
	vpternlogq ymm0, ymm24, ymm31, 216
	vpternlogq ymm11, ymm22, ymm29, 216
	vpternlogq ymm11, ymm24, ymm31, 216
	vpaddq ymm22, ymm1, ymm1
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4064]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm1, 170
	vpermq ymm12, ymm1, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3712]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm1, YMMWORD PTR [rdi+4416]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4416], ymm24
	vpternlogq ymm1, ymm22, ymm29, 216
	vpternlogq ymm1, ymm26, ymm30, 216
	vpternlogq ymm1, ymm24, ymm31, 216
	vpternlogq ymm12, ymm22, ymm29, 216
	vpternlogq ymm12, ymm24, ymm31, 216
	vpaddq ymm22, ymm2, ymm2
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4096]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm2, 170
	vpermq ymm13, ymm2, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3744]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm2, YMMWORD PTR [rdi+4448]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4448], ymm24
	vpternlogq ymm2, ymm22, ymm29, 216
	vpternlogq ymm2, ymm26, ymm30, 216
	vpternlogq ymm2, ymm24, ymm31, 216
	vpternlogq ymm13, ymm22, ymm29, 216
	vpternlogq ymm13, ymm24, ymm31, 216
	vpaddq ymm22, ymm3, ymm3
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4128]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm3, 170
	vpermq ymm14, ymm3, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3776]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm3, YMMWORD PTR [rdi+4480]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4480], ymm24
	vpternlogq ymm3, ymm22, ymm29, 216
	vpternlogq ymm3, ymm26, ymm30, 216
	vpternlogq ymm3, ymm24, ymm31, 216
	vpternlogq ymm14, ymm22, ymm29, 216
	vpternlogq ymm14, ymm24, ymm31, 216
	vpaddq ymm22, ymm4, ymm4
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4160]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm4, 170
	vpermq ymm15, ymm4, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3808]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm4, YMMWORD PTR [rdi+4512]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4512], ymm24
	vpternlogq ymm4, ymm22, ymm29, 216
	vpternlogq ymm4, ymm26, ymm30, 216
	vpternlogq ymm4, ymm24, ymm31, 216
	vpternlogq ymm15, ymm22, ymm29, 216
	vpternlogq ymm15, ymm24, ymm31, 216
	vpaddq ymm22, ymm5, ymm5
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4192]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm5, 170
	vpermq ymm16, ymm5, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3840]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm5, YMMWORD PTR [rdi+4544]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4544], ymm24
	vpternlogq ymm5, ymm22, ymm29, 216
	vpternlogq ymm5, ymm26, ymm30, 216
	vpternlogq ymm5, ymm24, ymm31, 216
	vpternlogq ymm16, ymm22, ymm29, 216
	vpternlogq ymm16, ymm24, ymm31, 216
	vpaddq ymm22, ymm6, ymm6
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4224]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm6, 170
	vpermq ymm17, ymm6, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3872]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm6, YMMWORD PTR [rdi+4576]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4576], ymm24
	vpternlogq ymm6, ymm22, ymm29, 216
	vpternlogq ymm6, ymm26, ymm30, 216
	vpternlogq ymm6, ymm24, ymm31, 216
	vpternlogq ymm17, ymm22, ymm29, 216
	vpternlogq ymm17, ymm24, ymm31, 216
	vpaddq ymm22, ymm7, ymm7
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4256]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm7, 170
	vpermq ymm18, ymm7, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3904]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm7, YMMWORD PTR [rdi+4608]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4608], ymm24
	vpternlogq ymm7, ymm22, ymm29, 216
	vpternlogq ymm7, ymm26, ymm30, 216
	vpternlogq ymm7, ymm24, ymm31, 216
	vpternlogq ymm18, ymm22, ymm29, 216
	vpternlogq ymm18, ymm24, ymm31, 216
	vpaddq ymm22, ymm8, ymm8
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4288]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm8, 170
	vpermq ymm19, ymm8, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3936]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm8, YMMWORD PTR [rdi+4640]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4640], ymm24
	vpternlogq ymm8, ymm22, ymm29, 216
	vpternlogq ymm8, ymm26, ymm30, 216
	vpternlogq ymm8, ymm24, ymm31, 216
	vpternlogq ymm19, ymm22, ymm29, 216
	vpternlogq ymm19, ymm24, ymm31, 216
	vpaddq ymm22, ymm9, ymm9
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4320]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm9, 170
	vpermq ymm20, ymm9, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+3968]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm9, YMMWORD PTR [rdi+4672]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4672], ymm24
	vpternlogq ymm9, ymm22, ymm29, 216
	vpternlogq ymm9, ymm26, ymm30, 216
	vpternlogq ymm9, ymm24, ymm31, 216
	vpternlogq ymm20, ymm22, ymm29, 216
	vpternlogq ymm20, ymm24, ymm31, 216
	vpaddq ymm22, ymm10, ymm10
	vmovdqu64 ymm23, YMMWORD PTR [rdi+4352]
	vpermq ymm23, ymm23, 85
	vpsubq ymm22, ymm22, ymm23
	vpermq ymm24, ymm10, 170
	vpermq ymm21, ymm10, 85
	vpternlogq ymm24, ymm22, ymm29, 216
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4000]
	vpxorq ymm27, ymm27, ymm27
	vmovdqu64 ymm10, YMMWORD PTR [rdi+4704]
	vpsubq ymm26, ymm27, ymm26
	vmovdqu64 YMMWORD PTR [rdi+4704], ymm24
	vpternlogq ymm10, ymm22, ymm29, 216
	vpternlogq ymm10, ymm26, ymm30, 216
	vpternlogq ymm10, ymm24, ymm31, 216
	vpternlogq ymm21, ymm22, ymm29, 216
	vpternlogq ymm21, ymm24, ymm31, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm28, YMMWORD PTR [r10+184]
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm22, ymm0, 85
	vpsubq ymm23, ymm0, ymm22
	vpermq ymm24, ymm0, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm0, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3680], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm0, ymm23, ymm26
	vpaddq ymm11, ymm23, ymm26
	vpternlogq ymm11, ymm22, ymm28, 216
	vpternlogq ymm11, ymm25, ymm29, 216
	vpternlogq ymm11, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4032]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4384]
	vpternlogq ymm0, ymm26, ymm29, 216
	vpternlogq ymm0, ymm24, ymm28, 216
	vpternlogq ymm0, ymm23, ymm31, 216
	vpermq ymm22, ymm1, 85
	vpsubq ymm23, ymm1, ymm22
	vpermq ymm24, ymm1, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm1, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3712], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm1, ymm23, ymm26
	vpaddq ymm12, ymm23, ymm26
	vpternlogq ymm12, ymm22, ymm28, 216
	vpternlogq ymm12, ymm25, ymm29, 216
	vpternlogq ymm12, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4064]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4416]
	vpternlogq ymm1, ymm26, ymm29, 216
	vpternlogq ymm1, ymm24, ymm28, 216
	vpternlogq ymm1, ymm23, ymm31, 216
	vpermq ymm22, ymm2, 85
	vpsubq ymm23, ymm2, ymm22
	vpermq ymm24, ymm2, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm2, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3744], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm2, ymm23, ymm26
	vpaddq ymm13, ymm23, ymm26
	vpternlogq ymm13, ymm22, ymm28, 216
	vpternlogq ymm13, ymm25, ymm29, 216
	vpternlogq ymm13, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4096]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4448]
	vpternlogq ymm2, ymm26, ymm29, 216
	vpternlogq ymm2, ymm24, ymm28, 216
	vpternlogq ymm2, ymm23, ymm31, 216
	vpermq ymm22, ymm3, 85
	vpsubq ymm23, ymm3, ymm22
	vpermq ymm24, ymm3, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm3, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3776], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm3, ymm23, ymm26
	vpaddq ymm14, ymm23, ymm26
	vpternlogq ymm14, ymm22, ymm28, 216
	vpternlogq ymm14, ymm25, ymm29, 216
	vpternlogq ymm14, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4128]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4480]
	vpternlogq ymm3, ymm26, ymm29, 216
	vpternlogq ymm3, ymm24, ymm28, 216
	vpternlogq ymm3, ymm23, ymm31, 216
	vpermq ymm22, ymm4, 85
	vpsubq ymm23, ymm4, ymm22
	vpermq ymm24, ymm4, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm4, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3808], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm4, ymm23, ymm26
	vpaddq ymm15, ymm23, ymm26
	vpternlogq ymm15, ymm22, ymm28, 216
	vpternlogq ymm15, ymm25, ymm29, 216
	vpternlogq ymm15, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4160]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4512]
	vpternlogq ymm4, ymm26, ymm29, 216
	vpternlogq ymm4, ymm24, ymm28, 216
	vpternlogq ymm4, ymm23, ymm31, 216
	vpermq ymm22, ymm5, 85
	vpsubq ymm23, ymm5, ymm22
	vpermq ymm24, ymm5, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm5, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3840], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm5, ymm23, ymm26
	vpaddq ymm16, ymm23, ymm26
	vpternlogq ymm16, ymm22, ymm28, 216
	vpternlogq ymm16, ymm25, ymm29, 216
	vpternlogq ymm16, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4192]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4544]
	vpternlogq ymm5, ymm26, ymm29, 216
	vpternlogq ymm5, ymm24, ymm28, 216
	vpternlogq ymm5, ymm23, ymm31, 216
	vpermq ymm22, ymm6, 85
	vpsubq ymm23, ymm6, ymm22
	vpermq ymm24, ymm6, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm6, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3872], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm6, ymm23, ymm26
	vpaddq ymm17, ymm23, ymm26
	vpternlogq ymm17, ymm22, ymm28, 216
	vpternlogq ymm17, ymm25, ymm29, 216
	vpternlogq ymm17, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4224]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4576]
	vpternlogq ymm6, ymm26, ymm29, 216
	vpternlogq ymm6, ymm24, ymm28, 216
	vpternlogq ymm6, ymm23, ymm31, 216
	vpermq ymm22, ymm7, 85
	vpsubq ymm23, ymm7, ymm22
	vpermq ymm24, ymm7, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm7, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3904], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm7, ymm23, ymm26
	vpaddq ymm18, ymm23, ymm26
	vpternlogq ymm18, ymm22, ymm28, 216
	vpternlogq ymm18, ymm25, ymm29, 216
	vpternlogq ymm18, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4256]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4608]
	vpternlogq ymm7, ymm26, ymm29, 216
	vpternlogq ymm7, ymm24, ymm28, 216
	vpternlogq ymm7, ymm23, ymm31, 216
	vpermq ymm22, ymm8, 85
	vpsubq ymm23, ymm8, ymm22
	vpermq ymm24, ymm8, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm8, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3936], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm8, ymm23, ymm26
	vpaddq ymm19, ymm23, ymm26
	vpternlogq ymm19, ymm22, ymm28, 216
	vpternlogq ymm19, ymm25, ymm29, 216
	vpternlogq ymm19, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4288]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4640]
	vpternlogq ymm8, ymm26, ymm29, 216
	vpternlogq ymm8, ymm24, ymm28, 216
	vpternlogq ymm8, ymm23, ymm31, 216
	vpermq ymm22, ymm9, 85
	vpsubq ymm23, ymm9, ymm22
	vpermq ymm24, ymm9, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm9, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+3968], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm9, ymm23, ymm26
	vpaddq ymm20, ymm23, ymm26
	vpternlogq ymm20, ymm22, ymm28, 216
	vpternlogq ymm20, ymm25, ymm29, 216
	vpternlogq ymm20, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4320]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4672]
	vpternlogq ymm9, ymm26, ymm29, 216
	vpternlogq ymm9, ymm24, ymm28, 216
	vpternlogq ymm9, ymm23, ymm31, 216
	vpermq ymm22, ymm10, 85
	vpsubq ymm23, ymm10, ymm22
	vpermq ymm24, ymm10, 170
	vpaddq ymm25, ymm24, ymm24
	vpsubq ymm23, ymm23, ymm25
	vpermq ymm23, ymm23, 0
	vpermq ymm26, ymm10, 255
	vpxorq ymm25, ymm25, ymm25
	vpsubq ymm25, ymm25, ymm23
	vpternlogq ymm25, ymm26, ymm31, 216
	vmovdqu64 YMMWORD PTR [rdi+4000], ymm25
	vpsubq ymm25, ymm24, ymm23
	vpsubq ymm10, ymm23, ymm26
	vpaddq ymm21, ymm23, ymm26
	vpternlogq ymm21, ymm22, ymm28, 216
	vpternlogq ymm21, ymm25, ymm29, 216
	vpternlogq ymm21, ymm23, ymm31, 216
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4352]
	vmovdqu64 ymm26, YMMWORD PTR [rdi+4704]
	vpternlogq ymm10, ymm26, ymm29, 216
	vpternlogq ymm10, ymm24, ymm28, 216
	vpternlogq ymm10, ymm23, ymm31, 216
	call {vg_p521_mul4_ifma}
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+208]
	vmovdqu64 ymm31, YMMWORD PTR [r10+144]
	vpermq ymm22, ymm0, 255
	vpermq ymm23, ymm0, 85
	vpsubq ymm23, ymm0, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4384]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm0, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm0, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4032], ymm23
	vpermq ymm22, ymm1, 255
	vpermq ymm23, ymm1, 85
	vpsubq ymm23, ymm1, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4416]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm1, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm1, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4064], ymm23
	vpermq ymm22, ymm2, 255
	vpermq ymm23, ymm2, 85
	vpsubq ymm23, ymm2, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4448]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm2, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm2, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4096], ymm23
	vpermq ymm22, ymm3, 255
	vpermq ymm23, ymm3, 85
	vpsubq ymm23, ymm3, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4480]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm3, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm3, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4128], ymm23
	vpermq ymm22, ymm4, 255
	vpermq ymm23, ymm4, 85
	vpsubq ymm23, ymm4, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4512]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm4, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm4, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4160], ymm23
	vpermq ymm22, ymm5, 255
	vpermq ymm23, ymm5, 85
	vpsubq ymm23, ymm5, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4544]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm5, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm5, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4192], ymm23
	vpermq ymm22, ymm6, 255
	vpermq ymm23, ymm6, 85
	vpsubq ymm23, ymm6, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4576]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm6, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm6, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4224], ymm23
	vpermq ymm22, ymm7, 255
	vpermq ymm23, ymm7, 85
	vpsubq ymm23, ymm7, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4608]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm7, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm7, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4256], ymm23
	vpermq ymm22, ymm8, 255
	vpermq ymm23, ymm8, 85
	vpsubq ymm23, ymm8, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4640]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm8, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm8, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4288], ymm23
	vpermq ymm22, ymm9, 255
	vpermq ymm23, ymm9, 85
	vpsubq ymm23, ymm9, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4672]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm9, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm9, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4320], ymm23
	vpermq ymm22, ymm10, 255
	vpermq ymm23, ymm10, 85
	vpsubq ymm23, ymm10, ymm23
	vpermq ymm23, ymm23, 0
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4704]
	vpandq ymm24, ymm24, ymm31
	vpaddq ymm23, ymm23, ymm24
	vpermq ymm25, ymm10, 170
	vpaddq ymm26, ymm25, ymm25
	vpaddq ymm25, ymm25, ymm26
	vpaddq ymm25, ymm25, ymm25
	vpternlogq ymm23, ymm25, ymm29, 216
	vmovdqa64 ymm10, ymm23
	vpternlogq ymm23, ymm22, ymm30, 216
	vmovdqu64 YMMWORD PTR [rdi+4352], ymm23
	test rbx, rbx
	jne 23b
	vmovdqu64 ymm29, YMMWORD PTR [r10+136]
	vmovdqu64 ymm30, YMMWORD PTR [r10+184]
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3680]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4032]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm0, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm0, ymm23, ymm29, 216
	vpternlogq ymm0, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3712]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4064]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm1, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm1, ymm23, ymm29, 216
	vpternlogq ymm1, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3744]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4096]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm2, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm2, ymm23, ymm29, 216
	vpternlogq ymm2, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3776]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4128]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm3, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm3, ymm23, ymm29, 216
	vpternlogq ymm3, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3808]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4160]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm4, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm4, ymm23, ymm29, 216
	vpternlogq ymm4, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3840]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4192]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm5, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm5, ymm23, ymm29, 216
	vpternlogq ymm5, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3872]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4224]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm6, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm6, ymm23, ymm29, 216
	vpternlogq ymm6, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3904]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4256]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm7, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm7, ymm23, ymm29, 216
	vpternlogq ymm7, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3936]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4288]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm8, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm8, ymm23, ymm29, 216
	vpternlogq ymm8, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+3968]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4320]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm9, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm9, ymm23, ymm29, 216
	vpternlogq ymm9, ymm26, ymm30, 216
	vmovdqu64 ymm22, YMMWORD PTR [rdi+4000]
	vpermq ymm22, ymm22, 170
	vpxorq ymm23, ymm23, ymm23
	vpsubq ymm23, ymm23, ymm22
	vpaddq ymm23, ymm23, ymm23
	vmovdqu64 ymm24, YMMWORD PTR [rdi+4352]
	vpermq ymm25, ymm24, 255
	vpermq ymm26, ymm24, 85
	vpsubq ymm10, ymm25, ymm26
	vpaddq ymm26, ymm26, ymm26
	vpternlogq ymm10, ymm23, ymm29, 216
	vpternlogq ymm10, ymm26, ymm30, 216
	call {vg_p521_words_ifma}
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	mov r12, rsi
	mov esi, 1072
	mov edx, 1072
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1072
	mov edx, 1072
	mov ecx, 1216
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1704
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1704
	mov ecx, 1216
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 280
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 864
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	movabs rax, 8589934592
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
	mov r12, rsi
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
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
	mov rbp, rax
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
	and rdx, rbp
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
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdh_p521:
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
	call {vg_p521_bits_p}
	call {vg_p521_bits_n}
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
	mov r12, rsi
	mov esi, 1720
	mov edx, 1504
	mov ecx, 2800
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1576
	mov ecx, 3160
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1648
	mov ecx, 424
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1504
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2008
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1288
	mov edx, 1288
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1432
	mov edx, 2944
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 144
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -504
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1360
	mov edx, 2944
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, -72
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 360
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -360
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 432
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -432
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 72
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1720
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 144
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1720
	mov r12, rsi
	mov esi, 1792
	mov edx, 2008
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1720
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 1288
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1432
	mov edx, 2008
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1936
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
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
	cmp rbx, 6
	je 23f
	cmp rbx, 5
	je 25f
	cmp rbx, 4
	je 27f
	cmp rbx, 3
	je 29f
	cmp rbx, 2
	je 211f
	cmp rbx, 1
	je 213f
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+7624], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+7632], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+7640], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7648], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7656], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7664], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7672], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7680], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7688], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7696], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7704], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7712], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7720], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7728], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7736], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7744], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7752], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7760], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+7768], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+7776], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+7784], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7792], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7800], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7808], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7816], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7824], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7832], rax
	jmp 214f
213:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+7408], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+7416], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+7424], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7432], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7440], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7448], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7456], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7464], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7472], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7480], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7488], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7496], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7504], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7512], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7520], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7528], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7536], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7544], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+7552], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+7560], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+7568], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7576], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7584], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7592], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7600], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7608], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7616], rax
214:
	jmp 212f
211:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+7192], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+7200], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+7208], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7216], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7224], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7232], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7240], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7248], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7256], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7264], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7272], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7280], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7288], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7296], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7304], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7312], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7320], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7328], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+7336], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+7344], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+7352], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7360], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7368], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7376], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7384], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7392], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7400], rax
212:
	jmp 210f
29:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+6976], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+6984], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+6992], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7000], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7008], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7016], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7024], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7032], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7040], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7048], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7056], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7064], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7072], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7080], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7088], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7096], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7104], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7112], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+7120], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+7128], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+7136], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7144], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7152], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7160], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7168], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7176], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7184], rax
210:
	jmp 28f
27:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+6760], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+6768], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+6776], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+6784], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+6792], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+6800], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+6808], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+6816], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+6824], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6832], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6840], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6848], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6856], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6864], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6872], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6880], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6888], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6896], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+6904], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+6912], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+6920], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+6928], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+6936], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+6944], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+6952], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+6960], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+6968], rax
28:
	jmp 26f
25:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+6544], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+6552], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+6560], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+6568], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+6576], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+6584], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+6592], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+6600], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+6608], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6616], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6624], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6632], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6640], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6648], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6656], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6664], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6672], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6680], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+6688], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+6696], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+6704], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+6712], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+6720], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+6728], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+6736], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+6744], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+6752], rax
26:
	jmp 24f
23:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+6328], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+6336], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+6344], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+6352], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+6360], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+6368], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+6376], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+6384], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+6392], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6400], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6408], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6416], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6424], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6432], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6440], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6448], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6456], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6464], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+6472], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+6480], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+6488], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+6496], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+6504], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+6512], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+6520], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+6528], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+6536], rax
24:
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
	mov rax, QWORD PTR [rdi+6472]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6480]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6488]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6496]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6504]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6512]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6520]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6528]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6536]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1720
	mov edx, 1432
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6688]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6696]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6704]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6712]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6720]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6728]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6736]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6744]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6752]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1792
	mov edx, 1720
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6904]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6912]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6920]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6928]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6936]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6944]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6952]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6960]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6968]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1864
	mov edx, 1792
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7120]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7128]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7136]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7144]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7152]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7160]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7168]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7176]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7184]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1936
	mov edx, 1864
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7336]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7344]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7352]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7360]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7368]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7376]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7384]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7392]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7400]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 2008
	mov edx, 1936
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7552]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7560]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7568]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7576]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7584]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7592]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7600]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7608]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7616]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 2080
	mov edx, 2008
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7768]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7776]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7784]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7792]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7800]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7808]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7816]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7824]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7832]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1216
	mov edx, 2080
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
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
	movabs rax, 8589934592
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
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 2080
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7768]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7776]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7784]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7792]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7800]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7808]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7816]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7824]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7832]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7624]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7632]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7640]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7648]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7656]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7664]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7672]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7680]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7688]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7624], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7632], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7640], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7648], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7656], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7664], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7672], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7680], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7688], rax
	mov rax, QWORD PTR [rdi+7696]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7704]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7712]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7720]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7728]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7736]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7744]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7752]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7760]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7696], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7704], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7712], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7720], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7728], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7736], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7744], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7752], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7760], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7552]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7560]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7568]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7576]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7584]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7592]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7600]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7608]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7616]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7408]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7416]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7424]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7432]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7440]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7448]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7456]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7464]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7472]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7408], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7416], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7424], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7432], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7440], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7448], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7456], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7464], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7472], rax
	mov rax, QWORD PTR [rdi+7480]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7488]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7496]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7504]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7512]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7520]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7528]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7536]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7544]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7480], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7488], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7496], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7504], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7512], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7520], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7528], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7536], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7544], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7336]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7344]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7352]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7360]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7368]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7376]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7384]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7392]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7400]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7192]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7200]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7208]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7216]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7224]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7232]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7240]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7248]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7256]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7192], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7200], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7208], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7216], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7224], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7232], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7240], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7248], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7256], rax
	mov rax, QWORD PTR [rdi+7264]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7272]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7280]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7288]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7296]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7304]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7312]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7320]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7328]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7264], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7272], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7280], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7288], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7296], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7304], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7312], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7320], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7328], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7120]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7128]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7136]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7144]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7152]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7160]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7168]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7176]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7184]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6976]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6984]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6992]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7000]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7008]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7016]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7024]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7032]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7040]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6976], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6984], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6992], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7000], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7008], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7016], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7024], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7032], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7040], rax
	mov rax, QWORD PTR [rdi+7048]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7056]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7064]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7072]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7080]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7088]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7096]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7104]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7112]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7048], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7056], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7064], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7072], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7080], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7088], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7096], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7104], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7112], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6904]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6912]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6920]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6928]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6936]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6944]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6952]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6960]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6968]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6760]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6768]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6776]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6784]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6792]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6800]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6808]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6816]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6824]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6760], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6768], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6776], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6784], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6792], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6800], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6808], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6816], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6824], rax
	mov rax, QWORD PTR [rdi+6832]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6840]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6848]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6856]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6864]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6872]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6880]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6888]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6896]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6832], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6840], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6848], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6856], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6864], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6872], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6880], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6888], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6896], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6688]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6696]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6704]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6712]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6720]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6728]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6736]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6744]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6752]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6544]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6552]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6560]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6568]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6576]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6584]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6592]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6600]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6608]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6544], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6552], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6560], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6568], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6576], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6584], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6592], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6600], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6608], rax
	mov rax, QWORD PTR [rdi+6616]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6624]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6632]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6640]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6648]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6656]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6664]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6672]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6680]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6616], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6624], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6632], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6640], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6648], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6656], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6664], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6672], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6680], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6472]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6480]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6488]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6496]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6504]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6512]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6520]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6528]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6536]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6328]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6336]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6344]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6352]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6360]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6368]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6376]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6384]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6392]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6328], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6336], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6344], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6352], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6360], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6368], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6376], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6384], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6392], rax
	mov rax, QWORD PTR [rdi+6400]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6408]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6416]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6424]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6432]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6440]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6448]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6456]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6464]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6400], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6408], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6416], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6424], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6432], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6440], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6448], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6456], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6464], rax
	mov rax, QWORD PTR [rdi+6112]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6120]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6128]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6136]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6144]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6152]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6160]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6168]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6176]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1504
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6112], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6120], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6128], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6136], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6144], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6152], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6160], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6168], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6176], rax
	mov rax, QWORD PTR [rdi+6184]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6192]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6200]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6208]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6216]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6224]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6232]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6240]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6248]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1504
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6184], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6192], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6200], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6208], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6216], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6224], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6232], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6240], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6248], rax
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
215:
	sub rbx, 1
	add rbx, 8192
216:
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 216
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1144
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	mov r12, rsi
	mov esi, 1792
	mov edx, 1144
	mov ecx, 1144
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1072
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, -648
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	mov r12, rsi
	mov esi, 1432
	mov edx, 1432
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 360
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -360
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1792
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 288
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -288
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	mov r12, rsi
	mov esi, 1360
	mov edx, 1936
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 432
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -432
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1720
	mov edx, 1432
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 432
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 216
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 432
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -648
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	mov r12, rsi
	mov esi, 1792
	mov edx, 1360
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 1072
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1288
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, -864
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 864
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	mov r12, rsi
	mov esi, 1072
	mov edx, 1936
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	add rdi, 1216
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 576
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -576
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 792
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	mov r12, rsi
	mov esi, 1792
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 792
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1216
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -792
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 72
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 0
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	mov r12, rsi
	mov esi, 1144
	mov edx, 1936
	mov ecx, 1144
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1144
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 648
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	sub rbx, 4096
	cmp rbx, 4096
	jae 216b
	test rbx, rbx
	je 217f
	call {vg_p521_win_entry}
	add rdi, 280
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 1296
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2224
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+5323]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+1576]
	mov rdx, QWORD PTR [rdi+2224]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+1584]
	mov rdx, QWORD PTR [rdi+2232]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+1592]
	mov rdx, QWORD PTR [rdi+2240]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1592], rax
	mov rax, QWORD PTR [rdi+1600]
	mov rdx, QWORD PTR [rdi+2248]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1600], rax
	mov rax, QWORD PTR [rdi+1608]
	mov rdx, QWORD PTR [rdi+2256]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1608], rax
	mov rax, QWORD PTR [rdi+1616]
	mov rdx, QWORD PTR [rdi+2264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1616], rax
	mov rax, QWORD PTR [rdi+1624]
	mov rdx, QWORD PTR [rdi+2272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1624], rax
	mov rax, QWORD PTR [rdi+1632]
	mov rdx, QWORD PTR [rdi+2280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1632], rax
	mov rax, QWORD PTR [rdi+1640]
	mov rdx, QWORD PTR [rdi+2288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1640], rax
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1504
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1216
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1576
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	mov r12, rsi
	mov esi, 1936
	mov edx, 1792
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2008
	mov edx, 1792
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1936
	mov edx, 1072
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1288
	mov edx, 1864
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 720
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 144
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 792
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -648
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1936
	mov r12, rsi
	mov esi, 1936
	mov edx, 1864
	mov ecx, 1936
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2008
	mov edx, 1144
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1936
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1432
	mov edx, 1216
	mov ecx, 1792
	call {vg_p521_mul_mod_p}
	mov rsi, r12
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
217:
	test rbx, rbx
	jne 215b
	mov r12, rsi
	mov esi, 1288
	mov edx, 1072
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1432
	mov edx, 1720
	mov ecx, 1216
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1144
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	add rdi, 280
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 1296
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2224
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+5323]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+1576]
	mov rdx, QWORD PTR [rdi+2224]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+1584]
	mov rdx, QWORD PTR [rdi+2232]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+1592]
	mov rdx, QWORD PTR [rdi+2240]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1592], rax
	mov rax, QWORD PTR [rdi+1600]
	mov rdx, QWORD PTR [rdi+2248]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1600], rax
	mov rax, QWORD PTR [rdi+1608]
	mov rdx, QWORD PTR [rdi+2256]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1608], rax
	mov rax, QWORD PTR [rdi+1616]
	mov rdx, QWORD PTR [rdi+2264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1616], rax
	mov rax, QWORD PTR [rdi+1624]
	mov rdx, QWORD PTR [rdi+2272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1624], rax
	mov rax, QWORD PTR [rdi+1632]
	mov rdx, QWORD PTR [rdi+2280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1632], rax
	mov rax, QWORD PTR [rdi+1640]
	mov rdx, QWORD PTR [rdi+2288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1640], rax
	mov r12, rsi
	mov esi, 1720
	mov edx, 1072
	mov ecx, 1504
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1144
	mov ecx, 1576
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1216
	mov ecx, 1648
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2008
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 2008
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1288
	mov edx, 1288
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1432
	mov edx, 2944
	mov ecx, 1864
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 144
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -504
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1360
	mov edx, 2944
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, -72
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 360
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -360
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 432
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -432
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 72
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1720
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 144
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1720
	mov r12, rsi
	mov esi, 1792
	mov edx, 2008
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1720
	mov ecx, 1360
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 1288
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1432
	mov edx, 2008
	mov ecx, 1432
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1936
	mov ecx, 1720
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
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
	movabs rax, 8589934592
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
	mov r12, rsi
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p}
	mov rsi, r12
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
	mov rbp, rax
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
	and rdx, rbp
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
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6

vg_ecdh_p521_adx:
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
	call {vg_p521_bits_p}
	call {vg_p521_bits_n}
	call {vg_p521_peer}
	call {vg_p521_check_point_adx}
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
	mov r12, rsi
	mov esi, 1720
	mov edx, 1504
	mov ecx, 2800
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1576
	mov ecx, 3160
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1648
	mov ecx, 424
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1504
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2008
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 2008
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1288
	mov edx, 1288
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1432
	mov edx, 2944
	mov ecx, 1864
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 144
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -504
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1360
	mov edx, 2944
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, -72
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 360
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -360
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 432
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -432
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 72
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1720
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 144
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1720
	mov r12, rsi
	mov esi, 1792
	mov edx, 2008
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1720
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 1288
	mov ecx, 1432
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1432
	mov edx, 2008
	mov ecx, 1432
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1936
	mov ecx, 1720
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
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
	cmp rbx, 6
	je 23f
	cmp rbx, 5
	je 25f
	cmp rbx, 4
	je 27f
	cmp rbx, 3
	je 29f
	cmp rbx, 2
	je 211f
	cmp rbx, 1
	je 213f
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+7624], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+7632], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+7640], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7648], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7656], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7664], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7672], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7680], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7688], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7696], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7704], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7712], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7720], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7728], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7736], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7744], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7752], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7760], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+7768], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+7776], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+7784], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7792], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7800], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7808], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7816], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7824], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7832], rax
	jmp 214f
213:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+7408], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+7416], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+7424], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7432], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7440], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7448], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7456], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7464], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7472], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7480], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7488], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7496], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7504], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7512], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7520], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7528], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7536], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7544], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+7552], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+7560], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+7568], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7576], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7584], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7592], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7600], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7608], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7616], rax
214:
	jmp 212f
211:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+7192], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+7200], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+7208], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7216], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7224], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7232], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7240], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7248], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7256], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7264], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7272], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7280], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7288], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7296], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7304], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7312], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7320], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7328], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+7336], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+7344], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+7352], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7360], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7368], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7376], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7384], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7392], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7400], rax
212:
	jmp 210f
29:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+6976], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+6984], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+6992], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+7000], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+7008], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+7016], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+7024], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+7032], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+7040], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7048], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7056], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7064], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7072], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7080], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7088], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7096], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7104], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7112], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+7120], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+7128], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+7136], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+7144], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+7152], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+7160], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+7168], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+7176], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+7184], rax
210:
	jmp 28f
27:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+6760], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+6768], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+6776], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+6784], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+6792], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+6800], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+6808], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+6816], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+6824], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6832], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6840], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6848], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6856], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6864], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6872], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6880], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6888], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6896], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+6904], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+6912], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+6920], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+6928], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+6936], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+6944], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+6952], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+6960], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+6968], rax
28:
	jmp 26f
25:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+6544], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+6552], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+6560], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+6568], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+6576], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+6584], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+6592], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+6600], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+6608], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6616], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6624], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6632], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6640], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6648], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6656], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6664], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6672], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6680], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+6688], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+6696], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+6704], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+6712], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+6720], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+6728], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+6736], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+6744], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+6752], rax
26:
	jmp 24f
23:
	mov rax, QWORD PTR [rdi+1288]
	mov QWORD PTR [rdi+6328], rax
	mov rax, QWORD PTR [rdi+1296]
	mov QWORD PTR [rdi+6336], rax
	mov rax, QWORD PTR [rdi+1304]
	mov QWORD PTR [rdi+6344], rax
	mov rax, QWORD PTR [rdi+1312]
	mov QWORD PTR [rdi+6352], rax
	mov rax, QWORD PTR [rdi+1320]
	mov QWORD PTR [rdi+6360], rax
	mov rax, QWORD PTR [rdi+1328]
	mov QWORD PTR [rdi+6368], rax
	mov rax, QWORD PTR [rdi+1336]
	mov QWORD PTR [rdi+6376], rax
	mov rax, QWORD PTR [rdi+1344]
	mov QWORD PTR [rdi+6384], rax
	mov rax, QWORD PTR [rdi+1352]
	mov QWORD PTR [rdi+6392], rax
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6400], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6408], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6416], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6424], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6432], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6440], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6448], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6456], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6464], rax
	mov rax, QWORD PTR [rdi+1432]
	mov QWORD PTR [rdi+6472], rax
	mov rax, QWORD PTR [rdi+1440]
	mov QWORD PTR [rdi+6480], rax
	mov rax, QWORD PTR [rdi+1448]
	mov QWORD PTR [rdi+6488], rax
	mov rax, QWORD PTR [rdi+1456]
	mov QWORD PTR [rdi+6496], rax
	mov rax, QWORD PTR [rdi+1464]
	mov QWORD PTR [rdi+6504], rax
	mov rax, QWORD PTR [rdi+1472]
	mov QWORD PTR [rdi+6512], rax
	mov rax, QWORD PTR [rdi+1480]
	mov QWORD PTR [rdi+6520], rax
	mov rax, QWORD PTR [rdi+1488]
	mov QWORD PTR [rdi+6528], rax
	mov rax, QWORD PTR [rdi+1496]
	mov QWORD PTR [rdi+6536], rax
24:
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
	mov rax, QWORD PTR [rdi+6472]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6480]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6488]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6496]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6504]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6512]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6520]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6528]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6536]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1720
	mov edx, 1432
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6688]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6696]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6704]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6712]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6720]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6728]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6736]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6744]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6752]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1792
	mov edx, 1720
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6904]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6912]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6920]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6928]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6936]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6944]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6952]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6960]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6968]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1864
	mov edx, 1792
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7120]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7128]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7136]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7144]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7152]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7160]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7168]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7176]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7184]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1936
	mov edx, 1864
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7336]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7344]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7352]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7360]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7368]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7376]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7384]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7392]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7400]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 2008
	mov edx, 1936
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7552]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7560]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7568]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7576]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7584]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7592]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7600]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7608]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7616]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 2080
	mov edx, 2008
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7768]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7776]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7784]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7792]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7800]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7808]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7816]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7824]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7832]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1216
	mov edx, 2080
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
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
	movabs rax, 8589934592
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
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 2080
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7768]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7776]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7784]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7792]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7800]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7808]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7816]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7824]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7832]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7624]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7632]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7640]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7648]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7656]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7664]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7672]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7680]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7688]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7624], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7632], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7640], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7648], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7656], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7664], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7672], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7680], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7688], rax
	mov rax, QWORD PTR [rdi+7696]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7704]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7712]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7720]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7728]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7736]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7744]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7752]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7760]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7696], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7704], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7712], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7720], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7728], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7736], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7744], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7752], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7760], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 2008
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7552]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7560]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7568]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7576]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7584]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7592]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7600]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7608]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7616]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7408]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7416]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7424]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7432]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7440]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7448]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7456]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7464]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7472]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7408], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7416], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7424], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7432], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7440], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7448], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7456], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7464], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7472], rax
	mov rax, QWORD PTR [rdi+7480]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7488]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7496]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7504]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7512]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7520]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7528]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7536]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7544]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7480], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7488], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7496], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7504], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7512], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7520], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7528], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7536], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7544], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1936
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7336]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7344]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7352]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7360]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7368]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7376]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7384]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7392]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7400]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7192]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7200]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7208]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7216]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7224]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7232]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7240]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7248]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7256]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7192], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7200], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7208], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7216], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7224], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7232], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7240], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7248], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7256], rax
	mov rax, QWORD PTR [rdi+7264]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7272]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7280]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7288]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7296]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7304]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7312]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7320]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7328]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7264], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7272], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7280], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7288], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7296], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7304], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7312], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7320], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7328], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1864
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+7120]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7128]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7136]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7144]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7152]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7160]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7168]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7176]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7184]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6976]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6984]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6992]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7000]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7008]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7016]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7024]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7032]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7040]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6976], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6984], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6992], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7000], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7008], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7016], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7024], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7032], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7040], rax
	mov rax, QWORD PTR [rdi+7048]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+7056]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+7064]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+7072]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+7080]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+7088]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+7096]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+7104]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+7112]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+7048], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+7056], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+7064], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+7072], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+7080], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+7088], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+7096], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+7104], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+7112], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1792
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6904]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6912]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6920]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6928]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6936]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6944]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6952]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6960]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6968]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6760]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6768]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6776]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6784]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6792]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6800]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6808]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6816]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6824]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6760], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6768], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6776], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6784], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6792], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6800], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6808], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6816], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6824], rax
	mov rax, QWORD PTR [rdi+6832]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6840]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6848]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6856]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6864]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6872]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6880]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6888]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6896]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6832], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6840], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6848], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6856], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6864], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6872], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6880], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6888], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6896], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1720
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6688]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6696]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6704]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6712]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6720]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6728]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6736]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6744]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6752]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6544]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6552]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6560]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6568]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6576]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6584]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6592]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6600]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6608]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6544], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6552], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6560], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6568], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6576], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6584], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6592], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6600], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6608], rax
	mov rax, QWORD PTR [rdi+6616]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6624]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6632]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6640]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6648]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6656]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6664]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6672]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6680]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6616], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6624], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6632], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6640], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6648], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6656], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6664], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6672], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6680], rax
	mov r12, rsi
	mov esi, 1288
	mov edx, 1504
	mov ecx, 1432
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6472]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6480]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6488]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6496]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6504]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6512]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6520]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6528]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6536]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1504
	mov edx, 1504
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+6328]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6336]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6344]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6352]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6360]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6368]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6376]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6384]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6392]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6328], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6336], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6344], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6352], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6360], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6368], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6376], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6384], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6392], rax
	mov rax, QWORD PTR [rdi+6400]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6408]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6416]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6424]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6432]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6440]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6448]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6456]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6464]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6400], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6408], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6416], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6424], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6432], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6440], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6448], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6456], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6464], rax
	mov rax, QWORD PTR [rdi+6112]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6120]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6128]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6136]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6144]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6152]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6160]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6168]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6176]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1504
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6112], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6120], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6128], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6136], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6144], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6152], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6160], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6168], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6176], rax
	mov rax, QWORD PTR [rdi+6184]
	mov QWORD PTR [rdi+1360], rax
	mov rax, QWORD PTR [rdi+6192]
	mov QWORD PTR [rdi+1368], rax
	mov rax, QWORD PTR [rdi+6200]
	mov QWORD PTR [rdi+1376], rax
	mov rax, QWORD PTR [rdi+6208]
	mov QWORD PTR [rdi+1384], rax
	mov rax, QWORD PTR [rdi+6216]
	mov QWORD PTR [rdi+1392], rax
	mov rax, QWORD PTR [rdi+6224]
	mov QWORD PTR [rdi+1400], rax
	mov rax, QWORD PTR [rdi+6232]
	mov QWORD PTR [rdi+1408], rax
	mov rax, QWORD PTR [rdi+6240]
	mov QWORD PTR [rdi+1416], rax
	mov rax, QWORD PTR [rdi+6248]
	mov QWORD PTR [rdi+1424], rax
	mov r12, rsi
	mov esi, 1360
	mov edx, 1360
	mov ecx, 1504
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov rax, QWORD PTR [rdi+1360]
	mov QWORD PTR [rdi+6184], rax
	mov rax, QWORD PTR [rdi+1368]
	mov QWORD PTR [rdi+6192], rax
	mov rax, QWORD PTR [rdi+1376]
	mov QWORD PTR [rdi+6200], rax
	mov rax, QWORD PTR [rdi+1384]
	mov QWORD PTR [rdi+6208], rax
	mov rax, QWORD PTR [rdi+1392]
	mov QWORD PTR [rdi+6216], rax
	mov rax, QWORD PTR [rdi+1400]
	mov QWORD PTR [rdi+6224], rax
	mov rax, QWORD PTR [rdi+1408]
	mov QWORD PTR [rdi+6232], rax
	mov rax, QWORD PTR [rdi+1416]
	mov QWORD PTR [rdi+6240], rax
	mov rax, QWORD PTR [rdi+1424]
	mov QWORD PTR [rdi+6248], rax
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
215:
	sub rbx, 1
	mov rbp, QWORD PTR [rdi+1144]
	mov r8, QWORD PTR [rdi+1152]
	mov r9, QWORD PTR [rdi+1160]
	mov r10, QWORD PTR [rdi+1168]
	mov r11, QWORD PTR [rdi+1176]
	mov r12, QWORD PTR [rdi+1184]
	mov r13, QWORD PTR [rdi+1192]
	mov r14, QWORD PTR [rdi+1200]
	mov r15, QWORD PTR [rdi+1208]
	add rbp, QWORD PTR [rdi+1144]
	adc r8, QWORD PTR [rdi+1152]
	adc r9, QWORD PTR [rdi+1160]
	adc r10, QWORD PTR [rdi+1168]
	adc r11, QWORD PTR [rdi+1176]
	adc r12, QWORD PTR [rdi+1184]
	adc r13, QWORD PTR [rdi+1192]
	adc r14, QWORD PTR [rdi+1200]
	adc r15, QWORD PTR [rdi+1208]
	mov QWORD PTR [rdi+1144], rbp
	mov QWORD PTR [rdi+1152], r8
	mov QWORD PTR [rdi+1160], r9
	mov QWORD PTR [rdi+1168], r10
	mov QWORD PTR [rdi+1176], r11
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	add rbx, 8192
216:
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1216
	call {vg_p521_win_sqr_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq rbx, xmm7
	mov rbp, QWORD PTR [rdi+1720]
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1072]
	adc r8, QWORD PTR [rdi+1080]
	adc r9, QWORD PTR [rdi+1088]
	adc r10, QWORD PTR [rdi+1096]
	adc r11, QWORD PTR [rdi+1104]
	adc r12, QWORD PTR [rdi+1112]
	adc r13, QWORD PTR [rdi+1120]
	adc r14, QWORD PTR [rdi+1128]
	adc r15, QWORD PTR [rdi+1136]
	add r15, 512
	mov QWORD PTR [rdi+1792], rbp
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov QWORD PTR [rdi+1824], r11
	mov QWORD PTR [rdi+1832], r12
	mov QWORD PTR [rdi+1840], r13
	mov QWORD PTR [rdi+1848], r14
	mov QWORD PTR [rdi+1856], r15
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1144
	mov rbx, rdi
	add rbx, 1216
	call {vg_p521_win_mul_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1216], rbp
	mov QWORD PTR [rdi+1224], r8
	mov QWORD PTR [rdi+1232], r9
	mov QWORD PTR [rdi+1240], r10
	mov QWORD PTR [rdi+1248], r11
	mov QWORD PTR [rdi+1256], r12
	mov QWORD PTR [rdi+1264], r13
	mov QWORD PTR [rdi+1272], r14
	mov QWORD PTR [rdi+1280], r15
	movq rbx, xmm7
	movq rsi, xmm6
	mov rbp, QWORD PTR [rdi+1072]
	mov r8, QWORD PTR [rdi+1080]
	mov r9, QWORD PTR [rdi+1088]
	mov r10, QWORD PTR [rdi+1096]
	mov r11, QWORD PTR [rdi+1104]
	mov r12, QWORD PTR [rdi+1112]
	mov r13, QWORD PTR [rdi+1120]
	mov r14, QWORD PTR [rdi+1128]
	mov r15, QWORD PTR [rdi+1136]
	add rbp, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1792
	mov rbx, rdi
	add rbx, 1720
	call {vg_p521_win_mul_adx}
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq rbx, xmm7
	movq rsi, xmm6
	mov rbp, QWORD PTR [rdi+1720]
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	add rbp, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1144
	call {vg_p521_win_sqr_adx}
	mov QWORD PTR [rdi+1792], rbp
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov QWORD PTR [rdi+1824], r11
	mov QWORD PTR [rdi+1832], r12
	mov QWORD PTR [rdi+1840], r13
	mov QWORD PTR [rdi+1848], r14
	mov QWORD PTR [rdi+1856], r15
	movq rbx, xmm7
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1072
	mov rbx, rdi
	add rbx, 1792
	call {vg_p521_win_mul_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1864], rbp
	mov QWORD PTR [rdi+1872], r8
	mov QWORD PTR [rdi+1880], r9
	mov QWORD PTR [rdi+1888], r10
	mov QWORD PTR [rdi+1896], r11
	mov QWORD PTR [rdi+1904], r12
	mov QWORD PTR [rdi+1912], r13
	mov QWORD PTR [rdi+1920], r14
	mov QWORD PTR [rdi+1928], r15
	movq rbx, xmm7
	movq rsi, xmm6
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1720
	call {vg_p521_win_sqr_adx}
	mov QWORD PTR [rdi+1936], rbp
	mov QWORD PTR [rdi+1944], r8
	mov QWORD PTR [rdi+1952], r9
	mov QWORD PTR [rdi+1960], r10
	mov QWORD PTR [rdi+1968], r11
	mov QWORD PTR [rdi+1976], r12
	mov QWORD PTR [rdi+1984], r13
	mov QWORD PTR [rdi+1992], r14
	mov QWORD PTR [rdi+2000], r15
	movq rbx, xmm7
	mov rbp, QWORD PTR [rdi+1864]
	mov r8, QWORD PTR [rdi+1872]
	mov r9, QWORD PTR [rdi+1880]
	mov r10, QWORD PTR [rdi+1888]
	mov r11, QWORD PTR [rdi+1896]
	mov r12, QWORD PTR [rdi+1904]
	mov r13, QWORD PTR [rdi+1912]
	mov r14, QWORD PTR [rdi+1920]
	mov r15, QWORD PTR [rdi+1928]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	add rbp, QWORD PTR [rdi+1936]
	adc r8, QWORD PTR [rdi+1944]
	adc r9, QWORD PTR [rdi+1952]
	adc r10, QWORD PTR [rdi+1960]
	adc r11, QWORD PTR [rdi+1968]
	adc r12, QWORD PTR [rdi+1976]
	adc r13, QWORD PTR [rdi+1984]
	adc r14, QWORD PTR [rdi+1992]
	adc r15, QWORD PTR [rdi+2000]
	add r15, 1024
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	mov QWORD PTR [rdi+1072], rbp
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov QWORD PTR [rdi+1104], r11
	mov QWORD PTR [rdi+1112], r12
	mov QWORD PTR [rdi+1120], r13
	mov QWORD PTR [rdi+1128], r14
	mov QWORD PTR [rdi+1136], r15
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1792
	call {vg_p521_win_sqr_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1792], rbp
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov QWORD PTR [rdi+1824], r11
	mov QWORD PTR [rdi+1832], r12
	mov QWORD PTR [rdi+1840], r13
	mov QWORD PTR [rdi+1848], r14
	mov QWORD PTR [rdi+1856], r15
	movq rbx, xmm7
	mov rbp, QWORD PTR [rdi+1072]
	mov r8, QWORD PTR [rdi+1080]
	mov r9, QWORD PTR [rdi+1088]
	mov r10, QWORD PTR [rdi+1096]
	mov r11, QWORD PTR [rdi+1104]
	mov r12, QWORD PTR [rdi+1112]
	mov r13, QWORD PTR [rdi+1120]
	mov r14, QWORD PTR [rdi+1128]
	mov r15, QWORD PTR [rdi+1136]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1864]
	adc r8, QWORD PTR [rdi+1872]
	adc r9, QWORD PTR [rdi+1880]
	adc r10, QWORD PTR [rdi+1888]
	adc r11, QWORD PTR [rdi+1896]
	adc r12, QWORD PTR [rdi+1904]
	adc r13, QWORD PTR [rdi+1912]
	adc r14, QWORD PTR [rdi+1920]
	adc r15, QWORD PTR [rdi+1928]
	add r15, 512
	mov QWORD PTR [rdi+1864], rbp
	mov QWORD PTR [rdi+1872], r8
	mov QWORD PTR [rdi+1880], r9
	mov QWORD PTR [rdi+1888], r10
	mov QWORD PTR [rdi+1896], r11
	mov QWORD PTR [rdi+1904], r12
	mov QWORD PTR [rdi+1912], r13
	mov QWORD PTR [rdi+1920], r14
	mov QWORD PTR [rdi+1928], r15
	mov rbp, QWORD PTR [rdi+1720]
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	add rbp, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1720
	mov rbx, rdi
	add rbx, 1864
	call {vg_p521_win_mul_adx}
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq rbx, xmm7
	movq rsi, xmm6
	mov rbp, QWORD PTR [rdi+1792]
	mov r8, QWORD PTR [rdi+1800]
	mov r9, QWORD PTR [rdi+1808]
	mov r10, QWORD PTR [rdi+1816]
	mov r11, QWORD PTR [rdi+1824]
	mov r12, QWORD PTR [rdi+1832]
	mov r13, QWORD PTR [rdi+1840]
	mov r14, QWORD PTR [rdi+1848]
	mov r15, QWORD PTR [rdi+1856]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	add r15, 512
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	mov QWORD PTR [rdi+1144], rbp
	mov QWORD PTR [rdi+1152], r8
	mov QWORD PTR [rdi+1160], r9
	mov QWORD PTR [rdi+1168], r10
	mov QWORD PTR [rdi+1176], r11
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1216
	call {vg_p521_win_sqr_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq rbx, xmm7
	mov rbp, QWORD PTR [rdi+1720]
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1072]
	adc r8, QWORD PTR [rdi+1080]
	adc r9, QWORD PTR [rdi+1088]
	adc r10, QWORD PTR [rdi+1096]
	adc r11, QWORD PTR [rdi+1104]
	adc r12, QWORD PTR [rdi+1112]
	adc r13, QWORD PTR [rdi+1120]
	adc r14, QWORD PTR [rdi+1128]
	adc r15, QWORD PTR [rdi+1136]
	add r15, 512
	mov QWORD PTR [rdi+1792], rbp
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov QWORD PTR [rdi+1824], r11
	mov QWORD PTR [rdi+1832], r12
	mov QWORD PTR [rdi+1840], r13
	mov QWORD PTR [rdi+1848], r14
	mov QWORD PTR [rdi+1856], r15
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1144
	mov rbx, rdi
	add rbx, 1216
	call {vg_p521_win_mul_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1216], rbp
	mov QWORD PTR [rdi+1224], r8
	mov QWORD PTR [rdi+1232], r9
	mov QWORD PTR [rdi+1240], r10
	mov QWORD PTR [rdi+1248], r11
	mov QWORD PTR [rdi+1256], r12
	mov QWORD PTR [rdi+1264], r13
	mov QWORD PTR [rdi+1272], r14
	mov QWORD PTR [rdi+1280], r15
	movq rbx, xmm7
	movq rsi, xmm6
	mov rbp, QWORD PTR [rdi+1072]
	mov r8, QWORD PTR [rdi+1080]
	mov r9, QWORD PTR [rdi+1088]
	mov r10, QWORD PTR [rdi+1096]
	mov r11, QWORD PTR [rdi+1104]
	mov r12, QWORD PTR [rdi+1112]
	mov r13, QWORD PTR [rdi+1120]
	mov r14, QWORD PTR [rdi+1128]
	mov r15, QWORD PTR [rdi+1136]
	add rbp, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1792
	mov rbx, rdi
	add rbx, 1720
	call {vg_p521_win_mul_adx}
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq rbx, xmm7
	movq rsi, xmm6
	mov rbp, QWORD PTR [rdi+1720]
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	add rbp, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1144
	call {vg_p521_win_sqr_adx}
	mov QWORD PTR [rdi+1792], rbp
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov QWORD PTR [rdi+1824], r11
	mov QWORD PTR [rdi+1832], r12
	mov QWORD PTR [rdi+1840], r13
	mov QWORD PTR [rdi+1848], r14
	mov QWORD PTR [rdi+1856], r15
	movq rbx, xmm7
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1072
	mov rbx, rdi
	add rbx, 1792
	call {vg_p521_win_mul_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1864], rbp
	mov QWORD PTR [rdi+1872], r8
	mov QWORD PTR [rdi+1880], r9
	mov QWORD PTR [rdi+1888], r10
	mov QWORD PTR [rdi+1896], r11
	mov QWORD PTR [rdi+1904], r12
	mov QWORD PTR [rdi+1912], r13
	mov QWORD PTR [rdi+1920], r14
	mov QWORD PTR [rdi+1928], r15
	movq rbx, xmm7
	movq rsi, xmm6
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1720
	call {vg_p521_win_sqr_adx}
	mov QWORD PTR [rdi+1936], rbp
	mov QWORD PTR [rdi+1944], r8
	mov QWORD PTR [rdi+1952], r9
	mov QWORD PTR [rdi+1960], r10
	mov QWORD PTR [rdi+1968], r11
	mov QWORD PTR [rdi+1976], r12
	mov QWORD PTR [rdi+1984], r13
	mov QWORD PTR [rdi+1992], r14
	mov QWORD PTR [rdi+2000], r15
	movq rbx, xmm7
	mov rbp, QWORD PTR [rdi+1864]
	mov r8, QWORD PTR [rdi+1872]
	mov r9, QWORD PTR [rdi+1880]
	mov r10, QWORD PTR [rdi+1888]
	mov r11, QWORD PTR [rdi+1896]
	mov r12, QWORD PTR [rdi+1904]
	mov r13, QWORD PTR [rdi+1912]
	mov r14, QWORD PTR [rdi+1920]
	mov r15, QWORD PTR [rdi+1928]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	add rbp, QWORD PTR [rdi+1936]
	adc r8, QWORD PTR [rdi+1944]
	adc r9, QWORD PTR [rdi+1952]
	adc r10, QWORD PTR [rdi+1960]
	adc r11, QWORD PTR [rdi+1968]
	adc r12, QWORD PTR [rdi+1976]
	adc r13, QWORD PTR [rdi+1984]
	adc r14, QWORD PTR [rdi+1992]
	adc r15, QWORD PTR [rdi+2000]
	add r15, 1024
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	mov QWORD PTR [rdi+1072], rbp
	mov QWORD PTR [rdi+1080], r8
	mov QWORD PTR [rdi+1088], r9
	mov QWORD PTR [rdi+1096], r10
	mov QWORD PTR [rdi+1104], r11
	mov QWORD PTR [rdi+1112], r12
	mov QWORD PTR [rdi+1120], r13
	mov QWORD PTR [rdi+1128], r14
	mov QWORD PTR [rdi+1136], r15
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1792
	call {vg_p521_win_sqr_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1792], rbp
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov QWORD PTR [rdi+1824], r11
	mov QWORD PTR [rdi+1832], r12
	mov QWORD PTR [rdi+1840], r13
	mov QWORD PTR [rdi+1848], r14
	mov QWORD PTR [rdi+1856], r15
	movq rbx, xmm7
	mov rbp, QWORD PTR [rdi+1072]
	mov r8, QWORD PTR [rdi+1080]
	mov r9, QWORD PTR [rdi+1088]
	mov r10, QWORD PTR [rdi+1096]
	mov r11, QWORD PTR [rdi+1104]
	mov r12, QWORD PTR [rdi+1112]
	mov r13, QWORD PTR [rdi+1120]
	mov r14, QWORD PTR [rdi+1128]
	mov r15, QWORD PTR [rdi+1136]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1864]
	adc r8, QWORD PTR [rdi+1872]
	adc r9, QWORD PTR [rdi+1880]
	adc r10, QWORD PTR [rdi+1888]
	adc r11, QWORD PTR [rdi+1896]
	adc r12, QWORD PTR [rdi+1904]
	adc r13, QWORD PTR [rdi+1912]
	adc r14, QWORD PTR [rdi+1920]
	adc r15, QWORD PTR [rdi+1928]
	add r15, 512
	mov QWORD PTR [rdi+1864], rbp
	mov QWORD PTR [rdi+1872], r8
	mov QWORD PTR [rdi+1880], r9
	mov QWORD PTR [rdi+1888], r10
	mov QWORD PTR [rdi+1896], r11
	mov QWORD PTR [rdi+1904], r12
	mov QWORD PTR [rdi+1912], r13
	mov QWORD PTR [rdi+1920], r14
	mov QWORD PTR [rdi+1928], r15
	mov rbp, QWORD PTR [rdi+1720]
	mov r8, QWORD PTR [rdi+1728]
	mov r9, QWORD PTR [rdi+1736]
	mov r10, QWORD PTR [rdi+1744]
	mov r11, QWORD PTR [rdi+1752]
	mov r12, QWORD PTR [rdi+1760]
	mov r13, QWORD PTR [rdi+1768]
	mov r14, QWORD PTR [rdi+1776]
	mov r15, QWORD PTR [rdi+1784]
	add rbp, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1720
	mov rbx, rdi
	add rbx, 1864
	call {vg_p521_win_mul_adx}
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq rbx, xmm7
	movq rsi, xmm6
	mov rbp, QWORD PTR [rdi+1792]
	mov r8, QWORD PTR [rdi+1800]
	mov r9, QWORD PTR [rdi+1808]
	mov r10, QWORD PTR [rdi+1816]
	mov r11, QWORD PTR [rdi+1824]
	mov r12, QWORD PTR [rdi+1832]
	mov r13, QWORD PTR [rdi+1840]
	mov r14, QWORD PTR [rdi+1848]
	mov r15, QWORD PTR [rdi+1856]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1720]
	adc r8, QWORD PTR [rdi+1728]
	adc r9, QWORD PTR [rdi+1736]
	adc r10, QWORD PTR [rdi+1744]
	adc r11, QWORD PTR [rdi+1752]
	adc r12, QWORD PTR [rdi+1760]
	adc r13, QWORD PTR [rdi+1768]
	adc r14, QWORD PTR [rdi+1776]
	adc r15, QWORD PTR [rdi+1784]
	add r15, 512
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	mov QWORD PTR [rdi+1144], rbp
	mov QWORD PTR [rdi+1152], r8
	mov QWORD PTR [rdi+1160], r9
	mov QWORD PTR [rdi+1168], r10
	mov QWORD PTR [rdi+1176], r11
	mov QWORD PTR [rdi+1184], r12
	mov QWORD PTR [rdi+1192], r13
	mov QWORD PTR [rdi+1200], r14
	mov QWORD PTR [rdi+1208], r15
	sub rbx, 4096
	cmp rbx, 4096
	jae 216b
	mov rbp, QWORD PTR [rdi+1144]
	mov r8, QWORD PTR [rdi+1152]
	mov r9, QWORD PTR [rdi+1160]
	mov r10, QWORD PTR [rdi+1168]
	mov r11, QWORD PTR [rdi+1176]
	mov r12, QWORD PTR [rdi+1184]
	mov r13, QWORD PTR [rdi+1192]
	mov r14, QWORD PTR [rdi+1200]
	mov r15, QWORD PTR [rdi+1208]
	mov rax, rbp
	and rax, 1
	shl rax, 8
	mov rcx, r15
	shr rcx, 1
	add rcx, rax
	shld r15, r14, 63
	shld r14, r13, 63
	shld r13, r12, 63
	shld r12, r11, 63
	shld r11, r10, 63
	shld r10, r9, 63
	shld r9, r8, 63
	shld r8, rbp, 63
	mov QWORD PTR [rdi+1144], r8
	mov QWORD PTR [rdi+1152], r9
	mov QWORD PTR [rdi+1160], r10
	mov QWORD PTR [rdi+1168], r11
	mov QWORD PTR [rdi+1176], r12
	mov QWORD PTR [rdi+1184], r13
	mov QWORD PTR [rdi+1192], r14
	mov QWORD PTR [rdi+1200], r15
	mov QWORD PTR [rdi+1208], rcx
	add rdi, 1144
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1144
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -792
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1072
	add rdi, 1216
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -936
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1216
	test rbx, rbx
	je 217f
	call {vg_p521_win_entry}
	add rdi, 280
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 1296
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2224
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+5323]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+1576]
	mov rdx, QWORD PTR [rdi+2224]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+1584]
	mov rdx, QWORD PTR [rdi+2232]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+1592]
	mov rdx, QWORD PTR [rdi+2240]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1592], rax
	mov rax, QWORD PTR [rdi+1600]
	mov rdx, QWORD PTR [rdi+2248]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1600], rax
	mov rax, QWORD PTR [rdi+1608]
	mov rdx, QWORD PTR [rdi+2256]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1608], rax
	mov rax, QWORD PTR [rdi+1616]
	mov rdx, QWORD PTR [rdi+2264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1616], rax
	mov rax, QWORD PTR [rdi+1624]
	mov rdx, QWORD PTR [rdi+2272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1624], rax
	mov rax, QWORD PTR [rdi+1632]
	mov rdx, QWORD PTR [rdi+2280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1632], rax
	mov rax, QWORD PTR [rdi+1640]
	mov rdx, QWORD PTR [rdi+2288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1640], rax
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1216
	call {vg_p521_win_sqr_adx}
	mov QWORD PTR [rdi+1720], rbp
	mov QWORD PTR [rdi+1728], r8
	mov QWORD PTR [rdi+1736], r9
	mov QWORD PTR [rdi+1744], r10
	mov QWORD PTR [rdi+1752], r11
	mov QWORD PTR [rdi+1760], r12
	mov QWORD PTR [rdi+1768], r13
	mov QWORD PTR [rdi+1776], r14
	mov QWORD PTR [rdi+1784], r15
	movq rbx, xmm7
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1504
	mov rbx, rdi
	add rbx, 1720
	call {vg_p521_win_mul_adx}
	mov QWORD PTR [rdi+1792], rbp
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov QWORD PTR [rdi+1824], r11
	mov QWORD PTR [rdi+1832], r12
	mov QWORD PTR [rdi+1840], r13
	mov QWORD PTR [rdi+1848], r14
	mov QWORD PTR [rdi+1856], r15
	movq rbx, xmm7
	movq rsi, xmm6
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1216
	mov rbx, rdi
	add rbx, 1720
	call {vg_p521_win_mul_adx}
	mov QWORD PTR [rdi+1864], rbp
	mov QWORD PTR [rdi+1872], r8
	mov QWORD PTR [rdi+1880], r9
	mov QWORD PTR [rdi+1888], r10
	mov QWORD PTR [rdi+1896], r11
	mov QWORD PTR [rdi+1904], r12
	mov QWORD PTR [rdi+1912], r13
	mov QWORD PTR [rdi+1920], r14
	mov QWORD PTR [rdi+1928], r15
	movq rbx, xmm7
	movq rsi, xmm6
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1576
	mov rbx, rdi
	add rbx, 1864
	call {vg_p521_win_mul_adx}
	mov QWORD PTR [rdi+1864], rbp
	mov QWORD PTR [rdi+1872], r8
	mov QWORD PTR [rdi+1880], r9
	mov QWORD PTR [rdi+1888], r10
	mov QWORD PTR [rdi+1896], r11
	mov QWORD PTR [rdi+1904], r12
	mov QWORD PTR [rdi+1912], r13
	mov QWORD PTR [rdi+1920], r14
	mov QWORD PTR [rdi+1928], r15
	movq rbx, xmm7
	movq rsi, xmm6
	mov rbp, QWORD PTR [rdi+1072]
	mov r8, QWORD PTR [rdi+1080]
	mov r9, QWORD PTR [rdi+1088]
	mov r10, QWORD PTR [rdi+1096]
	mov r11, QWORD PTR [rdi+1104]
	mov r12, QWORD PTR [rdi+1112]
	mov r13, QWORD PTR [rdi+1120]
	mov r14, QWORD PTR [rdi+1128]
	mov r15, QWORD PTR [rdi+1136]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1792]
	adc r8, QWORD PTR [rdi+1800]
	adc r9, QWORD PTR [rdi+1808]
	adc r10, QWORD PTR [rdi+1816]
	adc r11, QWORD PTR [rdi+1824]
	adc r12, QWORD PTR [rdi+1832]
	adc r13, QWORD PTR [rdi+1840]
	adc r14, QWORD PTR [rdi+1848]
	adc r15, QWORD PTR [rdi+1856]
	add r15, 512
	mov QWORD PTR [rdi+1792], rbp
	mov QWORD PTR [rdi+1800], r8
	mov QWORD PTR [rdi+1808], r9
	mov QWORD PTR [rdi+1816], r10
	mov QWORD PTR [rdi+1824], r11
	mov QWORD PTR [rdi+1832], r12
	mov QWORD PTR [rdi+1840], r13
	mov QWORD PTR [rdi+1848], r14
	mov QWORD PTR [rdi+1856], r15
	mov rbp, QWORD PTR [rdi+1144]
	mov r8, QWORD PTR [rdi+1152]
	mov r9, QWORD PTR [rdi+1160]
	mov r10, QWORD PTR [rdi+1168]
	mov r11, QWORD PTR [rdi+1176]
	mov r12, QWORD PTR [rdi+1184]
	mov r13, QWORD PTR [rdi+1192]
	mov r14, QWORD PTR [rdi+1200]
	mov r15, QWORD PTR [rdi+1208]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1864]
	adc r8, QWORD PTR [rdi+1872]
	adc r9, QWORD PTR [rdi+1880]
	adc r10, QWORD PTR [rdi+1888]
	adc r11, QWORD PTR [rdi+1896]
	adc r12, QWORD PTR [rdi+1904]
	adc r13, QWORD PTR [rdi+1912]
	adc r14, QWORD PTR [rdi+1920]
	adc r15, QWORD PTR [rdi+1928]
	add r15, 512
	mov QWORD PTR [rdi+1864], rbp
	mov QWORD PTR [rdi+1872], r8
	mov QWORD PTR [rdi+1880], r9
	mov QWORD PTR [rdi+1888], r10
	mov QWORD PTR [rdi+1896], r11
	mov QWORD PTR [rdi+1904], r12
	mov QWORD PTR [rdi+1912], r13
	mov QWORD PTR [rdi+1920], r14
	mov QWORD PTR [rdi+1928], r15
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1792
	call {vg_p521_win_sqr_adx}
	mov QWORD PTR [rdi+1936], rbp
	mov QWORD PTR [rdi+1944], r8
	mov QWORD PTR [rdi+1952], r9
	mov QWORD PTR [rdi+1960], r10
	mov QWORD PTR [rdi+1968], r11
	mov QWORD PTR [rdi+1976], r12
	mov QWORD PTR [rdi+1984], r13
	mov QWORD PTR [rdi+1992], r14
	mov QWORD PTR [rdi+2000], r15
	movq rbx, xmm7
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1792
	mov rbx, rdi
	add rbx, 1936
	call {vg_p521_win_mul_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+2008], rbp
	mov QWORD PTR [rdi+2016], r8
	mov QWORD PTR [rdi+2024], r9
	mov QWORD PTR [rdi+2032], r10
	mov QWORD PTR [rdi+2040], r11
	mov QWORD PTR [rdi+2048], r12
	mov QWORD PTR [rdi+2056], r13
	mov QWORD PTR [rdi+2064], r14
	mov QWORD PTR [rdi+2072], r15
	movq rbx, xmm7
	movq rsi, xmm6
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1072
	mov rbx, rdi
	add rbx, 1936
	call {vg_p521_win_mul_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1936], rbp
	mov QWORD PTR [rdi+1944], r8
	mov QWORD PTR [rdi+1952], r9
	mov QWORD PTR [rdi+1960], r10
	mov QWORD PTR [rdi+1968], r11
	mov QWORD PTR [rdi+1976], r12
	mov QWORD PTR [rdi+1984], r13
	mov QWORD PTR [rdi+1992], r14
	mov QWORD PTR [rdi+2000], r15
	movq rbx, xmm7
	movq rsi, xmm6
	movq xmm7, rbx
	mov rbx, rdi
	add rbx, 1864
	call {vg_p521_win_sqr_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1288], rbp
	mov QWORD PTR [rdi+1296], r8
	mov QWORD PTR [rdi+1304], r9
	mov QWORD PTR [rdi+1312], r10
	mov QWORD PTR [rdi+1320], r11
	mov QWORD PTR [rdi+1328], r12
	mov QWORD PTR [rdi+1336], r13
	mov QWORD PTR [rdi+1344], r14
	mov QWORD PTR [rdi+1352], r15
	movq rbx, xmm7
	mov rbp, QWORD PTR [rdi+2008]
	mov r8, QWORD PTR [rdi+2016]
	mov r9, QWORD PTR [rdi+2024]
	mov r10, QWORD PTR [rdi+2032]
	mov r11, QWORD PTR [rdi+2040]
	mov r12, QWORD PTR [rdi+2048]
	mov r13, QWORD PTR [rdi+2056]
	mov r14, QWORD PTR [rdi+2064]
	mov r15, QWORD PTR [rdi+2072]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1288]
	adc r8, QWORD PTR [rdi+1296]
	adc r9, QWORD PTR [rdi+1304]
	adc r10, QWORD PTR [rdi+1312]
	adc r11, QWORD PTR [rdi+1320]
	adc r12, QWORD PTR [rdi+1328]
	adc r13, QWORD PTR [rdi+1336]
	adc r14, QWORD PTR [rdi+1344]
	adc r15, QWORD PTR [rdi+1352]
	add r15, 512
	mov QWORD PTR [rdi+1288], rbp
	mov QWORD PTR [rdi+1296], r8
	mov QWORD PTR [rdi+1304], r9
	mov QWORD PTR [rdi+1312], r10
	mov QWORD PTR [rdi+1320], r11
	mov QWORD PTR [rdi+1328], r12
	mov QWORD PTR [rdi+1336], r13
	mov QWORD PTR [rdi+1344], r14
	mov QWORD PTR [rdi+1352], r15
	mov rbp, QWORD PTR [rdi+1936]
	mov r8, QWORD PTR [rdi+1944]
	mov r9, QWORD PTR [rdi+1952]
	mov r10, QWORD PTR [rdi+1960]
	mov r11, QWORD PTR [rdi+1968]
	mov r12, QWORD PTR [rdi+1976]
	mov r13, QWORD PTR [rdi+1984]
	mov r14, QWORD PTR [rdi+1992]
	mov r15, QWORD PTR [rdi+2000]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, rbp
	adc r8, r8
	adc r9, r9
	adc r10, r10
	adc r11, r11
	adc r12, r12
	adc r13, r13
	adc r14, r14
	adc r15, r15
	add rbp, QWORD PTR [rdi+1288]
	adc r8, QWORD PTR [rdi+1296]
	adc r9, QWORD PTR [rdi+1304]
	adc r10, QWORD PTR [rdi+1312]
	adc r11, QWORD PTR [rdi+1320]
	adc r12, QWORD PTR [rdi+1328]
	adc r13, QWORD PTR [rdi+1336]
	adc r14, QWORD PTR [rdi+1344]
	adc r15, QWORD PTR [rdi+1352]
	add r15, 1024
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	mov QWORD PTR [rdi+1288], rbp
	mov QWORD PTR [rdi+1296], r8
	mov QWORD PTR [rdi+1304], r9
	mov QWORD PTR [rdi+1312], r10
	mov QWORD PTR [rdi+1320], r11
	mov QWORD PTR [rdi+1328], r12
	mov QWORD PTR [rdi+1336], r13
	mov QWORD PTR [rdi+1344], r14
	mov QWORD PTR [rdi+1352], r15
	mov rbp, QWORD PTR [rdi+1288]
	mov r8, QWORD PTR [rdi+1296]
	mov r9, QWORD PTR [rdi+1304]
	mov r10, QWORD PTR [rdi+1312]
	mov r11, QWORD PTR [rdi+1320]
	mov r12, QWORD PTR [rdi+1328]
	mov r13, QWORD PTR [rdi+1336]
	mov r14, QWORD PTR [rdi+1344]
	mov r15, QWORD PTR [rdi+1352]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1936]
	adc r8, QWORD PTR [rdi+1944]
	adc r9, QWORD PTR [rdi+1952]
	adc r10, QWORD PTR [rdi+1960]
	adc r11, QWORD PTR [rdi+1968]
	adc r12, QWORD PTR [rdi+1976]
	adc r13, QWORD PTR [rdi+1984]
	adc r14, QWORD PTR [rdi+1992]
	adc r15, QWORD PTR [rdi+2000]
	add r15, 512
	mov QWORD PTR [rdi+1936], rbp
	mov QWORD PTR [rdi+1944], r8
	mov QWORD PTR [rdi+1952], r9
	mov QWORD PTR [rdi+1960], r10
	mov QWORD PTR [rdi+1968], r11
	mov QWORD PTR [rdi+1976], r12
	mov QWORD PTR [rdi+1984], r13
	mov QWORD PTR [rdi+1992], r14
	mov QWORD PTR [rdi+2000], r15
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1864
	mov rbx, rdi
	add rbx, 1936
	call {vg_p521_win_mul_adx}
	mov QWORD PTR [rdi+1936], rbp
	mov QWORD PTR [rdi+1944], r8
	mov QWORD PTR [rdi+1952], r9
	mov QWORD PTR [rdi+1960], r10
	mov QWORD PTR [rdi+1968], r11
	mov QWORD PTR [rdi+1976], r12
	mov QWORD PTR [rdi+1984], r13
	mov QWORD PTR [rdi+1992], r14
	mov QWORD PTR [rdi+2000], r15
	movq rbx, xmm7
	movq rsi, xmm6
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1144
	mov rbx, rdi
	add rbx, 2008
	call {vg_p521_win_mul_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+2008], rbp
	mov QWORD PTR [rdi+2016], r8
	mov QWORD PTR [rdi+2024], r9
	mov QWORD PTR [rdi+2032], r10
	mov QWORD PTR [rdi+2040], r11
	mov QWORD PTR [rdi+2048], r12
	mov QWORD PTR [rdi+2056], r13
	mov QWORD PTR [rdi+2064], r14
	mov QWORD PTR [rdi+2072], r15
	movq rbx, xmm7
	movq rsi, xmm6
	mov rbp, QWORD PTR [rdi+2008]
	mov r8, QWORD PTR [rdi+2016]
	mov r9, QWORD PTR [rdi+2024]
	mov r10, QWORD PTR [rdi+2032]
	mov r11, QWORD PTR [rdi+2040]
	mov r12, QWORD PTR [rdi+2048]
	mov r13, QWORD PTR [rdi+2056]
	mov r14, QWORD PTR [rdi+2064]
	mov r15, QWORD PTR [rdi+2072]
	xor rbp, -1
	xor r8, -1
	xor r9, -1
	xor r10, -1
	xor r11, -1
	xor r12, -1
	xor r13, -1
	xor r14, -1
	xor r15, -1
	add rbp, QWORD PTR [rdi+1936]
	adc r8, QWORD PTR [rdi+1944]
	adc r9, QWORD PTR [rdi+1952]
	adc r10, QWORD PTR [rdi+1960]
	adc r11, QWORD PTR [rdi+1968]
	adc r12, QWORD PTR [rdi+1976]
	adc r13, QWORD PTR [rdi+1984]
	adc r14, QWORD PTR [rdi+1992]
	adc r15, QWORD PTR [rdi+2000]
	add r15, 512
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	mov QWORD PTR [rdi+1360], rbp
	mov QWORD PTR [rdi+1368], r8
	mov QWORD PTR [rdi+1376], r9
	mov QWORD PTR [rdi+1384], r10
	mov QWORD PTR [rdi+1392], r11
	mov QWORD PTR [rdi+1400], r12
	mov QWORD PTR [rdi+1408], r13
	mov QWORD PTR [rdi+1416], r14
	mov QWORD PTR [rdi+1424], r15
	movq xmm7, rbx
	movq xmm6, rsi
	mov rsi, rdi
	add rsi, 1216
	mov rbx, rdi
	add rbx, 1792
	call {vg_p521_win_mul_adx}
	mov rax, r15
	shr rax, 9
	and r15, 511
	add rbp, rax
	adc r8, 0
	adc r9, 0
	adc r10, 0
	adc r11, 0
	adc r12, 0
	adc r13, 0
	adc r14, 0
	adc r15, 0
	mov QWORD PTR [rdi+1432], rbp
	mov QWORD PTR [rdi+1440], r8
	mov QWORD PTR [rdi+1448], r9
	mov QWORD PTR [rdi+1456], r10
	mov QWORD PTR [rdi+1464], r11
	mov QWORD PTR [rdi+1472], r12
	mov QWORD PTR [rdi+1480], r13
	mov QWORD PTR [rdi+1488], r14
	mov QWORD PTR [rdi+1496], r15
	movq rbx, xmm7
	movq rsi, xmm6
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -1008
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 1008
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -1080
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -1152
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 1152
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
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
217:
	test rbx, rbx
	jne 215b
	mov r12, rsi
	mov esi, 1288
	mov edx, 1072
	mov ecx, 1216
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1720
	mov edx, 1216
	mov ecx, 1216
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1432
	mov edx, 1720
	mov ecx, 1216
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1144
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	add rdi, 280
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 1296
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2224
	mov rax, rbx
	mov ecx, 4
	mul rcx
	mov rcx, rax
	movzx eax, BYTE PTR [rdi+rcx*1+5323]
	sub rax, 1
	mov rcx, rax
	mov rax, QWORD PTR [rdi+1576]
	mov rdx, QWORD PTR [rdi+2224]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1576], rax
	mov rax, QWORD PTR [rdi+1584]
	mov rdx, QWORD PTR [rdi+2232]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1584], rax
	mov rax, QWORD PTR [rdi+1592]
	mov rdx, QWORD PTR [rdi+2240]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1592], rax
	mov rax, QWORD PTR [rdi+1600]
	mov rdx, QWORD PTR [rdi+2248]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1600], rax
	mov rax, QWORD PTR [rdi+1608]
	mov rdx, QWORD PTR [rdi+2256]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1608], rax
	mov rax, QWORD PTR [rdi+1616]
	mov rdx, QWORD PTR [rdi+2264]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1616], rax
	mov rax, QWORD PTR [rdi+1624]
	mov rdx, QWORD PTR [rdi+2272]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1624], rax
	mov rax, QWORD PTR [rdi+1632]
	mov rdx, QWORD PTR [rdi+2280]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1632], rax
	mov rax, QWORD PTR [rdi+1640]
	mov rdx, QWORD PTR [rdi+2288]
	xor rdx, rax
	and rdx, rcx
	xor rax, rdx
	mov QWORD PTR [rdi+1640], rax
	mov r12, rsi
	mov esi, 1720
	mov edx, 1072
	mov ecx, 1504
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1144
	mov ecx, 1576
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1216
	mov ecx, 1648
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1072
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 2008
	mov r12, rsi
	mov esi, 1936
	mov edx, 1936
	mov ecx, 2008
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 2008
	mov edx, 2008
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -720
	sub rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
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
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1288
	mov edx, 1288
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1432
	mov edx, 2944
	mov ecx, 1864
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 72
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 144
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, 144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -504
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1360
	mov edx, 2944
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1864
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, -72
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1864
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 360
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -360
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 432
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, -432
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rbp, rbp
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
	add rbp, rax
	and r15, 511
	add rdi, 72
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1792
	add rdi, 1792
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, 0
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1720
	add rdi, 1720
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 144
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -144
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1720
	mov r12, rsi
	mov esi, 1792
	mov edx, 2008
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1864
	mov edx, 1720
	mov ecx, 1360
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1360
	mov edx, 1288
	mov ecx, 1432
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1360
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	xor eax, eax
	cmp rax, -1
	adc rbp, QWORD PTR [rdi]
	adc r8, QWORD PTR [rdi+8]
	adc r9, QWORD PTR [rdi+16]
	adc r10, QWORD PTR [rdi+24]
	adc r11, QWORD PTR [rdi+32]
	adc r12, QWORD PTR [rdi+40]
	adc r13, QWORD PTR [rdi+48]
	adc r14, QWORD PTR [rdi+56]
	adc r15, QWORD PTR [rdi+64]
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1360
	mov r12, rsi
	mov esi, 1288
	mov edx, 1936
	mov ecx, 1288
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1288
	mov rbp, QWORD PTR [rdi]
	mov r8, QWORD PTR [rdi+8]
	mov r9, QWORD PTR [rdi+16]
	mov r10, QWORD PTR [rdi+24]
	mov r11, QWORD PTR [rdi+32]
	mov r12, QWORD PTR [rdi+40]
	mov r13, QWORD PTR [rdi+48]
	mov r14, QWORD PTR [rdi+56]
	mov r15, QWORD PTR [rdi+64]
	add rdi, 504
	sub rbp, QWORD PTR [rdi]
	sbb r8, QWORD PTR [rdi+8]
	sbb r9, QWORD PTR [rdi+16]
	sbb r10, QWORD PTR [rdi+24]
	sbb r11, QWORD PTR [rdi+32]
	sbb r12, QWORD PTR [rdi+40]
	sbb r13, QWORD PTR [rdi+48]
	sbb r14, QWORD PTR [rdi+56]
	sbb r15, QWORD PTR [rdi+64]
	add r15, 512
	add rdi, -504
	mov rax, r15
	shr rax, 9
	xor rax, 1
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1288
	mov r12, rsi
	mov esi, 1432
	mov edx, 2008
	mov ecx, 1432
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1792
	mov edx, 1936
	mov ecx, 1720
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	add rdi, 1432
	mov rbp, QWORD PTR [rdi]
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
	adc rbp, QWORD PTR [rdi]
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
	sub rbp, rax
	sbb r8, 0
	sbb r9, 0
	sbb r10, 0
	sbb r11, 0
	sbb r12, 0
	sbb r13, 0
	sbb r14, 0
	sbb r15, 0
	and r15, 511
	mov QWORD PTR [rdi], rbp
	mov QWORD PTR [rdi+8], r8
	mov QWORD PTR [rdi+16], r9
	mov QWORD PTR [rdi+24], r10
	mov QWORD PTR [rdi+32], r11
	mov QWORD PTR [rdi+40], r12
	mov QWORD PTR [rdi+48], r13
	mov QWORD PTR [rdi+56], r14
	mov QWORD PTR [rdi+64], r15
	sub rdi, 1432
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
	movabs rax, 8589934592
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
	mov r12, rsi
	mov esi, 2512
	mov edx, 1072
	mov ecx, 2152
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
	mov r12, rsi
	mov esi, 2584
	mov edx, 2512
	mov ecx, 352
	call {vg_p521_mul_mod_p_adx}
	mov rsi, r12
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
	mov rbp, rax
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
	and rdx, rbp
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
	mov rbp, QWORD PTR [rdi+8]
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
	lea rsp, [rsp-8]
	mov QWORD PTR [rsp], r11
	lea rsp, [rsp+8]
	mov eax, eax
	xor ecx, ecx
	xor edx, edx
	xor esi, esi
	xor edi, edi
	xor r8d, r8d
	xor r9d, r9d
	xor r10d, r10d
	ret
	.p2align 6
