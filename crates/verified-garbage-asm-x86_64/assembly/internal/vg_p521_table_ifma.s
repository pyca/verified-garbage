// The functions of `src/internal/vg_p521_table_ifma.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table_ifma:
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
20:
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
	jne 20b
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
21:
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
	jne 21b
	ret
	.p2align 6
