// The functions of `src/internal/vg_p521_table16_avx2.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_table16_avx2:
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
	call {vg_p521_sqr4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3328]
	vpermq ymm11, ymm0, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm0, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm0, ymm13
	vmovdqu YMMWORD PTR [rdi+4192], ymm11
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3360]
	vpermq ymm11, ymm1, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm1, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm1, ymm13
	vmovdqu YMMWORD PTR [rdi+4224], ymm11
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3392]
	vpermq ymm11, ymm2, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm2, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm2, ymm13
	vmovdqu YMMWORD PTR [rdi+4256], ymm11
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3424]
	vpermq ymm11, ymm3, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm3, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm3, ymm13
	vmovdqu YMMWORD PTR [rdi+4288], ymm11
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3456]
	vpermq ymm11, ymm4, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm4, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm4, ymm13
	vmovdqu YMMWORD PTR [rdi+4320], ymm11
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3488]
	vpermq ymm11, ymm5, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm5, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm5, ymm13
	vmovdqu YMMWORD PTR [rdi+4352], ymm11
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3520]
	vpermq ymm11, ymm6, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm6, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm6, ymm13
	vmovdqu YMMWORD PTR [rdi+4384], ymm11
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3552]
	vpermq ymm11, ymm7, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm7, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm7, ymm13
	vmovdqu YMMWORD PTR [rdi+4416], ymm11
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3584]
	vpermq ymm11, ymm8, 0
	vpermq ymm12, ymm10, 255
	vpsubq ymm11, ymm11, ymm12
	vpaddq ymm12, ymm11, ymm11
	vpaddq ymm11, ymm11, ymm12
	vpermq ymm13, ymm8, 85
	vmovdqa ymm9, ymm13
	vpblendd ymm9, ymm9, ymm11, 48
	vpblendd ymm13, ymm13, ymm10, 3
	vpblendd ymm13, ymm13, ymm11, 48
	vmovdqa ymm8, ymm13
	vmovdqu YMMWORD PTR [rdi+4448], ymm11
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm0, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm0, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4192]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm0, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3616], ymm14
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm1, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm1, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4224]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm1, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3648], ymm14
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm2, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm2, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4256]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm2, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3680], ymm14
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm3, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm3, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4288]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm3, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3712], ymm14
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm4, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm4, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4320]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm4, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3744], ymm14
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm5, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm5, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4352]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm5, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3776], ymm14
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm6, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm6, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4384]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm6, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3808], ymm14
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm7, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm7, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4416]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm7, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3840], ymm14
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 0
	vpsllq ymm11, ymm10, 2
	vpermq ymm12, ymm8, 170
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm12, ymm12, ymm11
	vpsubq ymm13, ymm12, ymm11
	vpermq ymm14, ymm8, 85
	vmovdqa ymm9, ymm13
	vmovdqu ymm15, YMMWORD PTR [rdi+4448]
	vpblendd ymm13, ymm13, ymm15, 3
	vmovdqa ymm8, ymm13
	vpsllq ymm14, ymm14, 3
	vpblendd ymm14, ymm14, ymm12, 12
	vpblendd ymm14, ymm14, ymm9, 48
	vmovdqu YMMWORD PTR [rdi+3872], ymm14
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm11, ymm0, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+3904], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3328]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm0, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3616], ymm10
	vmovdqa ymm0, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm11, ymm1, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+3936], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3360]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm1, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3648], ymm10
	vmovdqa ymm1, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm11, ymm2, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+3968], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3392]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm2, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3680], ymm10
	vmovdqa ymm2, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm11, ymm3, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4000], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3424]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm3, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3712], ymm10
	vmovdqa ymm3, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm11, ymm4, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4032], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3456]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm4, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3744], ymm10
	vmovdqa ymm4, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm11, ymm5, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4064], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3488]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm5, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3776], ymm10
	vmovdqa ymm5, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm11, ymm6, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4096], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3520]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm6, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3808], ymm10
	vmovdqa ymm6, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm11, ymm7, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4128], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3552]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm7, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3840], ymm10
	vmovdqa ymm7, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm11, ymm8, 0
	vpermq ymm12, ymm10, 0
	vpaddq ymm13, ymm11, ymm12
	vpxor ymm9, ymm9, ymm9
	vpsubq ymm13, ymm9, ymm13
	vpsubq ymm9, ymm13, ymm12
	vmovdqu YMMWORD PTR [rdi+4160], ymm13
	vmovdqu ymm14, YMMWORD PTR [rdi+3584]
	vpermq ymm14, ymm14, 85
	vpaddq ymm14, ymm14, ymm14
	vpermq ymm11, ymm8, 85
	vpermq ymm12, ymm10, 170
	vpblendd ymm10, ymm10, ymm9, 3
	vpblendd ymm10, ymm10, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+3872], ymm10
	vmovdqa ymm8, ymm10
	vpblendd ymm9, ymm9, ymm11, 60
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	xor ebx, ebx
20:
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 85
	vpermq ymm11, ymm0, 170
	vpermq ymm12, ymm0, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm0, ymm0, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3616]
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vpermq ymm0, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+3904]
	vpblendd ymm0, ymm0, ymm14, 3
	vpblendd ymm0, ymm0, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4192], ymm13
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 85
	vpermq ymm11, ymm1, 170
	vpermq ymm12, ymm1, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm1, ymm1, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3648]
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vpermq ymm1, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+3936]
	vpblendd ymm1, ymm1, ymm14, 3
	vpblendd ymm1, ymm1, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4224], ymm13
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 85
	vpermq ymm11, ymm2, 170
	vpermq ymm12, ymm2, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm2, ymm2, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3680]
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vpermq ymm2, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+3968]
	vpblendd ymm2, ymm2, ymm14, 3
	vpblendd ymm2, ymm2, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4256], ymm13
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 85
	vpermq ymm11, ymm3, 170
	vpermq ymm12, ymm3, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm3, ymm3, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3712]
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vpermq ymm3, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4000]
	vpblendd ymm3, ymm3, ymm14, 3
	vpblendd ymm3, ymm3, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4288], ymm13
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 85
	vpermq ymm11, ymm4, 170
	vpermq ymm12, ymm4, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm4, ymm4, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3744]
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vpermq ymm4, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4032]
	vpblendd ymm4, ymm4, ymm14, 3
	vpblendd ymm4, ymm4, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4320], ymm13
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 85
	vpermq ymm11, ymm5, 170
	vpermq ymm12, ymm5, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm5, ymm5, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3776]
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vpermq ymm5, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4064]
	vpblendd ymm5, ymm5, ymm14, 3
	vpblendd ymm5, ymm5, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4352], ymm13
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 85
	vpermq ymm11, ymm6, 170
	vpermq ymm12, ymm6, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm6, ymm6, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3808]
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vpermq ymm6, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4096]
	vpblendd ymm6, ymm6, ymm14, 3
	vpblendd ymm6, ymm6, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4384], ymm13
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 85
	vpermq ymm11, ymm7, 170
	vpermq ymm12, ymm7, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm7, ymm7, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3840]
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vpermq ymm7, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4128]
	vpblendd ymm7, ymm7, ymm14, 3
	vpblendd ymm7, ymm7, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4416], ymm13
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 85
	vpermq ymm11, ymm8, 170
	vpermq ymm12, ymm8, 0
	vpsubq ymm12, ymm12, ymm10
	vpsubq ymm12, ymm12, ymm10
	vpaddq ymm12, ymm12, ymm11
	vpsubq ymm9, ymm10, ymm12
	vpblendd ymm8, ymm8, ymm9, 48
	vmovdqu ymm13, YMMWORD PTR [rdi+3872]
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	vpermq ymm8, ymm13, 0
	vmovdqu ymm14, YMMWORD PTR [rdi+4160]
	vpblendd ymm8, ymm8, ymm14, 3
	vpblendd ymm8, ymm8, ymm9, 48
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm13, ymm13, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+4448], ymm13
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 0
	vpermq ymm11, ymm0, 85
	vpermq ymm9, ymm0, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4192]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4192], ymm13
	vmovdqu ymm0, YMMWORD PTR [rdi+3616]
	vpblendd ymm0, ymm0, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vpermq ymm13, ymm0, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3904], ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 0
	vpermq ymm11, ymm1, 85
	vpermq ymm9, ymm1, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4224]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4224], ymm13
	vmovdqu ymm1, YMMWORD PTR [rdi+3648]
	vpblendd ymm1, ymm1, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vpermq ymm13, ymm1, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3936], ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 0
	vpermq ymm11, ymm2, 85
	vpermq ymm9, ymm2, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4256]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4256], ymm13
	vmovdqu ymm2, YMMWORD PTR [rdi+3680]
	vpblendd ymm2, ymm2, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vpermq ymm13, ymm2, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3968], ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 0
	vpermq ymm11, ymm3, 85
	vpermq ymm9, ymm3, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4288]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4288], ymm13
	vmovdqu ymm3, YMMWORD PTR [rdi+3712]
	vpblendd ymm3, ymm3, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vpermq ymm13, ymm3, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 0
	vpermq ymm11, ymm4, 85
	vpermq ymm9, ymm4, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4320]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4320], ymm13
	vmovdqu ymm4, YMMWORD PTR [rdi+3744]
	vpblendd ymm4, ymm4, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vpermq ymm13, ymm4, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4032], ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 0
	vpermq ymm11, ymm5, 85
	vpermq ymm9, ymm5, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4352]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4352], ymm13
	vmovdqu ymm5, YMMWORD PTR [rdi+3776]
	vpblendd ymm5, ymm5, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vpermq ymm13, ymm5, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4064], ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 0
	vpermq ymm11, ymm6, 85
	vpermq ymm9, ymm6, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4384]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4384], ymm13
	vmovdqu ymm6, YMMWORD PTR [rdi+3808]
	vpblendd ymm6, ymm6, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vpermq ymm13, ymm6, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4096], ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 0
	vpermq ymm11, ymm7, 85
	vpermq ymm9, ymm7, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4416]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4416], ymm13
	vmovdqu ymm7, YMMWORD PTR [rdi+3840]
	vpblendd ymm7, ymm7, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vpermq ymm13, ymm7, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4128], ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 0
	vpermq ymm11, ymm8, 85
	vpermq ymm9, ymm8, 170
	vpsubq ymm11, ymm11, ymm10
	vpsubq ymm12, ymm10, ymm11
	vmovdqu ymm13, YMMWORD PTR [rdi+4448]
	vpblendd ymm13, ymm13, ymm11, 12
	vmovdqu YMMWORD PTR [rdi+4448], ymm13
	vmovdqu ymm8, YMMWORD PTR [rdi+3872]
	vpblendd ymm8, ymm8, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	vpermq ymm13, ymm8, 170
	vpblendd ymm9, ymm9, ymm12, 3
	vpblendd ymm9, ymm9, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+4160], ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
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
	jne 20b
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
	call {vg_p521_words_avx2}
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
	call {vg_p521_limbs_avx2}
	mov ebx, 15
21:
	sub rbx, 1
	mov rax, rbx
	shl rax, 5
	mov rdx, rax
	shl rdx, 3
	add rdx, rax
	add rdx, rdi
	add rdx, 6176
	vmovdqu ymm15, YMMWORD PTR [rdx]
	vmovdqu YMMWORD PTR [rdi+4192], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+32]
	vmovdqu YMMWORD PTR [rdi+4224], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+64]
	vmovdqu YMMWORD PTR [rdi+4256], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+96]
	vmovdqu YMMWORD PTR [rdi+4288], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+128]
	vmovdqu YMMWORD PTR [rdi+4320], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+160]
	vmovdqu YMMWORD PTR [rdi+4352], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+192]
	vmovdqu YMMWORD PTR [rdi+4384], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+224]
	vmovdqu YMMWORD PTR [rdi+4416], ymm15
	vmovdqu ymm15, YMMWORD PTR [rdx+256]
	vmovdqu YMMWORD PTR [rdi+4448], ymm15
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4192]
	vpblendd ymm9, ymm9, ymm0, 3
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4224]
	vpblendd ymm9, ymm9, ymm1, 3
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4256]
	vpblendd ymm9, ymm9, ymm2, 3
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4288]
	vpblendd ymm9, ymm9, ymm3, 3
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4320]
	vpblendd ymm9, ymm9, ymm4, 3
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4352]
	vpblendd ymm9, ymm9, ymm5, 3
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4384]
	vpblendd ymm9, ymm9, ymm6, 3
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4416]
	vpblendd ymm9, ymm9, ymm7, 3
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+4448]
	vpblendd ymm9, ymm9, ymm8, 3
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 170
	vmovdqu YMMWORD PTR [rdi+3328], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4192]
	vpermq ymm9, ymm0, 0
	vpblendd ymm0, ymm0, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 170
	vmovdqu YMMWORD PTR [rdi+3360], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4224]
	vpermq ymm9, ymm1, 0
	vpblendd ymm1, ymm1, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 170
	vmovdqu YMMWORD PTR [rdi+3392], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4256]
	vpermq ymm9, ymm2, 0
	vpblendd ymm2, ymm2, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 170
	vmovdqu YMMWORD PTR [rdi+3424], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4288]
	vpermq ymm9, ymm3, 0
	vpblendd ymm3, ymm3, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 170
	vmovdqu YMMWORD PTR [rdi+3456], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4320]
	vpermq ymm9, ymm4, 0
	vpblendd ymm4, ymm4, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 170
	vmovdqu YMMWORD PTR [rdi+3488], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4352]
	vpermq ymm9, ymm5, 0
	vpblendd ymm5, ymm5, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 170
	vmovdqu YMMWORD PTR [rdi+3520], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4384]
	vpermq ymm9, ymm6, 0
	vpblendd ymm6, ymm6, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 170
	vmovdqu YMMWORD PTR [rdi+3552], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4416]
	vpermq ymm9, ymm7, 0
	vpblendd ymm7, ymm7, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 170
	vmovdqu YMMWORD PTR [rdi+3584], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4448]
	vpermq ymm9, ymm8, 0
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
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
	test rbx, rbx
	jne 21b
	ret
	.p2align 6
