// The functions of `src/internal/vg_p521_mul_base_avx2_noadx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_base_avx2_noadx:
	mov QWORD PTR [rdi+2152], rbx
	mov QWORD PTR [rdi+2160], rbp
	mov QWORD PTR [rdi+2168], r12
	mov QWORD PTR [rdi+2176], r13
	mov QWORD PTR [rdi+2184], r14
	mov QWORD PTR [rdi+2192], r15
	movabs rax, -6753107574710350341
	mov QWORD PTR [rdi+3024], rax
	movabs rax, -2151283406721131480
	mov QWORD PTR [rdi+3032], rax
	movabs rax, 4619003661374926103
	mov QWORD PTR [rdi+3040], rax
	movabs rax, -2937265881934711606
	mov QWORD PTR [rdi+3048], rax
	mov eax, 2
	mov QWORD PTR [rdi+3056], rax
	xor eax, eax
	mov QWORD PTR [rdi+3064], rax
	mov QWORD PTR [rdi+3072], rax
	mov QWORD PTR [rdi+3080], rax
	mov eax, 32512
	mov QWORD PTR [rdi+3088], rax
	xor eax, eax
	mov QWORD PTR [rdi+3096], rax
	mov r8, QWORD PTR [rdi+3024]
	add r8, QWORD PTR [rdi+2296]
	mov QWORD PTR [rdi+3024], r8
	mov r8, QWORD PTR [rdi+3032]
	adc r8, QWORD PTR [rdi+2304]
	mov QWORD PTR [rdi+3032], r8
	mov r8, QWORD PTR [rdi+3040]
	adc r8, QWORD PTR [rdi+2312]
	mov QWORD PTR [rdi+3040], r8
	mov r8, QWORD PTR [rdi+3048]
	adc r8, QWORD PTR [rdi+2320]
	mov QWORD PTR [rdi+3048], r8
	mov r8, QWORD PTR [rdi+3056]
	adc r8, QWORD PTR [rdi+2328]
	mov QWORD PTR [rdi+3056], r8
	mov r8, QWORD PTR [rdi+3064]
	adc r8, QWORD PTR [rdi+2336]
	mov QWORD PTR [rdi+3064], r8
	mov r8, QWORD PTR [rdi+3072]
	adc r8, QWORD PTR [rdi+2344]
	mov QWORD PTR [rdi+3072], r8
	mov r8, QWORD PTR [rdi+3080]
	adc r8, QWORD PTR [rdi+2352]
	mov QWORD PTR [rdi+3080], r8
	mov r8, QWORD PTR [rdi+3088]
	adc r8, QWORD PTR [rdi+2360]
	mov QWORD PTR [rdi+3088], r8
	mov r8, QWORD PTR [rdi+3096]
	adc r8, 0
	mov QWORD PTR [rdi+3096], r8
	mov eax, 536870911
	mov QWORD PTR [rdi+2560], rax
	mov QWORD PTR [rdi+2568], rax
	mov QWORD PTR [rdi+2576], rax
	mov QWORD PTR [rdi+2584], rax
	movabs rax, 9223372036854775776
	mov QWORD PTR [rdi+2592], rax
	mov QWORD PTR [rdi+2600], rax
	mov QWORD PTR [rdi+2608], rax
	mov QWORD PTR [rdi+2616], rax
	movabs rax, 9223372036854775744
	mov QWORD PTR [rdi+2624], rax
	mov QWORD PTR [rdi+2632], rax
	mov QWORD PTR [rdi+2640], rax
	mov QWORD PTR [rdi+2648], rax
	movabs rax, 2305843009213693952
	mov QWORD PTR [rdi+2656], rax
	mov QWORD PTR [rdi+2664], rax
	mov QWORD PTR [rdi+2672], rax
	mov QWORD PTR [rdi+2680], rax
	mov eax, 268435455
	mov QWORD PTR [rdi+2688], rax
	mov QWORD PTR [rdi+2696], rax
	mov QWORD PTR [rdi+2704], rax
	mov QWORD PTR [rdi+2712], rax
	xor eax, eax
	mov QWORD PTR [rdi+2720], rax
	mov QWORD PTR [rdi+2728], rax
	mov QWORD PTR [rdi+2736], rax
	mov QWORD PTR [rdi+2744], rax
	mov r10, rdi
	add r10, 2560
	xor ebx, ebx
	call {vg_p521_hcomb_point_avx2}
	xor eax, eax
	mov QWORD PTR [rdi+3384], rax
	mov QWORD PTR [rdi+3416], rax
	mov QWORD PTR [rdi+3448], rax
	mov QWORD PTR [rdi+3480], rax
	mov QWORD PTR [rdi+3512], rax
	mov QWORD PTR [rdi+3544], rax
	mov QWORD PTR [rdi+3576], rax
	mov QWORD PTR [rdi+3608], rax
	mov eax, 1
	mov QWORD PTR [rdi+3352], rax
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 31
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vmovdqu YMMWORD PTR [rdi+3904], ymm0
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 31
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vmovdqu YMMWORD PTR [rdi+3936], ymm1
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 31
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vmovdqu YMMWORD PTR [rdi+3968], ymm2
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 31
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vmovdqu YMMWORD PTR [rdi+4000], ymm3
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 31
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vmovdqu YMMWORD PTR [rdi+4032], ymm4
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 31
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vmovdqu YMMWORD PTR [rdi+4064], ymm5
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 31
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vmovdqu YMMWORD PTR [rdi+4096], ymm6
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 31
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vmovdqu YMMWORD PTR [rdi+4128], ymm7
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 31
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	vmovdqu YMMWORD PTR [rdi+4160], ymm8
	xor r12d, r12d
	sub r12, 1
20:
	mov QWORD PTR [r10+160], r12
	mov QWORD PTR [r10+168], r12
	mov QWORD PTR [r10+176], r12
	mov QWORD PTR [r10+184], r12
	add rbx, 1
	cmp rbx, 44
	je 21f
	call {vg_p521_hcomb_point_avx2}
21:
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3616]
	vmovdqu ymm10, YMMWORD PTR [rdi+3904]
	vmovdqu ymm9, YMMWORD PTR [rdi+3328]
	vpblendd ymm0, ymm0, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3648]
	vmovdqu ymm10, YMMWORD PTR [rdi+3936]
	vmovdqu ymm9, YMMWORD PTR [rdi+3360]
	vpblendd ymm1, ymm1, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3680]
	vmovdqu ymm10, YMMWORD PTR [rdi+3968]
	vmovdqu ymm9, YMMWORD PTR [rdi+3392]
	vpblendd ymm2, ymm2, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+3712]
	vmovdqu ymm10, YMMWORD PTR [rdi+4000]
	vmovdqu ymm9, YMMWORD PTR [rdi+3424]
	vpblendd ymm3, ymm3, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+3744]
	vmovdqu ymm10, YMMWORD PTR [rdi+4032]
	vmovdqu ymm9, YMMWORD PTR [rdi+3456]
	vpblendd ymm4, ymm4, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+3776]
	vmovdqu ymm10, YMMWORD PTR [rdi+4064]
	vmovdqu ymm9, YMMWORD PTR [rdi+3488]
	vpblendd ymm5, ymm5, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+3808]
	vmovdqu ymm10, YMMWORD PTR [rdi+4096]
	vmovdqu ymm9, YMMWORD PTR [rdi+3520]
	vpblendd ymm6, ymm6, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+3840]
	vmovdqu ymm10, YMMWORD PTR [rdi+4128]
	vmovdqu ymm9, YMMWORD PTR [rdi+3552]
	vpblendd ymm7, ymm7, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+3872]
	vmovdqu ymm10, YMMWORD PTR [rdi+4160]
	vmovdqu ymm9, YMMWORD PTR [rdi+3584]
	vpblendd ymm8, ymm8, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+3328], ymm0
	vpermq ymm9, ymm0, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+3904]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm0, 3
	vmovdqa ymm0, ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+3360], ymm1
	vpermq ymm9, ymm1, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+3936]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm1, 3
	vmovdqa ymm1, ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+3392], ymm2
	vpermq ymm9, ymm2, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+3968]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm2, 3
	vmovdqa ymm2, ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+3424], ymm3
	vpermq ymm9, ymm3, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4000]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm3, 3
	vmovdqa ymm3, ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+3456], ymm4
	vpermq ymm9, ymm4, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4032]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm4, 3
	vmovdqa ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+3488], ymm5
	vpermq ymm9, ymm5, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4064]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm5, 3
	vmovdqa ymm5, ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+3520], ymm6
	vpermq ymm9, ymm6, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4096]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm6, 3
	vmovdqa ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+3552], ymm7
	vpermq ymm9, ymm7, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4128]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm7, 3
	vmovdqa ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+3584], ymm8
	vpermq ymm9, ymm8, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4160]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm8, 3
	vmovdqa ymm8, ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 255
	vpaddq ymm10, ymm0, ymm0
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3328]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm0, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm0, ymm0, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3904]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm0, ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm9, ymm1, 255
	vpaddq ymm10, ymm1, ymm1
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3360]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm1, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm1, ymm1, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3936]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm1, ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm9, ymm2, 255
	vpaddq ymm10, ymm2, ymm2
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3392]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm2, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm2, ymm2, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3968]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm2, ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm9, ymm3, 255
	vpaddq ymm10, ymm3, ymm3
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3424]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm3, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm3, ymm3, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4000]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm3, ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm9, ymm4, 255
	vpaddq ymm10, ymm4, ymm4
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3456]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm4, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm4, ymm4, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4032]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm9, ymm5, 255
	vpaddq ymm10, ymm5, ymm5
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3488]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm5, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm5, ymm5, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4064]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm5, ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm9, ymm6, 255
	vpaddq ymm10, ymm6, ymm6
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3520]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm6, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm6, ymm6, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4096]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm9, ymm7, 255
	vpaddq ymm10, ymm7, ymm7
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3552]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm7, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm7, ymm7, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4128]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm9, ymm8, 255
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3584]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm8, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm8, ymm8, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4160]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm8, ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vmovdqu ymm13, YMMWORD PTR [r10+160]
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+4192]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm0, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm0, 255
	vpsubq ymm12, ymm0, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3616]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3616], ymm11
	vpblendd ymm10, ymm10, ymm0, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3328]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+3904], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4224]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm1, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm1, 255
	vpsubq ymm12, ymm1, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3648]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3648], ymm11
	vpblendd ymm10, ymm10, ymm1, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3360]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+3936], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4256]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm2, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm2, 255
	vpsubq ymm12, ymm2, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3680]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3680], ymm11
	vpblendd ymm10, ymm10, ymm2, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3392]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+3968], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4288]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm3, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm3, 255
	vpsubq ymm12, ymm3, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3712]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3712], ymm11
	vpblendd ymm10, ymm10, ymm3, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3424]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4320]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm4, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm4, 255
	vpsubq ymm12, ymm4, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3744]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3744], ymm11
	vpblendd ymm10, ymm10, ymm4, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3456]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4032], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4352]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm5, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm5, 255
	vpsubq ymm12, ymm5, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3776]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3776], ymm11
	vpblendd ymm10, ymm10, ymm5, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3488]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4064], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4384]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm6, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm6, 255
	vpsubq ymm12, ymm6, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3808]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3808], ymm11
	vpblendd ymm10, ymm10, ymm6, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3520]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4096], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4416]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm7, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm7, 255
	vpsubq ymm12, ymm7, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3840]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3840], ymm11
	vpblendd ymm10, ymm10, ymm7, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3552]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4128], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4448]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm8, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm8, 255
	vpsubq ymm12, ymm8, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3872]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3872], ymm11
	vpblendd ymm10, ymm10, ymm8, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3584]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4160], ymm10
	cmp rbx, 44
	jne 20b
	vmovdqu ymm0, YMMWORD PTR [rdi+3616]
	vmovdqu YMMWORD PTR [rdi+3904], ymm0
	vmovdqu ymm1, YMMWORD PTR [rdi+3648]
	vmovdqu YMMWORD PTR [rdi+3936], ymm1
	vmovdqu ymm2, YMMWORD PTR [rdi+3680]
	vmovdqu YMMWORD PTR [rdi+3968], ymm2
	vmovdqu ymm3, YMMWORD PTR [rdi+3712]
	vmovdqu YMMWORD PTR [rdi+4000], ymm3
	vmovdqu ymm4, YMMWORD PTR [rdi+3744]
	vmovdqu YMMWORD PTR [rdi+4032], ymm4
	vmovdqu ymm5, YMMWORD PTR [rdi+3776]
	vmovdqu YMMWORD PTR [rdi+4064], ymm5
	vmovdqu ymm6, YMMWORD PTR [rdi+3808]
	vmovdqu YMMWORD PTR [rdi+4096], ymm6
	vmovdqu ymm7, YMMWORD PTR [rdi+3840]
	vmovdqu YMMWORD PTR [rdi+4128], ymm7
	vmovdqu ymm8, YMMWORD PTR [rdi+3872]
	vmovdqu YMMWORD PTR [rdi+4160], ymm8
	xor eax, eax
	mov QWORD PTR [rdi+5088], rax
	mov QWORD PTR [rdi+5096], rax
	mov QWORD PTR [rdi+5104], rax
	mov QWORD PTR [rdi+5112], rax
	mov QWORD PTR [rdi+5120], rax
	mov QWORD PTR [rdi+5128], rax
	mov QWORD PTR [rdi+5136], rax
	mov QWORD PTR [rdi+5144], rax
	mov QWORD PTR [rdi+5152], rax
	mov QWORD PTR [rdi+5160], rax
	mov QWORD PTR [rdi+5168], rax
	mov QWORD PTR [rdi+5176], rax
	mov QWORD PTR [rdi+5184], rax
	mov QWORD PTR [rdi+5192], rax
	mov QWORD PTR [rdi+5200], rax
	mov QWORD PTR [rdi+5208], rax
	mov QWORD PTR [rdi+5216], rax
	mov QWORD PTR [rdi+5224], rax
	mov QWORD PTR [rdi+5232], rax
	mov QWORD PTR [rdi+5240], rax
	mov QWORD PTR [rdi+5248], rax
	mov QWORD PTR [rdi+5256], rax
	mov QWORD PTR [rdi+5264], rax
	mov QWORD PTR [rdi+5272], rax
	mov QWORD PTR [rdi+5280], rax
	mov QWORD PTR [rdi+5288], rax
	mov QWORD PTR [rdi+5296], rax
	mov QWORD PTR [rdi+5304], rax
	mov QWORD PTR [rdi+5312], rax
	mov QWORD PTR [rdi+5320], rax
	mov QWORD PTR [rdi+5328], rax
	mov QWORD PTR [rdi+5336], rax
	mov eax, 1
	mov QWORD PTR [rdi+5056], rax
	mov QWORD PTR [rdi+5064], rax
	mov QWORD PTR [rdi+5072], rax
	mov QWORD PTR [rdi+5080], rax
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3904]
	vpaddq ymm10, ymm0, ymm0
	vpermq ymm10, ymm10, 170
	vpblendd ymm0, ymm0, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5056]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3936]
	vpaddq ymm10, ymm1, ymm1
	vpermq ymm10, ymm10, 170
	vpblendd ymm1, ymm1, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5088]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3968]
	vpaddq ymm10, ymm2, ymm2
	vpermq ymm10, ymm10, 170
	vpblendd ymm2, ymm2, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5120]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+4000]
	vpaddq ymm10, ymm3, ymm3
	vpermq ymm10, ymm10, 170
	vpblendd ymm3, ymm3, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5152]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+4032]
	vpaddq ymm10, ymm4, ymm4
	vpermq ymm10, ymm10, 170
	vpblendd ymm4, ymm4, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5184]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+4064]
	vpaddq ymm10, ymm5, ymm5
	vpermq ymm10, ymm10, 170
	vpblendd ymm5, ymm5, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5216]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+4096]
	vpaddq ymm10, ymm6, ymm6
	vpermq ymm10, ymm10, 170
	vpblendd ymm6, ymm6, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5248]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+4128]
	vpaddq ymm10, ymm7, ymm7
	vpermq ymm10, ymm10, 170
	vpblendd ymm7, ymm7, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5280]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+4160]
	vpaddq ymm10, ymm8, ymm8
	vpermq ymm10, ymm10, 170
	vpblendd ymm8, ymm8, ymm10, 12
	vmovdqu ymm9, YMMWORD PTR [rdi+5312]
	vpblendd ymm9, ymm9, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3904]
	vpermq ymm11, ymm0, 0
	vpermq ymm9, ymm0, 85
	vpermq ymm0, ymm10, 255
	vpsubq ymm12, ymm0, ymm11
	vpaddq ymm11, ymm0, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm0, ymm0, ymm12, 3
	vpblendd ymm0, ymm0, ymm13, 48
	vpblendd ymm0, ymm0, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3936]
	vpermq ymm11, ymm1, 0
	vpermq ymm9, ymm1, 85
	vpermq ymm1, ymm10, 255
	vpsubq ymm12, ymm1, ymm11
	vpaddq ymm11, ymm1, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm1, ymm1, ymm12, 3
	vpblendd ymm1, ymm1, ymm13, 48
	vpblendd ymm1, ymm1, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+3968]
	vpermq ymm11, ymm2, 0
	vpermq ymm9, ymm2, 85
	vpermq ymm2, ymm10, 255
	vpsubq ymm12, ymm2, ymm11
	vpaddq ymm11, ymm2, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm2, ymm2, ymm12, 3
	vpblendd ymm2, ymm2, ymm13, 48
	vpblendd ymm2, ymm2, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4000]
	vpermq ymm11, ymm3, 0
	vpermq ymm9, ymm3, 85
	vpermq ymm3, ymm10, 255
	vpsubq ymm12, ymm3, ymm11
	vpaddq ymm11, ymm3, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm3, ymm3, ymm12, 3
	vpblendd ymm3, ymm3, ymm13, 48
	vpblendd ymm3, ymm3, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4032]
	vpermq ymm11, ymm4, 0
	vpermq ymm9, ymm4, 85
	vpermq ymm4, ymm10, 255
	vpsubq ymm12, ymm4, ymm11
	vpaddq ymm11, ymm4, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm4, ymm4, ymm12, 3
	vpblendd ymm4, ymm4, ymm13, 48
	vpblendd ymm4, ymm4, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4064]
	vpermq ymm11, ymm5, 0
	vpermq ymm9, ymm5, 85
	vpermq ymm5, ymm10, 255
	vpsubq ymm12, ymm5, ymm11
	vpaddq ymm11, ymm5, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm5, ymm5, ymm12, 3
	vpblendd ymm5, ymm5, ymm13, 48
	vpblendd ymm5, ymm5, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4096]
	vpermq ymm11, ymm6, 0
	vpermq ymm9, ymm6, 85
	vpermq ymm6, ymm10, 255
	vpsubq ymm12, ymm6, ymm11
	vpaddq ymm11, ymm6, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm6, ymm6, ymm12, 3
	vpblendd ymm6, ymm6, ymm13, 48
	vpblendd ymm6, ymm6, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4128]
	vpermq ymm11, ymm7, 0
	vpermq ymm9, ymm7, 85
	vpermq ymm7, ymm10, 255
	vpsubq ymm12, ymm7, ymm11
	vpaddq ymm11, ymm7, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm7, ymm7, ymm12, 3
	vpblendd ymm7, ymm7, ymm13, 48
	vpblendd ymm7, ymm7, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4160]
	vpermq ymm11, ymm8, 0
	vpermq ymm9, ymm8, 85
	vpermq ymm8, ymm10, 255
	vpsubq ymm12, ymm8, ymm11
	vpaddq ymm11, ymm8, ymm11
	vpaddq ymm13, ymm10, ymm10
	vpermq ymm14, ymm10, 0
	vpblendd ymm8, ymm8, ymm12, 3
	vpblendd ymm8, ymm8, ymm13, 48
	vpblendd ymm8, ymm8, ymm9, 192
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+3904]
	vpaddq ymm11, ymm0, ymm0
	vpaddq ymm11, ymm11, ymm0
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3328], ymm11
	vpermq ymm0, ymm0, 170
	vpblendd ymm0, ymm0, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+3936]
	vpaddq ymm11, ymm1, ymm1
	vpaddq ymm11, ymm11, ymm1
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3360], ymm11
	vpermq ymm1, ymm1, 170
	vpblendd ymm1, ymm1, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+3968]
	vpaddq ymm11, ymm2, ymm2
	vpaddq ymm11, ymm11, ymm2
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3392], ymm11
	vpermq ymm2, ymm2, 170
	vpblendd ymm2, ymm2, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+4000]
	vpaddq ymm11, ymm3, ymm3
	vpaddq ymm11, ymm11, ymm3
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3424], ymm11
	vpermq ymm3, ymm3, 170
	vpblendd ymm3, ymm3, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+4032]
	vpaddq ymm11, ymm4, ymm4
	vpaddq ymm11, ymm11, ymm4
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3456], ymm11
	vpermq ymm4, ymm4, 170
	vpblendd ymm4, ymm4, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+4064]
	vpaddq ymm11, ymm5, ymm5
	vpaddq ymm11, ymm11, ymm5
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3488], ymm11
	vpermq ymm5, ymm5, 170
	vpblendd ymm5, ymm5, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+4096]
	vpaddq ymm11, ymm6, ymm6
	vpaddq ymm11, ymm11, ymm6
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3520], ymm11
	vpermq ymm6, ymm6, 170
	vpblendd ymm6, ymm6, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+4128]
	vpaddq ymm11, ymm7, ymm7
	vpaddq ymm11, ymm11, ymm7
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3552], ymm11
	vpermq ymm7, ymm7, 170
	vpblendd ymm7, ymm7, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+4160]
	vpaddq ymm11, ymm8, ymm8
	vpaddq ymm11, ymm11, ymm8
	vpermq ymm11, ymm11, 0
	vmovdqu YMMWORD PTR [rdi+3584], ymm11
	vpermq ymm8, ymm8, 170
	vpblendd ymm8, ymm8, ymm11, 3
	vmovdqa ymm9, ymm11
	vpblendd ymm9, ymm9, ymm10, 60
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+4192]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm0, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm0, ymm0, ymm12, 192
	vpblendd ymm0, ymm0, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+3904], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4224]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm1, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm1, ymm1, ymm12, 192
	vpblendd ymm1, ymm1, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+3936], ymm1
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4256]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm2, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm2, ymm2, ymm12, 192
	vpblendd ymm2, ymm2, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+3968], ymm2
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4288]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm3, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm3, ymm3, ymm12, 192
	vpblendd ymm3, ymm3, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+4000], ymm3
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4320]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm4, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm4, ymm4, ymm12, 192
	vpblendd ymm4, ymm4, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+4032], ymm4
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4352]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm5, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm5, ymm5, ymm12, 192
	vpblendd ymm5, ymm5, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+4064], ymm5
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4384]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm6, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm6, ymm6, ymm12, 192
	vpblendd ymm6, ymm6, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+4096], ymm6
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4416]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm7, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm7, ymm7, ymm12, 192
	vpblendd ymm7, ymm7, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+4128], ymm7
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm10, YMMWORD PTR [rdi+4448]
	vpermq ymm14, ymm10, 255
	vpermq ymm10, ymm10, 85
	vpermq ymm11, ymm8, 0
	vpaddq ymm12, ymm10, ymm10
	vpsubq ymm12, ymm11, ymm12
	vpsubq ymm13, ymm10, ymm12
	vpblendd ymm8, ymm8, ymm12, 192
	vpblendd ymm8, ymm8, ymm14, 3
	vmovdqu YMMWORD PTR [rdi+4160], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 0
	vmovdqa ymm9, ymm13
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3904]
	vpermq ymm11, ymm0, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3904], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3936]
	vpermq ymm11, ymm1, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3936], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3968]
	vpermq ymm11, ymm2, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3968], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4000]
	vpermq ymm11, ymm3, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4032]
	vpermq ymm11, ymm4, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+4032], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4064]
	vpermq ymm11, ymm5, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+4064], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4096]
	vpermq ymm11, ymm6, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+4096], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4128]
	vpermq ymm11, ymm7, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+4128], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4160]
	vpermq ymm11, ymm8, 0
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+4160], ymm10
	vmovdqu ymm0, YMMWORD PTR [rdi+3904]
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vmovdqu ymm1, YMMWORD PTR [rdi+3936]
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vmovdqu ymm2, YMMWORD PTR [rdi+3968]
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vmovdqu ymm3, YMMWORD PTR [rdi+4000]
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vmovdqu ymm4, YMMWORD PTR [rdi+4032]
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vmovdqu ymm5, YMMWORD PTR [rdi+4064]
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vmovdqu ymm6, YMMWORD PTR [rdi+4096]
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vmovdqu ymm7, YMMWORD PTR [rdi+4128]
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vmovdqu ymm8, YMMWORD PTR [rdi+4160]
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	sub rbx, 1
	xor r12d, r12d
	sub r12, 1
22:
	mov QWORD PTR [r10+160], r12
	mov QWORD PTR [r10+168], r12
	mov QWORD PTR [r10+176], r12
	mov QWORD PTR [r10+184], r12
	add rbx, 1
	cmp rbx, 88
	je 23f
	call {vg_p521_hcomb_point_avx2}
23:
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3616]
	vmovdqu ymm10, YMMWORD PTR [rdi+3904]
	vmovdqu ymm9, YMMWORD PTR [rdi+3328]
	vpblendd ymm0, ymm0, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3648]
	vmovdqu ymm10, YMMWORD PTR [rdi+3936]
	vmovdqu ymm9, YMMWORD PTR [rdi+3360]
	vpblendd ymm1, ymm1, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3680]
	vmovdqu ymm10, YMMWORD PTR [rdi+3968]
	vmovdqu ymm9, YMMWORD PTR [rdi+3392]
	vpblendd ymm2, ymm2, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+3712]
	vmovdqu ymm10, YMMWORD PTR [rdi+4000]
	vmovdqu ymm9, YMMWORD PTR [rdi+3424]
	vpblendd ymm3, ymm3, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+3744]
	vmovdqu ymm10, YMMWORD PTR [rdi+4032]
	vmovdqu ymm9, YMMWORD PTR [rdi+3456]
	vpblendd ymm4, ymm4, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+3776]
	vmovdqu ymm10, YMMWORD PTR [rdi+4064]
	vmovdqu ymm9, YMMWORD PTR [rdi+3488]
	vpblendd ymm5, ymm5, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+3808]
	vmovdqu ymm10, YMMWORD PTR [rdi+4096]
	vmovdqu ymm9, YMMWORD PTR [rdi+3520]
	vpblendd ymm6, ymm6, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+3840]
	vmovdqu ymm10, YMMWORD PTR [rdi+4128]
	vmovdqu ymm9, YMMWORD PTR [rdi+3552]
	vpblendd ymm7, ymm7, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+3872]
	vmovdqu ymm10, YMMWORD PTR [rdi+4160]
	vmovdqu ymm9, YMMWORD PTR [rdi+3584]
	vpblendd ymm8, ymm8, ymm10, 240
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+3328], ymm0
	vpermq ymm9, ymm0, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+3904]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm0, 3
	vmovdqa ymm0, ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+3360], ymm1
	vpermq ymm9, ymm1, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+3936]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm1, 3
	vmovdqa ymm1, ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+3392], ymm2
	vpermq ymm9, ymm2, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+3968]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm2, 3
	vmovdqa ymm2, ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+3424], ymm3
	vpermq ymm9, ymm3, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4000]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm3, 3
	vmovdqa ymm3, ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+3456], ymm4
	vpermq ymm9, ymm4, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4032]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm4, 3
	vmovdqa ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+3488], ymm5
	vpermq ymm9, ymm5, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4064]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm5, 3
	vmovdqa ymm5, ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+3520], ymm6
	vpermq ymm9, ymm6, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4096]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm6, 3
	vmovdqa ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+3552], ymm7
	vpermq ymm9, ymm7, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4128]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm7, 3
	vmovdqa ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+3584], ymm8
	vpermq ymm9, ymm8, 255
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm10, ymm10, 48
	vmovdqu ymm11, YMMWORD PTR [rdi+4160]
	vpblendd ymm10, ymm10, ymm11, 192
	vpblendd ymm10, ymm10, ymm8, 3
	vmovdqa ymm8, ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm9, ymm0, 255
	vpaddq ymm10, ymm0, ymm0
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3328]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm0, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm0, ymm0, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3904]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm0, ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm9, ymm1, 255
	vpaddq ymm10, ymm1, ymm1
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3360]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm1, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm1, ymm1, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3936]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm1, ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm9, ymm2, 255
	vpaddq ymm10, ymm2, ymm2
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3392]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm2, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm2, ymm2, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3968]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm2, ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm9, ymm3, 255
	vpaddq ymm10, ymm3, ymm3
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3424]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm3, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm3, ymm3, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4000]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm3, ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm9, ymm4, 255
	vpaddq ymm10, ymm4, ymm4
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3456]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm4, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm4, ymm4, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4032]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm9, ymm5, 255
	vpaddq ymm10, ymm5, ymm5
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3488]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm5, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm5, ymm5, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4064]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm5, ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm9, ymm6, 255
	vpaddq ymm10, ymm6, ymm6
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3520]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm6, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm6, ymm6, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4096]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm9, ymm7, 255
	vpaddq ymm10, ymm7, ymm7
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3552]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm7, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm7, ymm7, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4128]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm9, ymm8, 255
	vpaddq ymm10, ymm8, ymm8
	vpaddq ymm10, ymm10, ymm9
	vmovdqu ymm11, YMMWORD PTR [rdi+3584]
	vpsubq ymm10, ymm11, ymm10
	vpsubq ymm12, ymm8, ymm10
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm8, ymm8, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm10, ymm10, 149
	vpblendd ymm10, ymm10, ymm11, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+4160]
	vpblendd ymm10, ymm10, ymm12, 48
	vmovdqa ymm8, ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vmovdqu ymm13, YMMWORD PTR [r10+160]
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+4192]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm0, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm0, 255
	vpsubq ymm12, ymm0, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3616]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3616], ymm11
	vpblendd ymm10, ymm10, ymm0, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3328]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+3904], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4224]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm1, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm1, 255
	vpsubq ymm12, ymm1, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3648]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3648], ymm11
	vpblendd ymm10, ymm10, ymm1, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3360]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+3936], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4256]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm2, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm2, 255
	vpsubq ymm12, ymm2, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3680]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3680], ymm11
	vpblendd ymm10, ymm10, ymm2, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3392]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+3968], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4288]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm3, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm3, 255
	vpsubq ymm12, ymm3, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3712]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3712], ymm11
	vpblendd ymm10, ymm10, ymm3, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3424]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4320]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm4, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm4, 255
	vpsubq ymm12, ymm4, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3744]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3744], ymm11
	vpblendd ymm10, ymm10, ymm4, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3456]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4032], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4352]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm5, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm5, 255
	vpsubq ymm12, ymm5, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3776]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3776], ymm11
	vpblendd ymm10, ymm10, ymm5, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3488]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4064], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4384]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm6, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm6, 255
	vpsubq ymm12, ymm6, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3808]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3808], ymm11
	vpblendd ymm10, ymm10, ymm6, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3520]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4096], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4416]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm7, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm7, 255
	vpsubq ymm12, ymm7, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3840]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3840], ymm11
	vpblendd ymm10, ymm10, ymm7, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3552]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4128], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4448]
	vmovdqa ymm11, ymm10
	vpblendd ymm11, ymm11, ymm8, 3
	vpermq ymm11, ymm11, 161
	vpermq ymm12, ymm8, 255
	vpsubq ymm12, ymm8, ymm12
	vpblendd ymm11, ymm11, ymm12, 48
	vmovdqu ymm12, YMMWORD PTR [rdi+3872]
	vpsubq ymm12, ymm12, ymm11
	vpand ymm12, ymm12, ymm13
	vpaddq ymm11, ymm11, ymm12
	vmovdqu YMMWORD PTR [rdi+3872], ymm11
	vpblendd ymm10, ymm10, ymm8, 12
	vmovdqu ymm12, YMMWORD PTR [rdi+3584]
	vpsubq ymm12, ymm12, ymm10
	vpand ymm12, ymm12, ymm13
	vpaddq ymm10, ymm10, ymm12
	vpermq ymm10, ymm10, 21
	vpsubq ymm10, ymm10, ymm11
	vmovdqu YMMWORD PTR [rdi+4160], ymm10
	cmp rbx, 88
	jne 22b
	vmovdqu ymm0, YMMWORD PTR [rdi+3616]
	vpermq ymm9, ymm0, 81
	vpermq ymm0, ymm0, 11
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3648]
	vpermq ymm9, ymm1, 81
	vpermq ymm1, ymm1, 11
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3680]
	vpermq ymm9, ymm2, 81
	vpermq ymm2, ymm2, 11
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+3712]
	vpermq ymm9, ymm3, 81
	vpermq ymm3, ymm3, 11
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+3744]
	vpermq ymm9, ymm4, 81
	vpermq ymm4, ymm4, 11
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+3776]
	vpermq ymm9, ymm5, 81
	vpermq ymm5, ymm5, 11
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+3808]
	vpermq ymm9, ymm6, 81
	vpermq ymm6, ymm6, 11
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+3840]
	vpermq ymm9, ymm7, 81
	vpermq ymm7, ymm7, 11
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+3872]
	vpermq ymm9, ymm8, 81
	vpermq ymm8, ymm8, 11
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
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
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov r12, rsi
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	mov rsi, r12
	mov rbx, QWORD PTR [rdi+2152]
	mov rbp, QWORD PTR [rdi+2160]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6
