// The functions of `src/internal/vg_p521_mul_base_avx2_noadx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_base_avx2_noadx:
	.cfi_startproc
	.cfi_undefined 3
	.cfi_undefined 6
	.cfi_undefined 12
	.cfi_undefined 13
	.cfi_undefined 14
	.cfi_undefined 15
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
	add rbx, 43
	call {vg_p521_hcomb_point_avx2}
	vmovdqu ymm10, YMMWORD PTR [rdi+3328]
	vmovdqu YMMWORD PTR [rdi+5888], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3360]
	vmovdqu YMMWORD PTR [rdi+5920], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3392]
	vmovdqu YMMWORD PTR [rdi+5952], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3424]
	vmovdqu YMMWORD PTR [rdi+5984], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3456]
	vmovdqu YMMWORD PTR [rdi+6016], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3488]
	vmovdqu YMMWORD PTR [rdi+6048], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3520]
	vmovdqu YMMWORD PTR [rdi+6080], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3552]
	vmovdqu YMMWORD PTR [rdi+6112], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3584]
	vmovdqu YMMWORD PTR [rdi+6144], ymm10
	add rbx, 44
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
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3328]
	vmovdqu YMMWORD PTR [rdi+6176], ymm10
	vpermq ymm0, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+5888]
	vpermq ymm11, ymm11, 16
	vpblendd ymm0, ymm0, ymm11, 60
	vmovdqu ymm10, YMMWORD PTR [rdi+3360]
	vmovdqu YMMWORD PTR [rdi+6208], ymm10
	vpermq ymm1, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+5920]
	vpermq ymm11, ymm11, 16
	vpblendd ymm1, ymm1, ymm11, 60
	vmovdqu ymm10, YMMWORD PTR [rdi+3392]
	vmovdqu YMMWORD PTR [rdi+6240], ymm10
	vpermq ymm2, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+5952]
	vpermq ymm11, ymm11, 16
	vpblendd ymm2, ymm2, ymm11, 60
	vmovdqu ymm10, YMMWORD PTR [rdi+3424]
	vmovdqu YMMWORD PTR [rdi+6272], ymm10
	vpermq ymm3, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+5984]
	vpermq ymm11, ymm11, 16
	vpblendd ymm3, ymm3, ymm11, 60
	vmovdqu ymm10, YMMWORD PTR [rdi+3456]
	vmovdqu YMMWORD PTR [rdi+6304], ymm10
	vpermq ymm4, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+6016]
	vpermq ymm11, ymm11, 16
	vpblendd ymm4, ymm4, ymm11, 60
	vmovdqu ymm10, YMMWORD PTR [rdi+3488]
	vmovdqu YMMWORD PTR [rdi+6336], ymm10
	vpermq ymm5, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+6048]
	vpermq ymm11, ymm11, 16
	vpblendd ymm5, ymm5, ymm11, 60
	vmovdqu ymm10, YMMWORD PTR [rdi+3520]
	vmovdqu YMMWORD PTR [rdi+6368], ymm10
	vpermq ymm6, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+6080]
	vpermq ymm11, ymm11, 16
	vpblendd ymm6, ymm6, ymm11, 60
	vmovdqu ymm10, YMMWORD PTR [rdi+3552]
	vmovdqu YMMWORD PTR [rdi+6400], ymm10
	vpermq ymm7, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+6112]
	vpermq ymm11, ymm11, 16
	vpblendd ymm7, ymm7, ymm11, 60
	vmovdqu ymm10, YMMWORD PTR [rdi+3584]
	vmovdqu YMMWORD PTR [rdi+6432], ymm10
	vpermq ymm8, ymm10, 63
	vmovdqu ymm11, YMMWORD PTR [rdi+6144]
	vpermq ymm11, ymm11, 16
	vpblendd ymm8, ymm8, ymm11, 60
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
	call {vg_p521_mul4_avx2}
	vpermq ymm10, ymm0, 96
	vmovdqu YMMWORD PTR [rdi+3904], ymm10
	vpermq ymm11, ymm0, 192
	vmovdqu YMMWORD PTR [rdi+3616], ymm11
	vpermq ymm10, ymm1, 96
	vmovdqu YMMWORD PTR [rdi+3936], ymm10
	vpermq ymm11, ymm1, 192
	vmovdqu YMMWORD PTR [rdi+3648], ymm11
	vpermq ymm10, ymm2, 96
	vmovdqu YMMWORD PTR [rdi+3968], ymm10
	vpermq ymm11, ymm2, 192
	vmovdqu YMMWORD PTR [rdi+3680], ymm11
	vpermq ymm10, ymm3, 96
	vmovdqu YMMWORD PTR [rdi+4000], ymm10
	vpermq ymm11, ymm3, 192
	vmovdqu YMMWORD PTR [rdi+3712], ymm11
	vpermq ymm10, ymm4, 96
	vmovdqu YMMWORD PTR [rdi+4032], ymm10
	vpermq ymm11, ymm4, 192
	vmovdqu YMMWORD PTR [rdi+3744], ymm11
	vpermq ymm10, ymm5, 96
	vmovdqu YMMWORD PTR [rdi+4064], ymm10
	vpermq ymm11, ymm5, 192
	vmovdqu YMMWORD PTR [rdi+3776], ymm11
	vpermq ymm10, ymm6, 96
	vmovdqu YMMWORD PTR [rdi+4096], ymm10
	vpermq ymm11, ymm6, 192
	vmovdqu YMMWORD PTR [rdi+3808], ymm11
	vpermq ymm10, ymm7, 96
	vmovdqu YMMWORD PTR [rdi+4128], ymm10
	vpermq ymm11, ymm7, 192
	vmovdqu YMMWORD PTR [rdi+3840], ymm11
	vpermq ymm10, ymm8, 96
	vmovdqu YMMWORD PTR [rdi+4160], ymm10
	vpermq ymm11, ymm8, 192
	vmovdqu YMMWORD PTR [rdi+3872], ymm11
	sub rbx, 1
	call {vg_p521_hcomb_point_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3328]
	vpblendd ymm0, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6184]
	vpblendd ymm0, ymm0, ymm11, 192
	vmovdqu ymm10, YMMWORD PTR [rdi+3360]
	vpblendd ymm1, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6216]
	vpblendd ymm1, ymm1, ymm11, 192
	vmovdqu ymm10, YMMWORD PTR [rdi+3392]
	vpblendd ymm2, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6248]
	vpblendd ymm2, ymm2, ymm11, 192
	vmovdqu ymm10, YMMWORD PTR [rdi+3424]
	vpblendd ymm3, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6280]
	vpblendd ymm3, ymm3, ymm11, 192
	vmovdqu ymm10, YMMWORD PTR [rdi+3456]
	vpblendd ymm4, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6312]
	vpblendd ymm4, ymm4, ymm11, 192
	vmovdqu ymm10, YMMWORD PTR [rdi+3488]
	vpblendd ymm5, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6344]
	vpblendd ymm5, ymm5, ymm11, 192
	vmovdqu ymm10, YMMWORD PTR [rdi+3520]
	vpblendd ymm6, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6376]
	vpblendd ymm6, ymm6, ymm11, 192
	vmovdqu ymm10, YMMWORD PTR [rdi+3552]
	vpblendd ymm7, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6408]
	vpblendd ymm7, ymm7, ymm11, 192
	vmovdqu ymm10, YMMWORD PTR [rdi+3584]
	vpblendd ymm8, ymm15, ymm10, 15
	vpbroadcastq ymm11, QWORD PTR [rdi+6440]
	vpblendd ymm8, ymm8, ymm11, 192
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
	call {vg_p521_mul4_avx2}
20:
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm11, ymm0, 255
	vpsubq ymm11, ymm11, ymm0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3616], ymm10
	vpermq ymm12, ymm0, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4192], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm11, ymm1, 255
	vpsubq ymm11, ymm11, ymm1
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3648], ymm10
	vpermq ymm12, ymm1, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4224], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm11, ymm2, 255
	vpsubq ymm11, ymm11, ymm2
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3680], ymm10
	vpermq ymm12, ymm2, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4256], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm11, ymm3, 255
	vpsubq ymm11, ymm11, ymm3
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3712], ymm10
	vpermq ymm12, ymm3, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4288], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm11, ymm4, 255
	vpsubq ymm11, ymm11, ymm4
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3744], ymm10
	vpermq ymm12, ymm4, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4320], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm11, ymm5, 255
	vpsubq ymm11, ymm11, ymm5
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3776], ymm10
	vpermq ymm12, ymm5, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4352], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm11, ymm6, 255
	vpsubq ymm11, ymm11, ymm6
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3808], ymm10
	vpermq ymm12, ymm6, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4384], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm11, ymm7, 255
	vpsubq ymm11, ymm11, ymm7
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3840], ymm10
	vpermq ymm12, ymm7, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4416], ymm12
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm11, ymm8, 255
	vpsubq ymm11, ymm11, ymm8
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3872], ymm10
	vpermq ymm12, ymm8, 64
	vpermq ymm13, ymm10, 191
	vpsubq ymm12, ymm12, ymm13
	vmovdqu YMMWORD PTR [rdi+4448], ymm12
	sub rbx, 44
	call {vg_p521_hcomb_point_avx2}
	add rbx, 44
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3904]
	vmovdqu ymm10, YMMWORD PTR [rdi+4192]
	vpblendd ymm0, ymm0, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3328]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3936]
	vmovdqu ymm10, YMMWORD PTR [rdi+4224]
	vpblendd ymm1, ymm1, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3360]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3968]
	vmovdqu ymm10, YMMWORD PTR [rdi+4256]
	vpblendd ymm2, ymm2, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3392]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+4000]
	vmovdqu ymm10, YMMWORD PTR [rdi+4288]
	vpblendd ymm3, ymm3, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3424]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+4032]
	vmovdqu ymm10, YMMWORD PTR [rdi+4320]
	vpblendd ymm4, ymm4, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3456]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+4064]
	vmovdqu ymm10, YMMWORD PTR [rdi+4352]
	vpblendd ymm5, ymm5, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3488]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+4096]
	vmovdqu ymm10, YMMWORD PTR [rdi+4384]
	vpblendd ymm6, ymm6, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3520]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+4128]
	vmovdqu ymm10, YMMWORD PTR [rdi+4416]
	vpblendd ymm7, ymm7, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3552]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+4160]
	vmovdqu ymm10, YMMWORD PTR [rdi+4448]
	vpblendd ymm8, ymm8, ymm10, 240
	vmovdqu ymm9, YMMWORD PTR [rdi+3584]
	vpblendd ymm9, ymm9, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+6176], ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+3904]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm0, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4192]
	vmovdqu ymm13, YMMWORD PTR [rdi+3616]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5888], ymm12
	vpermq ymm9, ymm0, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm0, ymm12
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+6208], ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+3936]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm1, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4224]
	vmovdqu ymm13, YMMWORD PTR [rdi+3648]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5920], ymm12
	vpermq ymm9, ymm1, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm1, ymm12
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+6240], ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+3968]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm2, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4256]
	vmovdqu ymm13, YMMWORD PTR [rdi+3680]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5952], ymm12
	vpermq ymm9, ymm2, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm2, ymm12
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+6272], ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+4000]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm3, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4288]
	vmovdqu ymm13, YMMWORD PTR [rdi+3712]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5984], ymm12
	vpermq ymm9, ymm3, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm3, ymm12
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+6304], ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+4032]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm4, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4320]
	vmovdqu ymm13, YMMWORD PTR [rdi+3744]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+6016], ymm12
	vpermq ymm9, ymm4, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm4, ymm12
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+6336], ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+4064]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm5, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4352]
	vmovdqu ymm13, YMMWORD PTR [rdi+3776]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+6048], ymm12
	vpermq ymm9, ymm5, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm5, ymm12
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+6368], ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+4096]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm6, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4384]
	vmovdqu ymm13, YMMWORD PTR [rdi+3808]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+6080], ymm12
	vpermq ymm9, ymm6, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm6, ymm12
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+6400], ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+4128]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm7, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4416]
	vmovdqu ymm13, YMMWORD PTR [rdi+3840]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+6112], ymm12
	vpermq ymm9, ymm7, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm7, ymm12
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+6432], ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+4160]
	vpermq ymm11, ymm10, 187
	vpsubq ymm11, ymm8, ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+4448]
	vmovdqu ymm13, YMMWORD PTR [rdi+3872]
	vpblendd ymm12, ymm12, ymm13, 192
	vpblendd ymm12, ymm12, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+6144], ymm12
	vpermq ymm9, ymm8, 170
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqa ymm8, ymm12
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+6464], ymm0
	vmovdqu ymm11, YMMWORD PTR [rdi+3904]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+5888]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3616]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm0, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6192]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm0, ymm11
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+6496], ymm1
	vmovdqu ymm11, YMMWORD PTR [rdi+3936]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+5920]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3648]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm1, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6224]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm1, ymm11
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+6528], ymm2
	vmovdqu ymm11, YMMWORD PTR [rdi+3968]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+5952]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3680]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm2, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6256]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm2, ymm11
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+6560], ymm3
	vmovdqu ymm11, YMMWORD PTR [rdi+4000]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+5984]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3712]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm3, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6288]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm3, ymm11
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+6592], ymm4
	vmovdqu ymm11, YMMWORD PTR [rdi+4032]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+6016]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3744]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm4, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6320]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm4, ymm11
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+6624], ymm5
	vmovdqu ymm11, YMMWORD PTR [rdi+4064]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+6048]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3776]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm5, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6352]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm5, ymm11
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+6656], ymm6
	vmovdqu ymm11, YMMWORD PTR [rdi+4096]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+6080]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3808]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm6, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6384]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm6, ymm11
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+6688], ymm7
	vmovdqu ymm11, YMMWORD PTR [rdi+4128]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+6112]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3840]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm7, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6416]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm7, ymm11
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+6720], ymm8
	vmovdqu ymm11, YMMWORD PTR [rdi+4160]
	vpermq ymm11, ymm11, 12
	vpbroadcastq ymm12, QWORD PTR [rdi+6144]
	vpblendd ymm11, ymm11, ymm12, 48
	vpbroadcastq ymm13, QWORD PTR [rdi+3872]
	vpblendd ymm11, ymm11, ymm13, 192
	vpermq ymm9, ymm8, 0
	vpbroadcastq ymm14, QWORD PTR [rdi+6448]
	vpblendd ymm9, ymm9, ymm14, 192
	vmovdqa ymm8, ymm11
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpbroadcastq ymm10, QWORD PTR [rdi+6472]
	vpermq ymm11, ymm0, 170
	vpermq ymm12, ymm0, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+3904]
	vpblendd ymm14, ymm14, ymm0, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+3904], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3616]
	vpermq ymm12, ymm0, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3616], ymm15
	vpermq ymm9, ymm0, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6480]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpbroadcastq ymm10, QWORD PTR [rdi+6504]
	vpermq ymm11, ymm1, 170
	vpermq ymm12, ymm1, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+3936]
	vpblendd ymm14, ymm14, ymm1, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+3936], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3648]
	vpermq ymm12, ymm1, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3648], ymm15
	vpermq ymm9, ymm1, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6512]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpbroadcastq ymm10, QWORD PTR [rdi+6536]
	vpermq ymm11, ymm2, 170
	vpermq ymm12, ymm2, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+3968]
	vpblendd ymm14, ymm14, ymm2, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+3968], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3680]
	vpermq ymm12, ymm2, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3680], ymm15
	vpermq ymm9, ymm2, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6544]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpbroadcastq ymm10, QWORD PTR [rdi+6568]
	vpermq ymm11, ymm3, 170
	vpermq ymm12, ymm3, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+4000]
	vpblendd ymm14, ymm14, ymm3, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+4000], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3712]
	vpermq ymm12, ymm3, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3712], ymm15
	vpermq ymm9, ymm3, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6576]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpbroadcastq ymm10, QWORD PTR [rdi+6600]
	vpermq ymm11, ymm4, 170
	vpermq ymm12, ymm4, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+4032]
	vpblendd ymm14, ymm14, ymm4, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+4032], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3744]
	vpermq ymm12, ymm4, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3744], ymm15
	vpermq ymm9, ymm4, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6608]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpbroadcastq ymm10, QWORD PTR [rdi+6632]
	vpermq ymm11, ymm5, 170
	vpermq ymm12, ymm5, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+4064]
	vpblendd ymm14, ymm14, ymm5, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+4064], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3776]
	vpermq ymm12, ymm5, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3776], ymm15
	vpermq ymm9, ymm5, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6640]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpbroadcastq ymm10, QWORD PTR [rdi+6664]
	vpermq ymm11, ymm6, 170
	vpermq ymm12, ymm6, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+4096]
	vpblendd ymm14, ymm14, ymm6, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+4096], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3808]
	vpermq ymm12, ymm6, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3808], ymm15
	vpermq ymm9, ymm6, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6672]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpbroadcastq ymm10, QWORD PTR [rdi+6696]
	vpermq ymm11, ymm7, 170
	vpermq ymm12, ymm7, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+4128]
	vpblendd ymm14, ymm14, ymm7, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+4128], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3840]
	vpermq ymm12, ymm7, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3840], ymm15
	vpermq ymm9, ymm7, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6704]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpbroadcastq ymm10, QWORD PTR [rdi+6728]
	vpermq ymm11, ymm8, 170
	vpermq ymm12, ymm8, 85
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm10, ymm10, ymm12
	vpsubq ymm13, ymm12, ymm10
	vmovdqu ymm14, YMMWORD PTR [rdi+4160]
	vpblendd ymm14, ymm14, ymm8, 3
	vpblendd ymm14, ymm14, ymm10, 192
	vmovdqu YMMWORD PTR [rdi+4160], ymm14
	vmovdqu ymm15, YMMWORD PTR [rdi+3872]
	vpermq ymm12, ymm8, 255
	vpblendd ymm15, ymm15, ymm12, 3
	vmovdqu YMMWORD PTR [rdi+3872], ymm15
	vpermq ymm9, ymm8, 170
	vpblendd ymm9, ymm9, ymm13, 3
	vpbroadcastq ymm12, QWORD PTR [rdi+6736]
	vpblendd ymm9, ymm9, ymm12, 192
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	sub rbx, 1
	cmp rbx, 43
	je 21f
	call {vg_p521_hcomb_point_avx2}
21:
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3904]
	vpbroadcastq ymm10, QWORD PTR [rdi+5896]
	vpblendd ymm0, ymm0, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3624]
	vpblendd ymm0, ymm0, ymm11, 192
	vmovdqu ymm1, YMMWORD PTR [rdi+3936]
	vpbroadcastq ymm10, QWORD PTR [rdi+5928]
	vpblendd ymm1, ymm1, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3656]
	vpblendd ymm1, ymm1, ymm11, 192
	vmovdqu ymm2, YMMWORD PTR [rdi+3968]
	vpbroadcastq ymm10, QWORD PTR [rdi+5960]
	vpblendd ymm2, ymm2, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3688]
	vpblendd ymm2, ymm2, ymm11, 192
	vmovdqu ymm3, YMMWORD PTR [rdi+4000]
	vpbroadcastq ymm10, QWORD PTR [rdi+5992]
	vpblendd ymm3, ymm3, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3720]
	vpblendd ymm3, ymm3, ymm11, 192
	vmovdqu ymm4, YMMWORD PTR [rdi+4032]
	vpbroadcastq ymm10, QWORD PTR [rdi+6024]
	vpblendd ymm4, ymm4, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3752]
	vpblendd ymm4, ymm4, ymm11, 192
	vmovdqu ymm5, YMMWORD PTR [rdi+4064]
	vpbroadcastq ymm10, QWORD PTR [rdi+6056]
	vpblendd ymm5, ymm5, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3784]
	vpblendd ymm5, ymm5, ymm11, 192
	vmovdqu ymm6, YMMWORD PTR [rdi+4096]
	vpbroadcastq ymm10, QWORD PTR [rdi+6088]
	vpblendd ymm6, ymm6, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3816]
	vpblendd ymm6, ymm6, ymm11, 192
	vmovdqu ymm7, YMMWORD PTR [rdi+4128]
	vpbroadcastq ymm10, QWORD PTR [rdi+6120]
	vpblendd ymm7, ymm7, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3848]
	vpblendd ymm7, ymm7, ymm11, 192
	vmovdqu ymm8, YMMWORD PTR [rdi+4160]
	vpbroadcastq ymm10, QWORD PTR [rdi+6152]
	vpblendd ymm8, ymm8, ymm10, 3
	vpbroadcastq ymm11, QWORD PTR [rdi+3880]
	vpblendd ymm8, ymm8, ymm11, 192
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 0
	vpsubq ymm10, ymm10, ymm0
	vmovdqu ymm11, YMMWORD PTR [rdi+3904]
	vpblendd ymm11, ymm11, ymm0, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+3904], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6464]
	vpbroadcastq ymm13, QWORD PTR [rdi+6200]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm11, ymm0, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3616], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4192]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3328]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm0, ymm10
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 0
	vpsubq ymm10, ymm10, ymm1
	vmovdqu ymm11, YMMWORD PTR [rdi+3936]
	vpblendd ymm11, ymm11, ymm1, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+3936], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6496]
	vpbroadcastq ymm13, QWORD PTR [rdi+6232]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm11, ymm1, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3648], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4224]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3360]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm1, ymm10
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 0
	vpsubq ymm10, ymm10, ymm2
	vmovdqu ymm11, YMMWORD PTR [rdi+3968]
	vpblendd ymm11, ymm11, ymm2, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+3968], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6528]
	vpbroadcastq ymm13, QWORD PTR [rdi+6264]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm11, ymm2, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3680], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4256]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3392]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm2, ymm10
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 0
	vpsubq ymm10, ymm10, ymm3
	vmovdqu ymm11, YMMWORD PTR [rdi+4000]
	vpblendd ymm11, ymm11, ymm3, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4000], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6560]
	vpbroadcastq ymm13, QWORD PTR [rdi+6296]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm11, ymm3, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3712], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4288]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3424]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm3, ymm10
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 0
	vpsubq ymm10, ymm10, ymm4
	vmovdqu ymm11, YMMWORD PTR [rdi+4032]
	vpblendd ymm11, ymm11, ymm4, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4032], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6592]
	vpbroadcastq ymm13, QWORD PTR [rdi+6328]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm11, ymm4, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3744], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4320]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3456]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm4, ymm10
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 0
	vpsubq ymm10, ymm10, ymm5
	vmovdqu ymm11, YMMWORD PTR [rdi+4064]
	vpblendd ymm11, ymm11, ymm5, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4064], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6624]
	vpbroadcastq ymm13, QWORD PTR [rdi+6360]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm11, ymm5, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3776], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4352]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3488]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm5, ymm10
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 0
	vpsubq ymm10, ymm10, ymm6
	vmovdqu ymm11, YMMWORD PTR [rdi+4096]
	vpblendd ymm11, ymm11, ymm6, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4096], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6656]
	vpbroadcastq ymm13, QWORD PTR [rdi+6392]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm11, ymm6, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3808], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4384]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3520]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm6, ymm10
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 0
	vpsubq ymm10, ymm10, ymm7
	vmovdqu ymm11, YMMWORD PTR [rdi+4128]
	vpblendd ymm11, ymm11, ymm7, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4128], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6688]
	vpbroadcastq ymm13, QWORD PTR [rdi+6424]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm11, ymm7, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3840], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4416]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3552]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm7, ymm10
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 0
	vpsubq ymm10, ymm10, ymm8
	vmovdqu ymm11, YMMWORD PTR [rdi+4160]
	vpblendd ymm11, ymm11, ymm8, 12
	vpblendd ymm11, ymm11, ymm10, 48
	vmovdqu YMMWORD PTR [rdi+4160], ymm11
	vmovdqu ymm12, YMMWORD PTR [rdi+6720]
	vpbroadcastq ymm13, QWORD PTR [rdi+6456]
	vpermq ymm14, ymm12, 170
	vpsubq ymm13, ymm13, ymm14
	vpermq ymm15, ymm12, 255
	vpsubq ymm13, ymm13, ymm15
	vpsubq ymm13, ymm13, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm11, ymm8, 255
	vpblendd ymm10, ymm10, ymm11, 12
	vpblendd ymm10, ymm10, ymm13, 192
	vmovdqu YMMWORD PTR [rdi+3872], ymm10
	vmovdqu ymm11, YMMWORD PTR [rdi+4448]
	vpblendd ymm10, ymm10, ymm11, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+3584]
	vpsubq ymm15, ymm15, ymm13
	vpblendd ymm9, ymm9, ymm12, 48
	vpblendd ymm9, ymm9, ymm15, 192
	vmovdqa ymm8, ymm10
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	cmp rbx, 43
	jne 20b
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm11, ymm0, 255
	vpsubq ymm11, ymm11, ymm0
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3616], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm11, ymm1, 255
	vpsubq ymm11, ymm11, ymm1
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3648], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm11, ymm2, 255
	vpsubq ymm11, ymm11, ymm2
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3680], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm11, ymm3, 255
	vpsubq ymm11, ymm11, ymm3
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3712], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm11, ymm4, 255
	vpsubq ymm11, ymm11, ymm4
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3744], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm11, ymm5, 255
	vpsubq ymm11, ymm11, ymm5
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3776], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm11, ymm6, 255
	vpsubq ymm11, ymm11, ymm6
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3808], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm11, ymm7, 255
	vpsubq ymm11, ymm11, ymm7
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3840], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm11, ymm8, 255
	vpsubq ymm11, ymm11, ymm8
	vpblendd ymm10, ymm10, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+3872], ymm10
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
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3616]
	vmovdqu ymm10, YMMWORD PTR [rdi+3904]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm0, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm0, ymm0, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm0, ymm0, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3648]
	vmovdqu ymm10, YMMWORD PTR [rdi+3936]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm1, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm1, ymm1, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm1, ymm1, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3680]
	vmovdqu ymm10, YMMWORD PTR [rdi+3968]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm2, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm2, ymm2, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm2, ymm2, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+3712]
	vmovdqu ymm10, YMMWORD PTR [rdi+4000]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm3, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm3, ymm3, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm3, ymm3, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+3744]
	vmovdqu ymm10, YMMWORD PTR [rdi+4032]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm4, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm4, ymm4, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm4, ymm4, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+3776]
	vmovdqu ymm10, YMMWORD PTR [rdi+4064]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm5, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm5, ymm5, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm5, ymm5, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+3808]
	vmovdqu ymm10, YMMWORD PTR [rdi+4096]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm6, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm6, ymm6, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm6, ymm6, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+3840]
	vmovdqu ymm10, YMMWORD PTR [rdi+4128]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm7, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm7, ymm7, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm7, ymm7, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+3872]
	vmovdqu ymm10, YMMWORD PTR [rdi+4160]
	vpermq ymm9, ymm10, 68
	vpermq ymm11, ymm8, 68
	vpblendd ymm9, ymm9, ymm11, 240
	vpermq ymm8, ymm8, 187
	vpermq ymm10, ymm10, 187
	vpblendd ymm8, ymm8, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu YMMWORD PTR [rdi+4192], ymm0
	vpermq ymm10, ymm0, 238
	vpsubq ymm0, ymm10, ymm0
	vmovdqu YMMWORD PTR [rdi+3328], ymm0
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+3904]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm0
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm0, ymm0, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+4224], ymm1
	vpermq ymm10, ymm1, 238
	vpsubq ymm1, ymm10, ymm1
	vmovdqu YMMWORD PTR [rdi+3360], ymm1
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+3936]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm1
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm1, ymm1, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+4256], ymm2
	vpermq ymm10, ymm2, 238
	vpsubq ymm2, ymm10, ymm2
	vmovdqu YMMWORD PTR [rdi+3392], ymm2
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+3968]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm2
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm2, ymm2, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+4288], ymm3
	vpermq ymm10, ymm3, 238
	vpsubq ymm3, ymm10, ymm3
	vmovdqu YMMWORD PTR [rdi+3424], ymm3
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+4000]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm3
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm3, ymm3, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+4320], ymm4
	vpermq ymm10, ymm4, 238
	vpsubq ymm4, ymm10, ymm4
	vmovdqu YMMWORD PTR [rdi+3456], ymm4
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+4032]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm4
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm4, ymm4, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+4352], ymm5
	vpermq ymm10, ymm5, 238
	vpsubq ymm5, ymm10, ymm5
	vmovdqu YMMWORD PTR [rdi+3488], ymm5
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+4064]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm5
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm5, ymm5, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+4384], ymm6
	vpermq ymm10, ymm6, 238
	vpsubq ymm6, ymm10, ymm6
	vmovdqu YMMWORD PTR [rdi+3520], ymm6
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+4096]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm6
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm6, ymm6, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+4416], ymm7
	vpermq ymm10, ymm7, 238
	vpsubq ymm7, ymm10, ymm7
	vmovdqu YMMWORD PTR [rdi+3552], ymm7
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+4128]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm7
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm7, ymm7, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+4448], ymm8
	vpermq ymm10, ymm8, 238
	vpsubq ymm8, ymm10, ymm8
	vmovdqu YMMWORD PTR [rdi+3584], ymm8
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vpermq ymm10, ymm10, 68
	vmovdqu ymm11, YMMWORD PTR [rdi+4160]
	vpermq ymm11, ymm11, 68
	vmovdqa ymm9, ymm8
	vpblendd ymm9, ymm9, ymm11, 240
	vpblendd ymm8, ymm8, ymm10, 240
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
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
	vmovdqu YMMWORD PTR [rdi+3616], ymm0
	vpermq ymm10, ymm0, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5056]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm0, ymm0, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3328]
	vpblendd ymm0, ymm0, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4192]
	vpermq ymm11, ymm11, 0
	vpblendd ymm0, ymm0, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu YMMWORD PTR [rdi+3648], ymm1
	vpermq ymm10, ymm1, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5088]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm1, ymm1, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3360]
	vpblendd ymm1, ymm1, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4224]
	vpermq ymm11, ymm11, 0
	vpblendd ymm1, ymm1, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu YMMWORD PTR [rdi+3680], ymm2
	vpermq ymm10, ymm2, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5120]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm2, ymm2, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3392]
	vpblendd ymm2, ymm2, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4256]
	vpermq ymm11, ymm11, 0
	vpblendd ymm2, ymm2, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu YMMWORD PTR [rdi+3712], ymm3
	vpermq ymm10, ymm3, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5152]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm3, ymm3, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3424]
	vpblendd ymm3, ymm3, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4288]
	vpermq ymm11, ymm11, 0
	vpblendd ymm3, ymm3, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu YMMWORD PTR [rdi+3744], ymm4
	vpermq ymm10, ymm4, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5184]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm4, ymm4, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3456]
	vpblendd ymm4, ymm4, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4320]
	vpermq ymm11, ymm11, 0
	vpblendd ymm4, ymm4, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu YMMWORD PTR [rdi+3776], ymm5
	vpermq ymm10, ymm5, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5216]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm5, ymm5, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3488]
	vpblendd ymm5, ymm5, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4352]
	vpermq ymm11, ymm11, 0
	vpblendd ymm5, ymm5, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu YMMWORD PTR [rdi+3808], ymm6
	vpermq ymm10, ymm6, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5248]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm6, ymm6, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3520]
	vpblendd ymm6, ymm6, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4384]
	vpermq ymm11, ymm11, 0
	vpblendd ymm6, ymm6, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu YMMWORD PTR [rdi+3840], ymm7
	vpermq ymm10, ymm7, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5280]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm7, ymm7, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3552]
	vpblendd ymm7, ymm7, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4416]
	vpermq ymm11, ymm11, 0
	vpblendd ymm7, ymm7, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu YMMWORD PTR [rdi+3872], ymm8
	vpermq ymm10, ymm8, 0
	vmovdqu ymm9, YMMWORD PTR [rdi+5312]
	vpblendd ymm10, ymm10, ymm9, 12
	vmovdqa ymm9, ymm10
	vpermq ymm8, ymm8, 149
	vmovdqu ymm10, YMMWORD PTR [rdi+3584]
	vpblendd ymm8, ymm8, ymm10, 3
	vmovdqu ymm11, YMMWORD PTR [rdi+4448]
	vpermq ymm11, ymm11, 0
	vpblendd ymm8, ymm8, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 85
	vpermq ymm11, ymm0, 170
	vpermq ymm9, ymm0, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm0, ymm0, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+3904], ymm0
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vpermq ymm0, ymm0, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4192]
	vpblendd ymm0, ymm0, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3616]
	vpermq ymm11, ymm11, 255
	vpblendd ymm0, ymm0, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 85
	vpermq ymm11, ymm1, 170
	vpermq ymm9, ymm1, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm1, ymm1, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+3936], ymm1
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vpermq ymm1, ymm1, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4224]
	vpblendd ymm1, ymm1, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3648]
	vpermq ymm11, ymm11, 255
	vpblendd ymm1, ymm1, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 85
	vpermq ymm11, ymm2, 170
	vpermq ymm9, ymm2, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm2, ymm2, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+3968], ymm2
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vpermq ymm2, ymm2, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4256]
	vpblendd ymm2, ymm2, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3680]
	vpermq ymm11, ymm11, 255
	vpblendd ymm2, ymm2, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 85
	vpermq ymm11, ymm3, 170
	vpermq ymm9, ymm3, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm3, ymm3, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+4000], ymm3
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vpermq ymm3, ymm3, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4288]
	vpblendd ymm3, ymm3, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3712]
	vpermq ymm11, ymm11, 255
	vpblendd ymm3, ymm3, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 85
	vpermq ymm11, ymm4, 170
	vpermq ymm9, ymm4, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm4, ymm4, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+4032], ymm4
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vpermq ymm4, ymm4, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4320]
	vpblendd ymm4, ymm4, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3744]
	vpermq ymm11, ymm11, 255
	vpblendd ymm4, ymm4, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 85
	vpermq ymm11, ymm5, 170
	vpermq ymm9, ymm5, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm5, ymm5, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+4064], ymm5
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vpermq ymm5, ymm5, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4352]
	vpblendd ymm5, ymm5, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3776]
	vpermq ymm11, ymm11, 255
	vpblendd ymm5, ymm5, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 85
	vpermq ymm11, ymm6, 170
	vpermq ymm9, ymm6, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm6, ymm6, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+4096], ymm6
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vpermq ymm6, ymm6, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4384]
	vpblendd ymm6, ymm6, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3808]
	vpermq ymm11, ymm11, 255
	vpblendd ymm6, ymm6, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 85
	vpermq ymm11, ymm7, 170
	vpermq ymm9, ymm7, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm7, ymm7, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+4128], ymm7
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vpermq ymm7, ymm7, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4416]
	vpblendd ymm7, ymm7, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3840]
	vpermq ymm11, ymm11, 255
	vpblendd ymm7, ymm7, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 85
	vpermq ymm11, ymm8, 170
	vpermq ymm9, ymm8, 0
	vpsubq ymm10, ymm10, ymm9
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm10, ymm10, ymm11
	vpsubq ymm11, ymm11, ymm10
	vpblendd ymm9, ymm9, ymm11, 3
	vpblendd ymm8, ymm8, ymm10, 3
	vmovdqu YMMWORD PTR [rdi+4160], ymm8
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	vpermq ymm8, ymm8, 85
	vmovdqu ymm10, YMMWORD PTR [rdi+4448]
	vpblendd ymm8, ymm8, ymm10, 12
	vmovdqu ymm11, YMMWORD PTR [rdi+3872]
	vpermq ymm11, ymm11, 255
	vpblendd ymm8, ymm8, ymm11, 48
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	vpxor ymm15, ymm15, ymm15
	vpermq ymm10, ymm0, 0
	vpsubq ymm10, ymm10, ymm0
	vpermq ymm9, ymm0, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+3904]
	vpermq ymm0, ymm11, 255
	vpblendd ymm9, ymm9, ymm0, 12
	vpblendd ymm0, ymm0, ymm11, 3
	vpblendd ymm0, ymm0, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vpermq ymm10, ymm1, 0
	vpsubq ymm10, ymm10, ymm1
	vpermq ymm9, ymm1, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+3936]
	vpermq ymm1, ymm11, 255
	vpblendd ymm9, ymm9, ymm1, 12
	vpblendd ymm1, ymm1, ymm11, 3
	vpblendd ymm1, ymm1, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vpermq ymm10, ymm2, 0
	vpsubq ymm10, ymm10, ymm2
	vpermq ymm9, ymm2, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+3968]
	vpermq ymm2, ymm11, 255
	vpblendd ymm9, ymm9, ymm2, 12
	vpblendd ymm2, ymm2, ymm11, 3
	vpblendd ymm2, ymm2, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vpermq ymm10, ymm3, 0
	vpsubq ymm10, ymm10, ymm3
	vpermq ymm9, ymm3, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+4000]
	vpermq ymm3, ymm11, 255
	vpblendd ymm9, ymm9, ymm3, 12
	vpblendd ymm3, ymm3, ymm11, 3
	vpblendd ymm3, ymm3, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vpermq ymm10, ymm4, 0
	vpsubq ymm10, ymm10, ymm4
	vpermq ymm9, ymm4, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+4032]
	vpermq ymm4, ymm11, 255
	vpblendd ymm9, ymm9, ymm4, 12
	vpblendd ymm4, ymm4, ymm11, 3
	vpblendd ymm4, ymm4, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vpermq ymm10, ymm5, 0
	vpsubq ymm10, ymm10, ymm5
	vpermq ymm9, ymm5, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+4064]
	vpermq ymm5, ymm11, 255
	vpblendd ymm9, ymm9, ymm5, 12
	vpblendd ymm5, ymm5, ymm11, 3
	vpblendd ymm5, ymm5, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vpermq ymm10, ymm6, 0
	vpsubq ymm10, ymm10, ymm6
	vpermq ymm9, ymm6, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+4096]
	vpermq ymm6, ymm11, 255
	vpblendd ymm9, ymm9, ymm6, 12
	vpblendd ymm6, ymm6, ymm11, 3
	vpblendd ymm6, ymm6, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vpermq ymm10, ymm7, 0
	vpsubq ymm10, ymm10, ymm7
	vpermq ymm9, ymm7, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+4128]
	vpermq ymm7, ymm11, 255
	vpblendd ymm9, ymm9, ymm7, 12
	vpblendd ymm7, ymm7, ymm11, 3
	vpblendd ymm7, ymm7, ymm10, 12
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vpermq ymm10, ymm8, 0
	vpsubq ymm10, ymm10, ymm8
	vpermq ymm9, ymm8, 170
	vmovdqu ymm11, YMMWORD PTR [rdi+4160]
	vpermq ymm8, ymm11, 255
	vpblendd ymm9, ymm9, ymm8, 12
	vpblendd ymm8, ymm8, ymm11, 3
	vpblendd ymm8, ymm8, ymm10, 12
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
	.cfi_endproc
	.p2align 6
