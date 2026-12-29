// The functions of `src/internal/vg_p521_mul_base_avx2_noadx.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_mul_base_avx2_noadx:
	mov QWORD PTR [rdi+2152], rbx
	mov QWORD PTR [rdi+2168], r12
	mov QWORD PTR [rdi+2176], r13
	mov QWORD PTR [rdi+2184], r14
	mov QWORD PTR [rdi+2192], r15
	movq rsi, xmm10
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
	add rbx, 42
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
	call {vg_p521_hcomb_one_avx2}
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
	sub rbx, 2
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
	call {vg_p521_hcomb_one_avx2}
	call {vg_p521_mul4_avx2}
	call {vg_p521_hcomb_phase_avx2}
	call {vg_p521_hcomb_dbl_avx2}
	call {vg_p521_hcomb_dbl_avx2}
	add rbx, 45
	call {vg_p521_hcomb_point_avx2}
	call {vg_p521_hcomb_one_avx2}
	vpxor ymm15, ymm15, ymm15
	vmovdqu ymm0, YMMWORD PTR [rdi+3328]
	vpsubq ymm10, ymm0, ymm0
	vpblendd ymm0, ymm0, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3616]
	vpermq ymm12, ymm11, 170
	vpblendd ymm0, ymm0, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5056]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5056], ymm9
	vmovdqu ymm1, YMMWORD PTR [rdi+3360]
	vpsubq ymm10, ymm1, ymm1
	vpblendd ymm1, ymm1, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3648]
	vpermq ymm12, ymm11, 170
	vpblendd ymm1, ymm1, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5088]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5088], ymm9
	vmovdqu ymm2, YMMWORD PTR [rdi+3392]
	vpsubq ymm10, ymm2, ymm2
	vpblendd ymm2, ymm2, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3680]
	vpermq ymm12, ymm11, 170
	vpblendd ymm2, ymm2, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5120]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5120], ymm9
	vmovdqu ymm3, YMMWORD PTR [rdi+3424]
	vpsubq ymm10, ymm3, ymm3
	vpblendd ymm3, ymm3, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3712]
	vpermq ymm12, ymm11, 170
	vpblendd ymm3, ymm3, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5152]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5152], ymm9
	vmovdqu ymm4, YMMWORD PTR [rdi+3456]
	vpsubq ymm10, ymm4, ymm4
	vpblendd ymm4, ymm4, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3744]
	vpermq ymm12, ymm11, 170
	vpblendd ymm4, ymm4, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5184]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5184], ymm9
	vmovdqu ymm5, YMMWORD PTR [rdi+3488]
	vpsubq ymm10, ymm5, ymm5
	vpblendd ymm5, ymm5, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3776]
	vpermq ymm12, ymm11, 170
	vpblendd ymm5, ymm5, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5216]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5216], ymm9
	vmovdqu ymm6, YMMWORD PTR [rdi+3520]
	vpsubq ymm10, ymm6, ymm6
	vpblendd ymm6, ymm6, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3808]
	vpermq ymm12, ymm11, 170
	vpblendd ymm6, ymm6, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5248]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5248], ymm9
	vmovdqu ymm7, YMMWORD PTR [rdi+3552]
	vpsubq ymm10, ymm7, ymm7
	vpblendd ymm7, ymm7, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3840]
	vpermq ymm12, ymm11, 170
	vpblendd ymm7, ymm7, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5280]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5280], ymm9
	vmovdqu ymm8, YMMWORD PTR [rdi+3584]
	vpsubq ymm10, ymm8, ymm8
	vpblendd ymm8, ymm8, ymm10, 240
	vmovdqu ymm11, YMMWORD PTR [rdi+3872]
	vpermq ymm12, ymm11, 170
	vpblendd ymm8, ymm8, ymm12, 192
	vmovdqu ymm9, YMMWORD PTR [rdi+5312]
	vpblendd ymm9, ymm9, ymm11, 15
	vmovdqu YMMWORD PTR [rdi+5312], ymm9
	call {vg_p521_mul4_avx2}
	call {vg_p521_hcomb_phase_avx2}
	vmovdqu ymm10, YMMWORD PTR [rdi+3616]
	vmovdqu YMMWORD PTR [rdi+4192], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3648]
	vmovdqu YMMWORD PTR [rdi+4224], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3680]
	vmovdqu YMMWORD PTR [rdi+4256], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3712]
	vmovdqu YMMWORD PTR [rdi+4288], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3744]
	vmovdqu YMMWORD PTR [rdi+4320], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3776]
	vmovdqu YMMWORD PTR [rdi+4352], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3808]
	vmovdqu YMMWORD PTR [rdi+4384], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3840]
	vmovdqu YMMWORD PTR [rdi+4416], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+3872]
	vmovdqu YMMWORD PTR [rdi+4448], ymm10
	call {vg_p521_hcomb_dbl_avx2}
	vmovdqu ymm10, YMMWORD PTR [rdi+4192]
	vmovdqu YMMWORD PTR [rdi+3616], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4224]
	vmovdqu YMMWORD PTR [rdi+3648], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4256]
	vmovdqu YMMWORD PTR [rdi+3680], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4288]
	vmovdqu YMMWORD PTR [rdi+3712], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4320]
	vmovdqu YMMWORD PTR [rdi+3744], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4352]
	vmovdqu YMMWORD PTR [rdi+3776], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4384]
	vmovdqu YMMWORD PTR [rdi+3808], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4416]
	vmovdqu YMMWORD PTR [rdi+3840], ymm10
	vmovdqu ymm10, YMMWORD PTR [rdi+4448]
	vmovdqu YMMWORD PTR [rdi+3872], ymm10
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
	call {vg_p521_hcomb_one_avx2}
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
	call {vg_p521_mul_mod_p}
	mov esi, 1144
	mov edx, 1144
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	mov esi, 1216
	mov edx, 1216
	mov ecx, 2224
	call {vg_p521_mul_mod_p}
	mov rbx, QWORD PTR [rdi+2152]
	mov r12, QWORD PTR [rdi+2168]
	mov r13, QWORD PTR [rdi+2176]
	mov r14, QWORD PTR [rdi+2184]
	mov r15, QWORD PTR [rdi+2192]
	ret
	.p2align 6
